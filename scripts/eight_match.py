"""TB-171: put the root of Maissouradze (4) in the KS parallel boxes.

Uses the published Cartesian contraction bound, not its rounded solution.
Run with Python 3.10+. No input files, floating point or external packages.
"""

from math import isqrt


S = 10**80


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Interval:
    def __init__(self, lo, hi):
        check(lo <= hi, "empty interval")
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        return Interval(self.lo + b.lo, self.hi + b.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if isinstance(b, int):
            return self * point(b)
        products = (self.lo*b.lo, self.hi*b.lo, self.lo*b.hi, self.hi*b.hi)
        return Interval(min(products)//S, -(-max(products)//S))

    def __truediv__(self, b):
        if isinstance(b, int):
            check(b > 0, "positive integer required")
            return Interval(self.lo//b, -(-self.hi//b))
        check(b.lo > 0, "positive interval required")
        return self * Interval(S*S//b.hi, -(-S*S//b.lo))

    def sqrt(self):
        check(self.lo > 0, "positive radicand required")
        return Interval(isqrt(S*self.lo), isqrt(S*self.hi) + 1)

    def interior(self, other):
        return self.lo < other.lo and other.hi < self.hi

    def mid(self):
        x = (self.lo + self.hi)//2
        return Interval(x, x)


def point(n, d=1):
    check(S % d == 0, "inexact input")
    return Interval(n*(S//d), n*(S//d))


def radius(d):
    return Interval(-S//d, -(-S//d))


ZERO = point(0)
P = [point(n, 10**14) for n in (97000435669734, -24308753153583)]
C = [point(n, 10**16) for n in (4662036857204371, 4323657304605906, 5271594985771543)]
W = ((146520, 571850, -43935), (-240542, -139437, 315005),
     (262677, -404906, 38069))


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), ZERO)


def jets(q, v, h, order):
    """Taylor coefficients in step fraction. Each edge has its own r and g."""
    edges = [(i, j, [], [], []) for i, j in ((0, 2), (0, 4), (2, 4))]
    qs, vs = [q], [v]
    for n in range(order):
        acc = [ZERO]*6
        for i, j, d, r, g in edges:
            d.append([qs[n][j+b] - qs[n][i+b] for b in range(2)])
            r.append(sum((dot(d[k], d[n-k]) for k in range(n+1)), ZERO))
            if n == 0:
                g.append(point(1)/(r[0]*r[0].sqrt()))
            else:
                # 2r g' = -3r' g for g = r^(-3/2).
                g.append(-sum((r[k]*g[n-k]*(2*n+k) for k in range(1, n+1)),
                              ZERO)/(r[0]*(2*n)))
            for b in range(2):
                force = sum((d[k][b]*g[n-k] for k in range(n+1)), ZERO)
                acc[i+b] = acc[i+b] + force
                acc[j+b] = acc[j+b] - force
        qs.append([h*x/(n+1) for x in vs[n]])
        vs.append([h*x/(n+1) for x in acc])
    return qs, vs


def step(q, v, h):
    # First-exit test followed by Taylor's theorem with interval remainder.
    order = 32
    tube = ([x + radius(32) for x in q], [x + radius(4) for x in v])
    whole = jets(*tube, h, order)
    local = jets(q, v, h, order-1)
    out = []
    for box, full, left in zip(tube, whole, local, strict=True):
        row = []
        for i, bound in enumerate(box):
            check(bound.interior(left[0][i] + Interval(0, S)*full[1][i]), "tube")
            row.append(sum((term[i] for term in left), full[order][i]))
        out.append(row)
    return out


def residual(b):
    for x, c in zip(b, C, strict=True):
        check((c + radius(10**8)).interior(x), "outside contraction box")
    q = P + [-x for x in P] + [ZERO, ZERO]
    v = b[:2]*2 + [x*(-2) for x in b[:2]]
    for _ in range(64):
        q, v = step(q, v, b[2]/64)
    d = [q[i] - q[i+2] for i in (2, 3)]
    dv = [v[i] - v[i+2] for i in (2, 3)]
    return dot(q[:2], d), dot(q[:2], v[:2]), dot(d, dv)


def verify():
    b = C
    for i in range(4):
        f = residual(b)
        delta = [dot([point(n, 10**6) for n in row], f) for row in W]
        if i < 3:
            b = [(x-y).mid() for x, y in zip(b, delta, strict=True)]
    # The contraction constant in §7.1 is < 7/10^6, hence < 1/2.
    check(all(radius(10**29).interior(x) for x in delta), "residual")
    w = [x + radius(10**28) for x in b[:2]]
    length = dot(P, P).sqrt()
    scale = (point(5)/(length*2) - dot(w, w)*3)/point(1292970857122, 10**12)
    r = length*scale
    u = dot(P, w)/length/scale.sqrt()
    check((P[0]*w[1] - P[1]*w[0]).lo > 0, "crossing sign")
    # Every listed target ±10^-25 is inside its interval in result/eight.txt.
    R = point(9954918848649716279625529523, 10**28)
    U = point(3479019649795153371327436572, 10**28)

    def shots(x, y):
        return (x*2, x, -y, y*2, x, -x, y, y, x, x*2, y*(-2), y)

    for i, (target, value) in enumerate(zip(shots(R, U), shots(r, u), strict=True)):
        check((target + radius(10**25)).interior(value), f"KS coordinate {i+1}")
    print("PASS: residual < 10^-29; all 12 parallel coordinates within 10^-25.")


if __name__ == "__main__":
    verify()
