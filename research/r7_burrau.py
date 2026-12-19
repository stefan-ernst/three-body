"""R7-burrau §§1–3. Integer prefix to 72, then two scalar date checks.

Run from the repository root: python3 -I -S -B research/r7_burrau.py
No third-party packages, orbit files, or floating point arithmetic.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, factorial, floor, isqrt
from pathlib import Path
import runpy


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        require(self.lo <= self.hi, "inverted interval")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, y):
        y = box(y)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = box(y)
        ends = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        require(y.lo > 0, "nonpositive divisor")
        return self * Box(Q(1)/y.hi, Q(1)/y.lo)

    def __rtruediv__(self, y):
        return box(y) / self

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "natural powers only")
        out = box(1)
        for _ in range(n):
            out = out*self
        return out

    def sqrt(self):
        def root(x):
            return isqrt(floor(x * 10**60))
        return Box(Q(root(self.lo), 10**30), Q(root(self.hi)+1, 10**30))

    def inside(self, low, high):
        return low < self.lo and self.hi < high

    def show(self, digits):
        scale = 10**digits
        return f"[{floor(scale*self.lo)}, {ceil(scale*self.hi)}] / {scale}"


def box(x):
    return x if isinstance(x, Box) else Box(Q(x), Q(x))


def pm(x):
    return Box(-x, x)


def handoff():
    # Intercept the arguments of the pin's final test without changing
    # its step selection, computation or assertions.
    src = Path(__file__).resolve().parents[1] / "foundation/three-body-lean/checks/burrau/run.py"
    check = runpy.run_path(str(src))["check"]
    env = check.__globals__
    endpoint = env["endpoint"]
    state = []

    def capture(q, v, *args):
        errors = endpoint(q, v, *args)
        for center, err in zip((q, v), errors):
            a, b, c, d = [Box(Q(x-err, env["S"]), Q(x+err, env["S"])) for x in center]
            state.extend(((c-a, d-b), ((-4*a-5*c)/9, (-4*b-5*d)/9)))
        return errors

    env["endpoint"] = capture
    panels, gap, eq, ev = check()
    require(panels == 3895 and gap*2500 >= env["S"], "unexpected prefix")
    print("panels, position/velocity error numerators, denominator:", panels, eq, ev, env["S"])
    return state


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def norm(x):
    return dot(x, x).sqrt()


def add(x, c, y):
    return tuple(a+c*b for a, b in zip(x, y, strict=True))


def clock(x, Y, u, V):
    r, R = norm(x), norm(Y)
    k2 = 18/r-dot(u, u)
    k, a = k2.sqrt(), 9/k2
    spin = x[0]*u[1]-x[1]*u[0]
    require(R.lo > 33 and (dot(Y, V)/R).lo > Q("2.32") and norm(V).hi < Q("2.34"),
            "recession")
    require((spin**2).inside(Q(".32")**2, Q(".34")**2) and k2.inside(Q("16.1"), Q("16.5")),
            "binary")
    p, q = k*dot(x, u)/9, 1-r/a
    A = add(tuple(z/r for z in x), -dot(x, u)/9, u)
    B = tuple(k*r*z/9 for z in u)
    E = add(tuple(q*z for z in A), -p, B)
    alpha, beta = Q(5, 9), Q(4, 9)
    D = 3*((1/norm(add(Y, alpha, x))-1/R)/alpha + (1/norm(add(Y, -beta, x))-1/R)/beta)

    def L(z, w):
        return Q(3, 2)*(3*dot(Y, z)*dot(Y, w)/R**5-dot(z, w)/R**3)

    def dL(z, w):
        return Q(9, 2)*((dot(V, z)*dot(Y, w)+dot(Y, z)*dot(V, w)
                        + dot(Y, V)*dot(z, w))/R**5-5*dot(Y, V)*dot(Y, z)*dot(Y, w)/R**7)

    mean = a**2*((L(A, A)+L(B, B))/2+2*L(E, E))
    boundary = a**2/(k**3/9)*(-dL(A, B)/2+8*dL(B, E)/3+p*dL(E, E)
                              + p*dL(A, E)+p*dL(A, A)/6+p*dL(B, B)/2)
    corrected = k2+2*(D-mean-boundary)
    require(corrected.inside(16, Q("16.6")), "corrected energy")
    rate = corrected*corrected.sqrt()/9
    print("eccentricity:", (p**2+q**2).sqrt().show(9))
    print("instantaneous and corrected rates:", (k**3/9).show(10), rate.show(10))
    return p, q, corrected, rate


def arctan_inv(n):
    # Alternating bounds, for Machin's identity.
    s = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(24))
    return Box(s, s+Q(1, 49*n**49))


TAU = 32*arctan_inv(5)-8*arctan_inv(239)


def sincos(z):
    require(abs(z) <= 8, "unreduced argument")
    error = pm(abs(z)**41/factorial(41))
    terms = [(-1)**(j//2)*z**j/factorial(j) for j in range(41)]
    return sum(terms[1::2])+error, sum(terms[::2])+error


def integral(j):
    return Q(1, 2*(j-1)*32**(j-1))


def predict(T, p, q, corrected, rate):
    s = T-72
    b = 49*integral(5)+52*integral(6)+138*integral(7)
    budget = 12*integral(3)+Q("1.37")*(b*s+8*integral(3))
    target = rate*s-p+pm(budget)
    turns = round(target.lo/TAU.lo)
    target -= turns*TAU

    def mean(z):
        sn, cs = sincos(z)
        return z-p*cs-q*sn

    def side(left):
        lo, hi = Q(-8), Q(8)
        for _ in range(40):
            mid = (lo+hi)/2
            val = mean(mid)
            below = val.hi < target.lo if left else val.lo <= target.hi
            if below:
                lo = mid
            else:
                hi = mid
        return lo if left else hi

    lo, hi = side(True), side(False)
    require(mean(lo).hi < target.lo and target.hi < mean(hi).lo, "mean bracket")
    # Q0 is 1-Lipschitz from the exact frame. Enclose its range over
    # the entire bracket, including possible turning points.
    sn, cs = sincos((lo+hi)/2)
    cosine = q*cs-p*sn+pm((hi-lo)/2+7*integral(3))
    axis = 9/(corrected+pm(2*(b+Q(8, (32+2*s)**3))))
    radius = axis*(1-cosine)
    print("T, angle reduction, mean error:", T, turns, box(budget).show(8))
    print("separation:", radius.show(6), "width < 1/4:", radius.hi-radius.lo < Q(1, 4))


if __name__ == "__main__":
    data = clock(*handoff())
    for date in (1000, 10000):
        predict(date, *data)
