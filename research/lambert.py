"""R23: exact short-action minor. Python 3; no external packages."""
from fractions import Fraction as F


# [t^n] in the dual ring Q[s,delta]/delta^2, stored as a sparse polynomial.
def add(*terms):
    out = {}
    for p in terms:
        for k, a in p.items():
            out[k] = out.get(k, 0) + a
    return {k: a for k, a in out.items() if a}


def scale(c, p):
    return {k: c*a for k, a in p.items()}


def mul(p, q):
    out = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            if j+l <= 1:
                key = i+k, j+l
                out[key] = out.get(key, 0) + a*b
    return out


def chord(c, v):
    return {(0, 0): F(c), (1, 1): F(v)}


def dirichlet(p):
    """u'' = -p, u(+-1) = 0."""
    def term(i, j, a):
        c = a / ((i+1)*(i+2))
        return {(i % 2, j): c, (i+2, j): -c}
    return add(*(term(i, j, a) for (i, j), a in p.items()))


def moment(p, j):
    # delta^j coefficient of integral s^j p(s) ds, from -1 to 1.
    return sum((2*a/(i+j+1) for (i, k), a in p.items()
                if k == j and (i+j) % 2 == 0), F(0))


def forces(x, p, z, r):
    """For t-series P=p, return degree n of (P,X,Z)/(2XP+Z²)^(3/2)."""
    n = len(p)-1
    # Z² vanishes in the dual ring. Expand around constant r².
    u = [scale(F(2, r*r), mul(x, a)) for a in p]
    assert u[0].pop((0, 0)) == 1
    power = [chord(1, 0)] + [{} for _ in range(n)]
    inv = [{} for _ in range(n+1)]
    coeff = F(1, r**3)
    for k in range(n+2):  # u^(n+2) has t-degree >= n+1
        inv = [add(a, scale(coeff, b)) for a, b in zip(inv, power)]
        power = [add(*(mul(u[i], power[j-i]) for i in range(j+1)))
                 for j in range(n+1)]
        coeff *= F(-3-2*k, 2*k+2)
    return (add(*(mul(a, b) for a, b in zip(p, reversed(inv)))),
            mul(x, inv[n]), mul(z, inv[n]))


def rows():
    # Columns P0, k, h, then the six half-differences X,P,Y,Q,Z,W.
    yield list(map(F, [0, 0, 0, 3, 0, 1, 0, 0, 0]))
    x, y = chord(1, 1), chord(-1, 3)
    p, q = [chord(F(1, 2), 2)], [chord(-2, 4)]
    for _ in range(8):
        fx, fp, fz = forces(x, p, chord(0, 5), 1)
        fy, fq, fw = forces(y, q, chord(0, 6), 2)
        yield [moment(fp, 0), -moment(fq, 0), 2*moment(fq, 0)-moment(fy, 0),
               *(moment(f, 1) for f in (fx, fp, fy, fq, fz, fw))]
        p.append(dirichlet(fq))
        q.append(dirichlet(fp))


def determinant(a):
    d = F(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d *= a[i][i]
        for j in range(i+1, len(a)):
            c = a[j][i]/a[i][i]
            a[j] = [x-c*y for x, y in zip(a[j], a[i])]
    return d


if __name__ == "__main__":
    print(determinant(list(rows())))
