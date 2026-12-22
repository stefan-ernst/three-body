"""Exact degree-six return-clock calculation for R20a-return. Python 3."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


# Field elements are pairs u + v sqrt(6). Monomials are a^i b^j c^k d^l.
def mul(x, y):
    u, v = x
    s, t = y
    return (u*s + 6*v*t, u*t + v*s)


def add(poly, m, value):
    u, v = poly.get(m, (0, 0))
    s, t = value
    poly[m] = (u+s, v+t)
    if poly[m] == (0, 0):
        del poly[m]


def hamiltonian():
    # H2 = 2ab + 12cd. Expand the potential in r-1=a+b, z/sqrt(21)=c+d.
    h = {(1, 1, 0, 0): (2, 0), (0, 0, 1, 1): (12, 0)}
    for n in range(3, 7):
        for j in range(n//2+1):
            p = n - 2*j
            if j == 0:
                coeff = Q(n-1, 2)
            else:
                coeff = -Q(2, 7)*Q(-21, 4)**j*comb(2*j, j)*comb(n, p)
            for i, k in product(range(p+1), range(2*j+1)):
                value = (-1)**p*coeff*comb(p, i)*comb(2*j, k)
                add(h, (i, p-i, k, 2*j-k), (value, 0))
    return h


def generator(h, degree):
    # Return iG: {H2,G} cancels every nonresonant term at this degree.
    g = {}
    for m, value in h.items():
        i, j, k, l = m
        u, v = i-j, k-l
        if sum(m) == degree and (u or v):
            norm = u*u - 6*v*v
            g[m] = mul(value, (Q(u, norm), Q(-v, norm)))
    return g


def bracket(h, g):
    out = {}
    for (m, x), (n, y) in product(h.items(), g.items()):
        if sum(m)+sum(n) > 8:
            continue
        for i, scale in [(0, (Q(1, 2), 0)), (2, (0, Q(1, 12)))]:
            cross = m[i]*n[i+1] - m[i+1]*n[i]
            if cross:
                powers = [a+b for a, b in zip(m, n)]
                powers[i] -= 1
                powers[i+1] -= 1
                add(out, tuple(powers), mul(mul(x, y), mul(scale, (cross, 0))))
    return out


def normalize():
    h = hamiltonian()
    for degree in range(3, 7):
        g = generator(h, degree)
        term = h.copy()
        for j in range(1, 1 + 4//(degree-2)):
            term = bracket(term, g)
            for m, value in term.items():
                add(h, m, mul(value, (Q(1, factorial(j)), 0)))
        assert not generator(h, degree)
    actions = {}
    for (i, j, k, l), (u, v) in h.items():
        assert i == j and k == l and v == 0
        actions[i, k] = Q(u, 2**i * 12**k)
    return actions


if __name__ == "__main__":
    K = normalize()
    assert [K[1, 0], K[0, 1], K[2, 0], K[1, 1], K[0, 2]] == [
        1, 1, -Q(3, 2), -Q(123, 46), -Q(2259, 736)]
    A, B, C, D = [K[3-j, j] for j in range(4)]
    assert A == 2
    # At fixed energy h=0, y = -x + L*x^2 + O(x^3).
    a, b, c = K[2, 0], K[1, 1], K[0, 2]
    L = -a+b-c
    u, v = 2*a-b, b-2*c
    U, V = b*L+3*A-2*B+C, 2*c*L+B-2*C+3*D
    assert u*V-v*U != 0
    print("K3:", A, B, C, D)
    print("linear, quadratic coefficients of Kx:", u, U, "Ky:", v, V)
    print("uV-vU:", u*V-v*U)
