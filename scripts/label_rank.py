"""TB-204: two finite nonvanishing certificates for the eleven-row map.

All arithmetic is in F_101. The first variation is with respect to physical
relative launch coordinates, including the variation of the inverse lengths.
"""

from itertools import product

P = 101


class Dual:
    """Constant and one infinitesimal coefficient."""

    def __init__(self, a, b=0):
        self.a, self.b = a % P, b % P

    def __add__(self, y):
        return Dual(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return Dual(self.a - y.a, self.b - y.b)

    def __mul__(self, y):
        return Dual(self.a*y.a, self.a*y.b + self.b*y.a)

    def __truediv__(self, y):
        c = pow(y.a, -1, P)
        return self * Dual(c, -y.b*c*c)


def force(series, length):
    """Taylor coefficients of a/|a|^3 through the end of the input."""
    r, g = [], []
    for n in range(len(series)):
        r.append(sum((series[k][i]*series[n-k][i]
                      for k in range(n+1) for i in range(3)), Dual(0)))
        if n == 0:
            if r[0].a != length**2 % P:
                raise ValueError("wrong length residue")
            # d(r^(-3/2)) = -3 dr/(2 length^5)
            g.append(Dual(pow(length, -3, P), -3*r[0].b*pow(2*length**5, -1, P)))
        else:
            # 2r g' + 3r' g = 0
            g.append(sum((Dual(-2*n-k)*r[k]*g[n-k] for k in range(1, n+1)),
                         Dual(0)) / (Dual(2*n)*r[0]))
    return [sum((series[k][i]*g[n-k] for k in range(n+1)), Dual(0)) for i in range(3)]


def columns(state, lengths, mu):
    """q, q', r, r' in that order; omit the launch coordinate q_y."""
    result = []
    for j in range(12):
        if j == 1:
            continue
        v = [Dual(x, i == j) for i, x in enumerate(state)]
        q, r = [v[:3], v[3:6]], [v[6:9], v[9:]]
        for n in range(9):
            a = force(q[:n+1], lengths[0])
            b = force(r[:n+1], lengths[1])
            c = force([[y-x for x, y in zip(q[k], r[k])] for k in range(n+1)], lengths[2])
            d = Dual((n+1)*(n+2))
            q.append([(Dual(-1-mu)*x + Dual(mu)*(z-y))/d for x, y, z in zip(a, b, c)])
            r.append([(Dual(-1-mu)*y - Dual(mu)*(x+z))/d for x, y, z in zip(a, b, c)])
        result.append([[a.b for a in row] for row in q])
    return result


def reduce_rows(rows):
    """Rank and signed pivot product (determinant for full square rank)."""
    basis = {}
    det = 1
    for row in rows:
        for j, x in enumerate(row):
            if not x:
                continue
            if j in basis:
                row[:] = [(a-x*b) % P for a, b in zip(row, basis[j])]
            else:
                det = det * x * (-1)**sum(k > j for k in basis) % P
                basis[j] = [a*pow(x, -1, P) % P for a in row]
                break
    return len(basis), det


def minor(cols, x, y):
    rank, det = reduce_rows([[(x*a+y*b+c) % P for a, b, c in col] for col in cols])
    return det if rank == 11 else 0


def interpolate(values):
    """Coefficients in ascending powers at consecutive nodes 0,1,..."""
    out = [0]*len(values)
    for i, v in enumerate(values):
        poly = [v]
        for j in range(len(values)):
            if j != i:
                poly = [(a-j*b)*pow(i-j, -1, P) % P
                        for a, b in zip([0]+poly, poly+[0])]
        out = [(a+b) % P for a, b in zip(out, poly)]
    return out


def generic():
    cols = columns([3, 0, 0, 2, -3, 4, 0, 4, 0, 5, 1, -2], (3, 4, 5), 3)
    grid = [interpolate([minor(cols, x, y) for y in range(11)]) for x in range(11)]
    coeff = [interpolate(row) for row in zip(*grid)]  # y first
    f = {(i, j): v for j, row in enumerate(coeff) for i, v in enumerate(row) if v}
    if max(i+j for i, j in f) != 10:
        raise ValueError("expected total degree ten")
    # Columns of f*(g_y-h_x) - g*f_y + h*f_x, deg g,h <= 9.
    rows = []
    for a, b in product(range(10), repeat=2):
        if a+b > 9:
            continue
        dy, dx = [0]*361, [0]*361
        for (i, j), v in f.items():
            if j+b:
                dy[19*(i+a)+j+b-1] = (b-j)*v % P
            if i+a:
                dx[19*(i+a-1)+j+b] = (i-a)*v % P
        rows.extend([dy, dx])
    return reduce_rows(rows)[0]


def circular():
    # 44^2 = 17 mod 101. The two circular speeds at mu=0 are 1 and 1/2.
    state = [1, 0, 0, 0, 1, 0, 0, 4, 0, -pow(2, -1, P), 0, 0]
    values = [minor(columns(state, (1, 4, 44), m), 2, 3) for m in range(26)]
    return interpolate(values)[:7]


if __name__ == "__main__":
    rank, low = generic(), circular()
    print("closed-form rank:", rank, "circular coefficients 0..6:", low)
    if rank != 109 or any(low[:6]) or not low[6]:
        raise SystemExit("nonvanishing certificate failed")
