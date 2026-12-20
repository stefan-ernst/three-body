"""R17g: one exact image of the degree-six Newtonian jet. Python >= 3.10."""

from itertools import product
from math import isqrt


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def conic(p):
    t = -pow(65, -1, p)
    c = (64*t+1)*pow(66*(t*t-t+1), -1, p) % p
    a = (65*pow(66, -1, p)-t*c) % p
    return a, (1-a-c) % p, c


def field():
    for p in range(1001, 10000, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        squares = {i*i % p: i for i in range(1, p//2+1)}
        roots = [-1 % p, 3, 5*pow(44, -1, p) % p, 39*pow(44, -1, p) % p]
        if not all(r in squares for r in roots):
            continue
        try:
            a, b, c = conic(p)
        except ValueError:
            continue
        if a*b*c*(a+b) % p == 0:
            continue
        i, d, x, y = [squares[r] for r in roots]
        if all((u+v*x+w*y) % p for u, v, w in product(range(-6, 7), repeat=3)
               if 0 < abs(u)+abs(v)+abs(w) <= 6):
            return p, i, d, x, y
    raise ArithmeticError("no specialization")


P, I, D, X, Y = field()


def inv(x):
    return pow(x, -1, P)


# Four bits each for total degree, then each of the eight exponents.
E = [1 + (16 << (4*j)) for j in range(8)]
PAIRS = [E[j]+E[j+1] for j in range(0, 8, 2)]


def ex(k, j):
    return (k >> (4*j+4)) & 15


class Jet(dict):
    def __add__(self, other):
        out = self.copy()
        for k, b in other.items():
            out[k] = (out.get(k, 0)+b) % P
        return Jet(out)

    def __rmul__(self, a):
        return Jet({k: a*b % P for k, b in self.items()})

    def __sub__(self, other):
        return self + (-1)*other

    def __mul__(self, other):
        out = {}
        for k, a in self.items():
            for l, b in other.items():
                if ((k+l) & 15) <= 6:
                    out[k+l] = (out.get(k+l, 0)+a*b) % P
        return Jet(out)

    def row(self, n):
        return Jet({k: a for k, a in self.items() if k & 15 == n and a})

    def power(self, s):
        """Binomial power after removing the constant."""
        a = self.get(0, 0)
        require(a == 1 or s == -1, "unexpected power base")
        delta = inv(a)*self - ONE
        term = out = inv(a)*ONE
        for j in range(1, 7):
            term = ((s-j+1)*inv(j))*(term*delta)
            out = out + term
        return out


ONE = Jet({0: 1})
Z = [Jet({k: 1}) for k in E]
a, b, c = conic(P)
m, n = a*b*inv(a+b) % P, c*(a+b) % P
beta = (a*b+b*c+c*a) % P
weights = [inv(m), inv(n), inv(n), inv(beta)]


def energy(z):
    r, u, s, A, f, B, q, h = z
    r = ONE + r
    s0, f0 = (a-b)*inv(2*(a+b)), D*inv(2)
    s, A, f, B = s0*ONE+s, (-f0)*ONE+A, f0*ONE+f, s0*ONE+B
    ri, fi = r.power(-1), f.power(-1)
    v = q*q+h*h
    pole = (beta**2)*(ONE-inv(4)*v)
    l = beta*(ONE-inv(2)*v)+n*(f*A-s*B)
    t = h-s*q*fi
    twice = (m*(u*u)+n*(A*A+B*B)+inv(m)*((l*l+pole*t*t)*ri*ri)
             + inv(n)*(pole*q*q*fi*fi))
    left, right = s+(b*inv(a+b))*r, s-(a*inv(a+b))*r
    return (inv(2)*twice-(a*b)*ri
            - (a*c)*(left*left+f*f).power(-inv(2))
            - (b*c)*(right*right+f*f).power(-inv(2)))


def linear(h2, v):
    grad = [sum((1+(i == j))*h2.get(E[i]+E[j], 0)*v[j] for j in range(8))
            for i in range(8)]
    return [(-1)**i*weights[i//2]*grad[i ^ 1] % P for i in range(8)]


rates = [w % P for f in (1, 1, X, Y) for w in (I*f, -I*f)]


def column(h2, j):
    # Polynomial spectral projector within one reflection parity.
    axes = [2, 3] if j in (2, 3) else [0, 1, 4, 5, 6, 7]
    for r in ([6, 7] if j in (2, 3) else range(6)):
        v = [int(i == r) for i in range(8)]
        for k in axes:
            if k != j:
                v = [(x-rates[k]*y) % P for x, y in zip(linear(h2, v), v)]
        if any(v):
            scale = inv(next(x for x in v if x))
            v = [scale*x % P for x in v]
            require(linear(h2, v) == [rates[j]*x % P for x in v], "eigenplane")
            return v
    raise ArithmeticError("missing column")


def modal():
    h2 = energy(Z).row(2)
    cols = [column(h2, j) for j in range(8)]
    h = energy([Jet(dict(zip(E, row))) for row in zip(*cols)])
    require(not h.row(1) and set(h.row(2)) == set(PAIRS), "quadratic form")
    scale = [rates[2*j]*inv(h[k]) % P for j, k in enumerate(PAIRS)]
    for i, l in product(range(8), repeat=2):
        image = sum(scale[j//2]*(cols[j][i]*cols[j+1][l]-cols[j+1][i]*cols[j][l])
                    for j in range(0, 8, 2))
        target = (-1)**i*weights[i//2] if i ^ 1 == l else 0
        require((image-target) % P == 0, "Poisson tensor")
    return h, scale


def divisor(k):
    return sum(ex(k, j)*rates[j] for j in range(8)) % P


def bracket(f, g, scale):
    out = {}
    for k, a0 in f.items():
        for l, b0 in g.items():
            for j in range(0, 8, 2):
                d = ex(k, j)*ex(l, j+1)-ex(k, j+1)*ex(l, j)
                if d:
                    r = k+l-PAIRS[j//2]
                    out[r] = (out.get(r, 0)+scale[j//2]*a0*b0*d) % P
    return Jet({k: v for k, v in out.items() if v})


def normalize(h, degree, scale):
    g = Jet({k: a*inv(divisor(k)) % P for k, a in h.row(degree).items() if divisor(k)})
    out = Jet()
    for j in range(2, 7):
        term = h.row(j)
        out = out + term
        for l in range(1, (6-j)//(degree-2)+1):
            term = inv(l)*bracket(term, g, scale)
            out = out + term
    require(all(divisor(k) == 0 for k in out.row(degree)), "homological equation")
    return out


def certificate():
    h, scale = modal()
    h = normalize(normalize(h, 3, scale), 4, scale)
    require(set(h.row(4)) <= {x+y for x in PAIRS for y in PAIRS}, "exchange")
    split = [sum((-1)**(1-j)*scale[j]*(1+(x == PAIRS[j]))*h.get(x+PAIRS[j], 0)
                 for j in (0, 1)) % P for x in PAIRS]
    wave = [h.get(2*E[1]+2*E[2]+x, 0) for x in PAIRS]
    back = [h.get(2*E[0]+2*E[3]+x, 0) for x in PAIRS]
    minors = [(split[1]*v-wave[1]*d) % P for d, v in zip(split, wave)]
    require(split[0] == wave[0] == back[0] == 0, "radial control")
    det = sum(split[j]*(wave[k]*back[l]-wave[l]*back[k])
              for j, k, l in [(1, 2, 3), (2, 3, 1), (3, 1, 2)])
    return (P, I, D, X, Y), (a, b, c), scale, split, wave, back, minors, [det % P]


if __name__ == "__main__":
    for row in certificate():
        print(*row)
