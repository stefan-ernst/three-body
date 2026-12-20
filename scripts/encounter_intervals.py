"""TB-175: enclose DAM v1 (16), (50)–(52) and (7) on both check words.

uv run --no-project --with gmpy2==2.2.1 --python 3.12 python scripts/encounter_intervals.py

Every interval stores integer endpoints in units of 1/S. No floating
point, formal derivative or matrix product is used to propagate a box.
"""

from gmpy2 import c_div, f_div, isqrt, mpz

from encounter_words import examples

N = 16384
S = mpz(1) << (14*N + 64)
EPS = S >> (14*N)


def parameters():
    # F(t/S)*S^4 for F(x)=6(x-1)(x+1)^3-x^2. Newton only finds
    # candidates. The sign tests and monotonicity certify the bracket.
    def poly(t):
        return 6*(t-S)*(t+S)**3 - (t*S)**2

    t = 11*S//10
    for _ in range(32):
        slope = 12*(2*t-S)*(t+S)**2 - 2*t*S**2
        t -= poly(t)//slope
        if poly(t-1) < 0 < poly(t):
            break
    else:
        raise ValueError("no theta bracket")
    if not S < t-1 < t < 11*S//10:
        raise ValueError("wrong root")

    # t-1 < S*theta < t. The two square roots below are respectively
    # decreasing and increasing functions of theta.
    def root(num, den):
        r = isqrt(num//den)
        if not r*r*den <= num < (r+1)**2*den:
            raise ValueError("invalid square root")
        return r

    ts = [(root(S**3, S+t), root(S**3, S+t-1)+1),
          (root(S*S*(t-1), S+t-1), root(S*S*t, S+t)+1)]

    # Equation (7) uses floor, including for the subtracted term.
    def shift(x):
        return (1 << (14*N)) + (1 << (2*N)) - c_div((x+S)**2 << (7*N), x*x)

    if shift(t-1) != shift(t):
        raise ValueError("ambiguous shift")
    return ts, EPS*shift(t)


def reciprocal(z):
    lo, hi = z
    if not (lo <= hi and (lo >= S//4 or hi <= -S//4)):
        raise ValueError("outside reciprocal domain")
    return f_div(S*S, hi), c_div(S*S, lo)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def noisy(x):
    return x[0]-3*EPS, x[1]+3*EPS


def check_box(a, b):
    if not all(-8*S <= lo <= hi <= 8*S for lo, hi in (a, b)):
        raise ValueError("outside kick box")


def verify(bits, truth, ts, shift):
    blocks = []
    for t in ts:
        side = add((S, S), neg(t))
        middle = add(add(reciprocal(t), (-2*S, -2*S)), add(t, t))
        blocks.append((side, middle))
    start = S - (S >> (7*N))
    a, b = noisy((-S, -S)), noisy((start, start))
    for bit in bits:
        # First y=theta^(1-2b), then y=theta^(2b-1).
        for side, middle in (blocks[int(bit)], blocks[1-int(bit)]):
            a, b = noisy(add(a, side)), noisy(add(b, side))
            check_box(a, b)
            a, b = noisy(a), noisy(add(b, reciprocal(a)))
            a, b = noisy(add(a, middle)), noisy(add(b, middle))
            check_box(a, b)
            a, b = noisy(add(a, neg(reciprocal(b)))), noisy(b)
            a, b = noisy(add(a, side)), noisy(add(b, side))

    # Also allow the extra +/-2^(-14n) discrepancy of (464a).
    lo, hi = a[0]+shift-EPS, a[1]+shift+EPS
    scale = S >> ((12 if truth else 7)*N)
    lower, upper = f_div(64*lo, scale), c_div(64*hi, scale)
    left, right = (63, 65) if truth else (-256, -240)
    if not left <= lower <= upper <= right:
        raise ValueError("terminal band failed")
    print(f"{10*len(bits)} steps: 2^({12 if truth else 7}n) u in [{lower}/64,{upper}/64]")


if __name__ == "__main__":
    params = parameters()
    for word, answer in examples():
        verify(word, answer, *params)
