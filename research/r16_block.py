"""TB-86 finite arithmetic witness for R16-block.md. Python 3.11+, no packages.

All stored coefficients are integers in units 1/S. Products are exact;
only the proposal divides with floor. The check consumes just the packed
coefficients of the fixed shape, independently of the construction trace.
"""

from math import isqrt
from time import monotonic


S = 1 << 112
D, J, N = 96, 48, 36
COORD = range(21)
EDGES = ((0, 1), (1, 2), (0, 2))
M16 = (8, 1, 1)  # masses in sixteenths
X = (0, 0, 0, 1, 0, 0, 0, 4, 0)
V8 = (0, 0, 0, 0, 0, 6, -3, 0, 0)
INITIAL = [x * S for x in X] + [v * (S // 8) for v in V8]
GAPS = [sum((X[3*i+k] - X[3*j+k])**2 for k in range(3)) for i, j in EDGES]
R, DELTA, M, EPS, B = S >> 46, 1, 1 << 17, S >> 3, S >> 66
P = 32


def require(ok, name):
    if not ok:
        raise ValueError(name)


def dot(a, b, n):
    """Single antidiagonal, both prefixes available through n."""
    return sum(a[i] * b[n-i] for i in range(n+1))


def propose(m16=M16, v8=V8, sign=1):
    """Same fixed positions; optional second signed launch for TB-85 replay."""
    initial = [x*S for x in X] + [v*(S//8) for v in v8]
    y = [[x] for x in initial + [isqrt(S*S // g) for g in GAPS]]
    a = [[[0]*(J+1) for _ in COORD] for _ in COORD]
    for k in range(9):
        a[k][9+k][0] = sign*S
    # Cache w², w³ and relative position.speed by edge and degree.
    cache = [([], [], []) for _ in EDGES]
    for n in range(D):
        force = [0]*9
        jac = [[0]*21 for _ in COORD]  # common denominator 16 S^4
        for e, (i, j) in enumerate(EDGES):
            h = 18+e
            w = y[h]
            square, cube, radial = cache[e]
            square.append(dot(w, w, n))
            cube.append(dot(square, w, n))
            radial.append(0)
            for k in range(3):
                b, c = 3*i+k, 3*j+k
                dx = [y[c][t]-y[b][t] for t in range(n+1)]
                dv = [y[9+c][t]-y[9+b][t] for t in range(n+1)]
                radial[n] += dot(dx, dv, n)
                pull = dot(dx, cube, n)
                for l, m in ((b, m16[j]), (c, -m16[i])):
                    force[l] += m*pull
                    jac[9+l][b] -= m*cube[n]*S
                    jac[9+l][c] += m*cube[n]*S
                    jac[9+l][h] += 3*m*dot(dx, square, n)*S
                slope = dot(dv, cube, n)
                jac[h][b] += 16*slope
                jac[h][c] -= 16*slope
                jac[h][9+b] += 16*pull
                jac[h][9+c] -= 16*pull
            jac[h][h] = -48*dot(square, radial, n)
            w.append(-sign*dot(cube, radial, n) // ((n+1)*S**4))
        for k in range(9):
            y[k].append(sign*y[9+k][n] // (n+1))
            y[9+k].append(sign*force[k] // (16*(n+1)*S**3))
        if n <= J:
            for l in range(9, 21):
                for b in COORD:
                    a[l][b][n] = sign*jac[l][b] // (16*S**3)

    # k[l][i][b][j] is the (l,b) matrix entry at u^i v^j.
    incoming = [[(q, a[q][b]) for q in COORD if any(a[q][b])] for b in COORD]
    kernel = []
    for l in COORD:
        row = []
        for i in range(N+1):
            strip = [[(S if i == 0 and l == b else 0)
                      - sum(row[t][b][i-t] for t in range(i))] for b in COORD]
            for j in range(N-i):
                for b in COORD:
                    v = sum(dot(strip[q], p, j) for q, p in incoming[b])
                    strip[b].append(-v // ((j+1)*S))
            row.append(strip)
        kernel.append(row)
    answer = [sum(p) >> (112-P-4) << (112-P-4) for p in y[:18]]
    data = bytearray()
    for group in (y, *a, *(strip for row in kernel for strip in row), [answer]):
        for p in group:
            for z in p:
                require(abs(z) <= 8*S, "coefficient cap")
                data.extend(z.to_bytes(16, "big", signed=True))
    return data


# The following calculation uses no derivative or series recurrence from
# propose(). A monomial in the box variables is a sorted tuple of indices.
# Every key carries the full time interval 0..degree, even for zero values.
def add(out, p, factor=1):
    for key, line in p.items():
        dest = out.setdefault(key, [])
        dest.extend([0]*(len(line)-len(dest)))
        for i, x in enumerate(line):
            dest[i] += factor*x
    return out


def convolve(out, x, y):
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                out[i+j] += a*b


def multiply(p, q):
    out = {}
    for k, x in p.items():
        for h, y in q.items():
            key = tuple(sorted(k+h))
            dest = out.setdefault(key, [])
            dest.extend([0]*(len(x)+len(y)-1-len(dest)))
            convolve(dest, x, y)
    return out


def expanded(y):
    # Scale every equation to denominator 16*S^5.
    z = [{(): p, (l,): [R]} for l, p in enumerate(y)]
    rhs = [add({}, p, 16*S**4) for p in z[9:18]] + [{} for _ in range(12)]
    for e, (i, j) in enumerate(EDGES):
        w = z[18+e]
        cube = multiply(multiply(w, w), w)
        radial = {}
        for k in range(3):
            b, c = 3*i+k, 3*j+k
            dx = add(add({}, z[c]), z[b], -1)
            dv = add(add({}, z[9+c]), z[9+b], -1)
            add(radial, multiply(dx, dv))
            pull = multiply(dx, cube)
            add(rhs[9+b], pull, S*M16[j])
            add(rhs[9+c], pull, -S*M16[i])
        add(rhs[18+e], multiply(cube, radial), -16)
    return rhs


def check(data):
    offset = 0

    def read(count):
        nonlocal offset
        start = offset
        offset += 16*count
        require(offset <= len(data), "short record")
        line = [int.from_bytes(data[i:i+16], "big", signed=True)
                for i in range(start, offset, 16)]
        require(max(map(abs, line)) <= 8*S, "coefficient cap")
        return line

    y = [read(D+1) for _ in COORD]
    a = [[read(J+1) for _ in COORD] for _ in COORD]
    k = [[[read(N-i+1) for _ in COORD] for i in range(N+1)] for _ in COORD]
    answer = read(18)
    require(offset == len(data), "long record")
    require(0 < R and R*10*2**P <= S and min(DELTA, M, EPS, B) >= 0
            and 2*(M*(DELTA+B)*S + EPS*R) < R*S, "budget")
    require(min(M16) > 0 and min(GAPS) > 0, "domain")
    for l, x in enumerate(INITIAL):
        require(abs(y[l][0]-x) <= DELTA, "launch")
        require(abs(sum(y[l])-answer[l])*10*2**P <= S, "rounding")
    for g, p in zip(GAPS, y[18:], strict=True):
        w = p[0]
        require(w+DELTA >= 0 and max(0, w-DELTA)**2*g <= S*S <= (w+DELTA)**2*g,
                "bracket")

    # Exact maxima L * max |integer coefficient|. At n=0 the order mask
    # reads one and the neighbor mask reads zero on the unique empty word.
    defect = 0
    for l, f in enumerate(expanded(y)):
        add(f, {(): [i*y[l][i] for i in range(1, D+1)]}, -16*S**4)
        add(f, {(b,): a[l][b] for b in COORD}, -16*R*S**3)
        size = sum(map(len, f.values()))
        defect = max(defect, size*max(abs(x) for p in f.values() for x in p))
    print("defect / (16*S^5):", defect, flush=True)
    require(defect <= B*16*S**4, "defect")
    triangle = (N+1)*(N+2)//2
    norm = backward = diagonal = 0
    for l, row in enumerate(k):
        for b in COORD:
            diag = [0]*(N+1)
            diag[0] = S if l == b else 0
            for i, strip in enumerate(row):
                for j, x in enumerate(strip[b]):
                    diag[i+j] -= x
                    norm = max(norm, abs(x))
            diagonal = max(diagonal, max(map(abs, diag)))
    norm *= triangle
    diagonal *= N+1
    print("kernel / S:", norm, "diagonal / S:", diagonal, flush=True)
    require(21*norm <= M*S and 42*diagonal <= S, "kernel or diagonal")
    for row in k:
        for i, strip in enumerate(row):
            residual = [[0]*(N-i+J+1) for _ in COORD]
            for q, p in enumerate(strip):
                for b, line in enumerate(a[q]):
                    if any(line):
                        convolve(residual[b], p, line)
                for j in range(1, len(p)):
                    residual[q][j-1] += S*j*p[j]
            backward = max(backward, max(abs(x) for p in residual for x in p))
    backward *= triangle + (N+1)*J
    print("backward / S²:", backward)
    require(21*backward <= EPS*S, "backward")
    require(5*(answer[5]-answer[2]) > 3*S+10*(S >> P), "motion")
    print(f"answer / 2^{P+4}:", [x >> (112-P-4) for x in answer])


if __name__ == "__main__":
    import signal

    signal.alarm(120)
    start = monotonic()
    record = propose()
    built = monotonic()
    require(len(record) <= 32 << 20, "record cap")
    check(record)
    print(f"{len(record)} bytes; proposal {built-start:.3f}s, check {monotonic()-built:.3f}s")
