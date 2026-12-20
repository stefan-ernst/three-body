"""TB-175: exact Appendix A.3 checks for ∀X X and ∃X X only.

Reconstruct written words using signed letters, then apply each bit in
chronological order. Check every prefix and its inverse, not just the
net product. No trajectory integration or numerical tolerances.
"""

from fractions import Fraction


def inverse(word):
    return word[::-1].swapcase()


def expand(letter):
    if letter.lower() == "i":
        return "0"*8 + "1"*12 + "0"*12 + "1"*8 + "0"*12 + "1"*12
    a, b = ("0", "1") if letter.lower() == "u" else ("1", "0")
    if letter.isupper():
        return a*2 + b*4 + a*9 + b*12 + a*9 + b*10 + a*12 + b*6
    return a*10 + b*12 + a*9 + b*12 + a*9 + b*12


def check(name, word, m, answer):
    bits = "".join(map(expand, word))[::-1]
    a, b, c, d = map(Fraction, (1, 0, 0, 1))
    peak = Fraction(1)
    for bit in bits:
        if bit == "0":
            a, b = a + c/6, b + d/6
        else:
            c, d = c - a/6, d - b/6
        if a*d - b*c != 1:
            raise ValueError("non-unimodular prefix")
        peak = max(peak, abs(a)+abs(b), abs(c)+abs(d), abs(d)+abs(b), abs(c)+abs(a))
    if len(bits) != m or (a, b, c, d) != (1, Fraction(answer, 6), 0, 1) or peak > 32:
        raise ValueError((name, len(bits), a, b, c, d, peak))
    print(f"{name}: m={m}, encounters={4*m+1}, product=[[1,{b}],[0,1]], peak={peak}")
    return bits


def examples():
    # i = identity, u = upper, l = lower. Capital letters invert.
    x, y = "i", "u"  # the body X under the two assignments
    a = "L" + inverse(x)*8 + "lll" + x*3
    b = "LL" + inverse(y)*3 + "llllll" + y
    conjunction = a + "LL" + b + "LL" + inverse(a) + "llll" + inverse(b)
    yield check("forall", conjunction, 3968, 0), False
    yield check("exists", x + y + inverse(conjunction), 4096, 1), True


if __name__ == "__main__":
    list(examples())
