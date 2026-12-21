"""Reproduce the finite arithmetic in the paper. Requires Python 3.10 or newer."""

from math import gcd, isqrt


def reduced_candidates():
    """Use 3a² <= 128 and -a < B <= a after reduction."""
    for a in range(1, isqrt(128 // 3) + 1):
        for middle in range(1 - a, a + 1):
            c, remainder = divmod(middle**2 + 128, 4 * a)
            if remainder == 0 and c >= a and gcd(a, middle, c) == 1:
                yield (a, middle, c)


def main():
    forms = list(reduced_candidates())
    if forms != [(1, 0, 32), (3, -2, 11), (3, 2, 11), (4, 4, 9)]:
        raise ArithmeticError(forms)
    print("Primitive representatives:", forms)
    print("Predicted number of classes: 4/8 = 1/2")
    m, n = 6, 4
    for step in range(100):
        if not (m**2 - 2*n**2 == 4 and m > 2 and n > 0
                and m % 16 == 6 and n % 8 == 4 and n % 3 != 0
                and isqrt(m + 2)**2 != m + 2):
            raise ArithmeticError((step, m, n))
        if step < 3:
            print("Triple", step, (m, n, 2))
        m, n = 17*m + 24*n, 12*m + 17*n
    print("Checked the first 100 triples at discriminant -128.")


if __name__ == "__main__":
    main()
