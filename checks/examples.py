"""The numbers in the examples of the paper."""
import itertools
from fractions import Fraction


def table(a, tests, value):
    """Number of arrangements of a that satisfy the tests, and the mean of value over them."""
    chosen = [value(x) for x in itertools.permutations(a) if all(test(v) for test, v in zip(tests, x))]
    return len(chosen), Fraction(sum(chosen), len(chosen)) if chosen else None


def three_kinds(a, x, y, z):
    """X_1 >= x, X_2 <= y, X_3 = z and the mean of X_4."""
    return table(a, [lambda v: v >= x, lambda v: v <= y, lambda v: v == z], lambda p: p[3])


if __name__ == "__main__":
    rows = {(1, 2, 1): (24, Fraction(17, 6)), (2, 2, 1): (20, Fraction(27, 10)),
            (2, 3, 1): (28, Fraction(5, 2)), (2, 3, 2): (10, Fraction(2))}
    for x, row in rows.items():
        assert three_kinds((1, 1, 2, 3, 4), *x) == row
        print(f"  list 1,1,2,3,4: X_1 >= {x[0]}, X_2 <= {x[1]}, X_3 = {x[2]}: {row[0]} arrangements, mean of X_4 = {row[1]}")

    # the first condition is the set {1, 3} and not an interval: the law of X_3 goes up with the value of X_2
    law = [table((1, 2, 3), [lambda v: v in (1, 3), lambda v: v == t], lambda p: int(p[2] >= 2)) for t in (2, 3)]
    assert law == [(2, Fraction(1, 2)), (1, Fraction(1))]
    print(f"  list 1,2,3, X_1 in {{1, 3}}: P(X_3 >= 2) = {law[0][1]} if X_2 = 2 and {law[1][1]} if X_2 = 3")

    # equality conditions moved one after the other can meet an impossible condition
    counts = [table((1, 2, 3), [lambda v: v == s, lambda v: v == t], lambda p: 0)[0] for s, t in ((1, 2), (2, 2), (2, 3))]
    assert counts == [1, 0, 1]
    print(f"  list 1,2,3, (X_1, X_2) = (1,2), (2,2), (2,3): {counts} arrangements")
