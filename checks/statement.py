"""The conjecture and the interval theorem, tested from the definition: every list of permutations is written out.

X is a uniformly random arrangement of a list of n numbers. Only the order and the ties of the numbers matter, so one list for each tie
pattern is enough: 1, then each number equal to the previous one or larger by 1. L is the set of the last positions; by symmetry this is
no restriction. For two conditions E, E' with thresholds or intervals that go up, and for every up-set U of vectors, the program checks
    #(E' and X_L in U) * #E  <=  #(E and X_L in U) * #E'      (integers).
"""
import itertools
from collections import Counter


def lists(n):
    for steps in itertools.product((0, 1), repeat=n - 1):
        yield tuple(itertools.accumulate((1,) + steps))


def up_sets(points):
    """All up-sets of a finite set of vectors, without the empty and the full one."""
    points = sorted(points, key=lambda p: -sum(p))
    above = [[q for q in points if q != p and all(s <= t for s, t in zip(p, q))] for p in points]
    result = []

    def extend(i, chosen):
        if i == len(points):
            result.append(frozenset(chosen))
            return
        extend(i + 1, chosen)
        if all(q in chosen for q in above[i]):
            extend(i + 1, chosen | {points[i]})

    extend(0, frozenset())
    return [u for u in result if 0 < len(u) < len(points)]


def compare(low, high, ups):
    """Numbers of violated and of strict inequalities; low and high count the vectors X_L in the two events."""
    size_low, size_high = sum(low.values()), sum(high.values())
    signs = [sum(low[p] for p in u) * size_high - sum(high[p] for p in u) * size_low for u in ups]
    return sum(s < 0 for s in signs), sum(s > 0 for s in signs)


def conditions(kind, x):
    low, high = float("-inf"), float("inf")
    return {">=": (x, high), "<=": (low, x), "=": (x, x)}[kind]


def law(perms, intervals, m):
    k = len(intervals)
    return Counter(p[len(p) - m:] for p in perms if all(l <= v <= u for v, (l, u) in zip(p, intervals)) or k == 0)


def conjecture(n, m):
    """Conjecture 3.4 for |L| = m: all lists, all kinds of condition, all pairs of possible thresholds x <= x'."""
    tests = bad = strict = 0
    for a in lists(n):
        perms = list(itertools.permutations(a))
        ups = up_sets(set(itertools.product(range(1, a[-1] + 1), repeat=m)))
        for k in range(1, n - m + 1):
            for kinds in itertools.combinations_with_replacement((">=", "<=", "="), k):
                laws = {}
                for x in itertools.product(range(1, a[-1] + 1), repeat=k):
                    c = law(perms, [conditions(t, s) for t, s in zip(kinds, x)], m)
                    if c:
                        laws[x] = c
                for x, y in itertools.product(laws, repeat=2):
                    if x != y and all(s <= t for s, t in zip(x, y)):
                        b, s = compare(laws[x], laws[y], ups)
                        tests, bad, strict = tests + len(ups), bad + b, strict + s
    return tests, bad, strict


def intervals_up(n, k, claim=True):
    """The interval theorem for |P| = k and L = all other positions. With claim=False the two events are exchanged."""
    tests = bad = strict = 0
    for a in lists(n):
        d = a[-1]
        perms = list(itertools.permutations(a))
        ups = up_sets(set(itertools.product(range(1, d + 1), repeat=n - k)))
        ends = [(l, u) for l in range(1, d + 1) for u in range(l, d + 1)]
        moves = [(b, c) for b in ends for c in ends if b[0] <= c[0] and b[1] <= c[1]]
        laws = {b: law(perms, b, n - k) for b in itertools.product(ends, repeat=k)}
        for pair in itertools.combinations_with_replacement(moves, k):
            low, high = laws[tuple(b for b, c in pair)], laws[tuple(c for b, c in pair)]
            if low and high and low is not high:
                b, s = compare(low, high, ups) if claim else compare(high, low, ups)
                tests, bad, strict = tests + len(ups), bad + b, strict + s
    return tests, bad, strict


if __name__ == "__main__":
    for n, m in ((3, 1), (3, 2), (4, 1), (4, 2), (5, 1)):
        tests, bad, strict = conjecture(n, m)
        assert bad == 0
        print(f"  conjecture, n = {n}, |L| = {m}: {tests} inequalities, {strict} strict, none violated")
    for n, k in ((3, 1), (3, 2), (4, 1), (4, 2), (4, 3)):
        tests, bad, strict = intervals_up(n, k)
        assert bad == 0
        print(f"  intervals, n = {n}, |P| = {k}: {tests} inequalities, {strict} strict, none violated")
    tests, bad, strict = intervals_up(4, 2, claim=False)
    assert bad > 0
    print(f"  control: with the two events exchanged {bad} of {tests} inequalities fail, as they must")
