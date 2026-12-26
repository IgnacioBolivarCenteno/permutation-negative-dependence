"""Every step of the proof, tested on its own with exact integers.

Notation of the paper: S(a, B, f) is the sum of f(a o s) over the bijections s from positions to labels with a[s(p)] in B[p] for the
constrained positions p = 0, ..., k-1, and Z(a, B) = S(a, B, 1). Position p and label i are removed with removed(B, p) and removed(a, i).
The function f is an increasing function >= 0 of the coordinates k, ..., n-1.
"""
import itertools
import random

INF = float("inf")


def arrangements(a, sets):
    """All (s, a o s) that satisfy the conditions; s[q] is the label at position q."""
    for s in itertools.permutations(range(len(a))):
        if all(a[s[q]] in b for q, b in enumerate(sets)):
            yield s, tuple(a[i] for i in s)


def total(a, sets, f):
    return sum(f(x[len(sets):]) for _, x in arrangements(a, sets))


def one(x):
    return 1


def removed(items, i):
    return items[:i] + items[i + 1:]


def random_increasing(rng, r, top):
    """A sum of indicators of up-sets {x : x_t >= c_t for all t}, with weights 1, 2, 3."""
    parts = [(rng.randint(1, 3), [rng.randint(-1, top) for _ in range(r)]) for _ in range(3)]
    return lambda x: sum(w for w, c in parts if all(s >= t for s, t in zip(x, c)))


def combination_lemma(top):
    """Lemma 2.1 for all integers between 0 and top; without either hypothesis the conclusion fails."""
    count = 0
    fails = [0, 0]
    for x, x2, y, z, b, m, k in itertools.product(range(top + 1), repeat=7):
        if x > x2:
            continue
        h1, h2 = (x + y) * k <= z * (b + m), y * (b + k) <= (x2 + z) * m
        conclusion = (x + y) * (b + k) <= (x2 + z) * (b + m)
        if h1 and h2:
            assert conclusion
            count += 1
        elif not conclusion:
            fails[0] += h1
            fails[1] += h2
    assert min(fails) > 0
    return count


def raising_step(a, a2, j, sets, f, convex=True):
    """All statements in the proof of Lemma 2.2 for the lists a, a2, equal except a[j] <= a2[j]. Returns whether S(a, B, f) Z(a2, B) <= S(a2, B, f) Z(a, B)."""
    k = len(sets)
    part = {}
    for name, c in (("a", a), ("a2", a2)):
        for g_name, g in (("f", f), ("1", one)):
            by_position = [0] * len(a)
            for s, x in arrangements(c, sets):
                by_position[s.index(j)] += g(x[k:])
            part[name, g_name] = by_position
            assert sum(by_position) == total(c, sets, g)
    enter = [p for p in range(k) if a2[j] in sets[p] and a[j] not in sets[p]]
    leave = [p for p in range(k) if a[j] in sets[p] and a2[j] not in sets[p]]
    common = [q for q in range(len(a)) if q not in enter and q not in leave]
    assert all(part["a", g][p] == 0 for p in enter for g in "f1") and all(part["a2", g][p] == 0 for p in leave for g in "f1")
    assert all(part["a", "1"][q] == part["a2", "1"][q] and part["a", "f"][q] <= part["a2", "f"][q] for q in common)
    s, n, s2, n2 = sum(part["a", "f"]), sum(part["a", "1"]), sum(part["a2", "f"]), sum(part["a2", "1"])
    if convex:
        for p, c, moved, other in [(p, a, a[j], 1) for p in enter] + [(p, a2, a2[j], -1) for p in leave]:
            rest = removed(sets, p)
            for g_name, g, whole in (("f", f, (s, s2)), ("1", one, (n, n2))):
                # position p holds the moving label: the sum over the list without j
                assert part["a2" if other == 1 else "a", g_name][p] == total(removed(c, j), rest, g)
                # split by the label i at position p
                assert whole[0 if other == 1 else 1] == sum(total(removed(c, i), rest, g) for i in range(len(a)) if c[i] in sets[p])
            for i in range(len(a)):
                if c[i] in sets[p]:
                    assert i != j and other * (c[i] - moved) >= 0
        for p in enter:
            assert s * part["a2", "1"][p] <= part["a2", "f"][p] * n
        for p in leave:
            assert part["a", "f"][p] * n2 <= s2 * part["a", "1"][p]
    return s * n2 <= s2 * n


def raising_lemma(rng, trials):
    seen = {"enter and leave together": 0, "one side impossible": 0}
    for _ in range(trials):
        n = rng.randint(2, 6)
        k = rng.randint(1, n - 1)
        a = [rng.randint(0, 6) for _ in range(n)]
        j = rng.randrange(n)
        a2 = a[:j] + [rng.randint(a[j], 7)] + a[j + 1:]
        sets = []
        for _ in range(k):
            l, u = rng.randint(0, 6), rng.randint(0, 7)
            sets.append(range(min(l, u), max(l, u) + 1))
        f = random_increasing(rng, n - k, 7)
        assert raising_step(a, a2, j, sets, f)
        inside = [(a[j] in b, a2[j] in b) for b in sets]
        seen["enter and leave together"] += (True, False) in inside and (False, True) in inside
        seen["one side impossible"] += (total(a, sets, one) == 0) != (total(a2, sets, one) == 0)
    assert min(seen.values()) > 0
    return seen


def raising_control(rng, trials):
    """With arbitrary sets in place of intervals the lemma fails."""
    fails = 0
    for _ in range(trials):
        a = [rng.randint(0, 5) for _ in range(4)]
        a2 = [rng.randint(a[0], 6)] + a[1:]
        sets = [frozenset(v for v in range(7) if rng.random() < 0.5) for _ in range(2)]
        fails += not raising_step(a, a2, 0, sets, random_increasing(rng, 2, 6), convex=False)
    assert fails > 0
    return fails


def moving_intervals(rng, trials):
    """Section 3: the split at one position, the identity behind the comparison, and the way from B to B' through [l_p, u'_p]."""
    for _ in range(trials):
        n = rng.randint(2, 6)
        k = rng.randint(1, n - 1)
        a = [rng.randint(0, 6) for _ in range(n)]
        f = random_increasing(rng, n - k, 7)
        low, high = [], []
        for _ in range(k):
            l, l2 = sorted(rng.randint(-1, 5) for _ in range(2))
            u, u2 = sorted(rng.randint(2, 7) for _ in range(2))
            low.append(range(l, max(l, u) + 1))
            high.append(range(l2, max(l2, u, u2) + 1))
        n_low, n_high = total(a, low, one), total(a, high, one)
        if not n_low or not n_high:
            continue
        middle = [range(b.start, c.stop) for b, c in zip(low, high)]
        path = [middle[:i] + low[i:] for i in range(k + 1)] + [high[:i] + middle[i:] for i in range(1, k + 1)]
        assert path[0] == low and path[k] == middle and path[-1] == high
        for step, (b, c) in enumerate(zip(path, path[1:])):
            p = step % k
            assert all(b[q] == c[q] for q in range(k) if q != p)
            n_b, n_c = total(a, b, one), total(a, c, one)
            assert n_b >= min(n_low, n_high) and n_c >= min(n_low, n_high)
            values = [(total(removed(a, i), removed(b, p), f), total(removed(a, i), removed(b, p), one)) for i in range(n)]
            for i, i2 in itertools.product(range(n), repeat=2):
                if a[i] <= a[i2]:
                    assert values[i][0] * values[i2][1] >= values[i2][0] * values[i][1]
            groups = [[i for i in range(n) if a[i] in b[p] and a[i] not in c[p]], [i for i in range(n) if a[i] in b[p] and a[i] in c[p]],
                      [i for i in range(n) if a[i] in c[p] and a[i] not in b[p]]]
            assert all(a[i] <= a[i2] for r, t in ((0, 1), (0, 2), (1, 2)) for i in groups[r] for i2 in groups[t])
            (f1, n1), (f0, n0), (f2, n2) = [(sum(values[i][0] for i in g), sum(values[i][1] for i in g)) for g in groups]
            s_b, s_c = total(a, b, f), total(a, c, f)
            assert (s_b, n_b, s_c, n_c) == (f1 + f0, n1 + n0, f2 + f0, n2 + n0)
            assert s_b * n_c - s_c * n_b == (f1 * n2 - f2 * n1) + (f1 * n0 - f0 * n1) + (f0 * n2 - f2 * n0)
            assert min(f1 * n2 - f2 * n1, f1 * n0 - f0 * n1, f0 * n2 - f2 * n0) >= 0
        assert total(a, low, f) * n_high >= total(a, high, f) * n_low


if __name__ == "__main__":
    rng = random.Random(1)
    print(f"  Lemma 2.1: {combination_lemma(4)} integer cases; it fails if one of its two hypotheses is dropped")
    print(f"  Lemma 2.2 and all steps of its proof: 4000 random cases, among them {raising_lemma(rng, 4000)}")
    print(f"  control: with arbitrary sets in place of intervals it fails in {raising_control(rng, 3000)} of 3000 cases")
    moving_intervals(rng, 2500)
    print("  Section 3 and all steps of its proof: 2500 random cases")
