"""Independent finite checks for the circular construction in two-letter-identities.

No external modules. Test the actual vertex sequence, without using a
formula for Euler tours in the uniqueness test. The paper does not rely
on enumeration. Pass --max-size 14 for the reported test.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations


def determined(word):
    """Check the definition directly. Identical parallel edges have no names."""
    mult = Counter(zip(word, word[1:]))
    pairs, counts = tuple(mult.keys()), tuple(mult.values())
    start, target = word[0], word[-1]
    choices = {i: [] for i in set(word)}
    for k, (a, b) in enumerate(pairs):
        choices[a].append((k, b))

    @lru_cache(maxsize=None)
    def count(current, left):
        if not any(left):
            return int(current == target)
        total = 0
        for k, v in choices[current]:
            if left[k]:
                remaining = left[:k] + (left[k]-1,) + left[k+1:]
                total += count(v, remaining)
                if total >= 2:
                    return 2
        return total

    answer = count(start, counts)
    count.cache_clear()
    return answer == 1


def check_size(m):
    # A fresh label is the least original position in its block.
    # Mark an edge as plain by testing consecutive original indices,
    # so the distinguished step m-1 -> 0 can never be plain.
    states = {((True,) * m, tuple(range(m)))}
    visited = set()
    final = set()
    counts = Counter()
    while states:
        state = states.pop()
        if state in visited:
            continue
        visited.add(state)
        flags, word = state
        if word not in final:
            if not determined(word):
                raise AssertionError(("ambiguous", word))
            final.add(word)
        active = tuple(i for i, f in enumerate(flags) if f)
        n = len(active)
        if n < 2:
            continue

        def place(arc, groups, name):
            w, f = list(word), list(flags)
            for pos in arc:
                f[pos] = False
            for group in groups:
                for pos in group:
                    w[pos] = min(group)
            result = (tuple(f), tuple(w))
            if result not in visited:
                states.add(result)
            counts[name] += 1

        for a in range(n):
            cyc = active[a:] + active[:a]
            for d in range(1, n // 2 + 1):
                arc = cyc[:d+1]
                place(arc, [(arc[0], arc[-1])], "simple")
            if n >= 4:
                i, j, k, l = cyc[:4]
                if i + 1 == j and j + 1 == k:
                    place(cyc[:3], [(i, j, k)], "triple")
                if i + 1 == j and k + 1 == l:
                    place(cyc[:4], [(i, k), (j, l)], "parallel")
    print(m, "states", len(visited), "words", len(final), dict(counts), flush=True)
    return len(final)


def check_incident(limit):
    tested = 0
    for m in range(4, limit + 1):
        for d in range(1, m // 2 + 1):
            arc = set(range(d + 1))
            pairs = {(x, y) for x, y in combinations(range(m), 2)
                     if (x in arc or y in arc) and min(y-x, m-y+x) < d}
            if len(pairs) != (3*d*d-d-2)//2:
                raise AssertionError(("incident", m, d, pairs))
            if (0, d) in pairs:
                raise AssertionError("a discarded factor became zero")
            tested += 1
    print("Incident counts", tested)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=11)
    size = parser.parse_args().max_size
    assert determined((0, 1, 0, 1))
    assert not determined((0, 1, 0, 2, 0))
    assert not determined((0, 2, 1, 0, 1))
    check_incident(100)
    total = sum(check_size(i) for i in range(1, size+1))
    print("PASS. Distinct completed vertex patterns:", total)


if __name__ == "__main__":
    main()
