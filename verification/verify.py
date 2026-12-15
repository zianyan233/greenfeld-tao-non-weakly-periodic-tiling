#!/usr/bin/env python3
"""Exact finite regression and independent forward/reverse tiling checks."""
from functools import lru_cache
from itertools import product
from math import factorial


@lru_cache(maxsize=None)
def color(d, z):
    """Color of the containing factorial band; magnitudes below 2 are unset."""
    z = abs(z)
    if z < 2:
        return None
    m, end = 2, 6
    while z >= end:
        m += 1
        end *= m + 1
    return m % d


def tube_labels(x):
    d = len(x)
    labels = []
    support = {j for j, z in enumerate(x) if z != 0}
    for i in range(d):
        off = support - {i}
        if off and (len(off) > 1 or off == {(i + 1) % d}):
            if all(color(d, x[j]) == i for j in off):
                labels.append(i)
    return labels


def translated(x, sign):
    labs = tube_labels(tuple(y // 2 for y in x))
    assert len(labs) <= 1, (x, labs)
    return tuple(y + sign * (j in labs) for j, y in enumerate(x))


def anchor(x):
    return translated(tuple(2 * t for t in x), 1)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def covered_by(y, bits):
    """Directly enumerate all 2^d candidate origins and test the range."""
    hits = []
    for b in bits:
        a = tuple(t - s for t, s in zip(y, b))
        # An anchor moves by at most 1 and all anchor base coordinates are even.
        x = tuple(t // 2 for t in a)
        if anchor(x) == a:
            hits.append((a, b))
    return hits


def check_tiling(y, bits):
    u = translated(y, -1)
    assert translated(u, 1) == y
    a = anchor(tuple(t // 2 for t in u))
    f = tuple(t % 2 for t in u)
    assert add(a, f) == y
    assert covered_by(y, bits) == [(a, f)], y


def check_direction(v, bits):
    d = len(v)
    i = next(i for i in range(d)
             if v[(i + 1) % d] != 0 or sum(t != 0 for t in v) >= 3)
    # A selected direction must leave a nonempty, allowable off-axis support.
    m = d * (2 + sum(map(abs, v))) + i
    n = factorial(m)
    p = tuple(n * t for t in v)
    assert tube_labels(p) == [i], (d, v, i)
    y = tuple(2 * t for t in p)
    assert anchor(p) != y
    hits = covered_by(y, bits)
    assert len(hits) == 1 and hits[0][0] != y
    return y


def main():
    checks = 0
    for d in range(3, 7):
        for m in range(2, 51):
            lo, hi = factorial(m), factorial(m + 1)
            for sign in (1, -1):
                for value, want in [(lo, m % d), (hi - 1, m % d),
                                    (hi, (m + 1) % d)]:
                    assert color(d, sign * value) == want
                    checks += 1
    print(f"factorial-boundary checks: {checks}")
    for d, direction_radius, tiling_radius in [(3, 8, 12), (4, 3, 3),
                                                 (5, 2, 2), (6, 1, 1)]:
        bits = tuple(product((0, 1), repeat=d))
        assert anchor((0,) * d) == (0,) * d
        ndir = nbox = nb = 0
        for v in product(range(-direction_radius, direction_radius + 1), repeat=d):
            if any(v):
                y = check_direction(v, bits)
                ndir += 1
                if ndir % 19 == 1:
                    for delta in product((-2, 0, 1), repeat=min(2, d)):
                        check_tiling(add(y, delta + (0,) * (d - len(delta))), bits)
                        nb += 1
        for y in product(range(-tiling_radius, tiling_radius + 1), repeat=d):
            check_tiling(y, bits)
            nbox += 1
        print(f"d={d}: {ndir} blocked directions, {nbox} box points, "
              f"{nb} neighborhoods of large witnesses")
    print("PASS: exact finite checks; unbounded claim proved separately.")


if __name__ == "__main__":
    main()
