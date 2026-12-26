#!/usr/bin/env python3
"""Run with Python 3.9+ using only the standard library. Assertions must be on."""
from itertools import product
from functools import reduce
from operator import xor


def check_small(s, cap):
    # DP on multisets, with no assumption about the sizes of the recovery sets.
    Q = 2**s
    base = cap + 1
    N = base**(Q-1)
    options = [[] for _ in range(s)]
    # A minimal set is linearly independent. Even dependent sets are
    # harmless, and here we include every subset of distinct column types.
    for mask in range(1, 1 << (Q-1)):
        labels = [x for x in range(1, Q) if mask & (1 << (x-1))]
        v = reduce(xor, labels)
        if v and v & (v-1) == 0:
            options[v.bit_length()-1].append((mask, sum(base**(x-1) for x in labels)))
    # Keep inclusion-minimal sets so the recurrence has few branches.
    for i, choices in enumerate(options):
        minimal = []
        for mask, w in choices:  # proper submasks precede their supersets
            if all(m & mask != m for m, _ in minimal):
                minimal.append((mask, w))
        options[i] = minimal
    tables = [bytearray(N) for _ in range(s)]
    best = {}
    for j, digits in enumerate(product(range(base), repeat=Q-1)):
        f = (0,) + digits[::-1]
        support = sum(1 << (x-1) for x in range(1, Q) if f[x])
        k = cap*Q
        for i, (table, choices) in enumerate(zip(tables, options)):
            value = max((1+table[j-w] for mask, w in choices
                         if mask & support == mask), default=0)
            table[j] = value
            k = min(k, value)
            e = 1 << i
            boundary = sum(abs(f[x]-f[x ^ e]) for x in range(1, Q)
                           if x < (x ^ e))
            assert boundary <= 3*(sum(f)-2*value+f[e])
        n = sum(f)
        if k and (k not in best or n < best[k][0]):
            best[k] = (n, [])
        if k and best[k][0] == n:
            best[k][1].append(f)
    # Count all optimizers at two below the endpoint, including any
    # qualifying for more requests with that same length.
    target = cap*Q//2 - 2
    optimum = min(v[0] for t, v in best.items() if t >= target)
    lists = [f for t, (n, fs) in best.items() if t >= target and n == optimum for f in fs]
    missing = {tuple(x for x in range(1, Q) for _ in range(cap-f[x])) for f in lists}
    lines = {tuple(sorted((x, y, x ^ y))) for x in range(1, Q) for y in range(1, x)}
    assert optimum == cap*(Q-1)-3 and missing == lines
    minima = [min(v[0] for t, v in best.items() if t >= a) for a in range(1, cap*Q//2+1)]
    print(f"s={s} cap={cap}  lists={N}  minima={minima}  line deletions={len(lines)}")
    if (s, cap) == (4, 1):
        # A separate exact classification test for two disjoint deletions.
        opt = minima[3]
        deficits = {tuple(x for x in range(1, Q) if f[x] == 0)
                    for t, (n, fs) in best.items() if t >= 4 and n == opt for f in fs}
        two = {tuple(sorted(a+b)) for a in lines for b in lines if set(a).isdisjoint(b)}
        assert opt == 9 and deficits == two
        print(f"s=4  k=4  double line deletions={len(two)}")


def block(s, a, plus):
    # Count internal edges directly by fixing the active bit and examining
    # its block. This bypasses the influence inequality used in the proof.
    Q = 1 << s
    B = ((s*Q-1)//a).bit_length()
    assert 1 <= a <= Q//4 and 64*B < s
    w = (s*Q//(16*a*B)).bit_length()-1
    W = 1 << w
    assert 16*a*B*W <= s*Q < 32*a*B*W
    def outside(b):
        return (W-1)**b << (s-b*w)
    left, right = 0, s//w
    while left+1 < right:
        b = (left+right)//2
        size = Q-outside(b)
        move = size < 2*a+Q//W if plus else size <= 2*a-Q//W
        if move:
            left = b
        else:
            right = b
    b = right if plus else left
    z = outside(b)
    assert b > 0
    inactive = z//2 if b*w < s else None
    active = (W//2-1) * (W-1)**(b-1) << (s-w*b)
    if inactive is not None:
        assert active <= inactive
    if plus:
        # Edges meeting the complement = outside vertices - outside pairs.
        n, k, pairs = Q-z, a, Q//2-z+active
        assert n >= 2*a+Q//W
    else:
        # An outside pair at the origin is read as one singleton.
        n, k, pairs = z-1, Q//2-a, active
        assert Q-z <= 2*a-Q//W
    excess = n-2*k+int(not plus)
    assert pairs >= k
    assert a*B <= 512*s*excess and s*excess < 64*a*B
    return w, b, n, k, pairs, excess


def check_large():
    for s in [1024, 2048, 4096, 8192]:
        for a in [2**(s-2), 2**(s-3)+5, 2**(s-4)-3]:
            for sign in [False, True]:
                w, b, n, k, pairs, d = block(s, a, sign)
                if a == 2**(s-2) and not sign:
                    # Values rounded down, in parts per million of Q.
                    print(f"s={s}  w={w}  blocks={b}  n/Q ppm={10**6*n >> s}  "
                          f"repairs/Q ppm={10**6*pairs >> s}")
    # Check a tuned, smaller block example separately.
    s, w, b = 128, 5, 20
    z = 31**b << (s-w*b)
    pairs = 15*31**(b-1) << (s-w*b)
    assert pairs >= 2**(s-2) and z-1 < 5*2**(s-3)-1
    print(f"s=128  w=5  blocks=20  n={z-1}  repairs={pairs}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_small(3, 2)
    check_small(4, 1)
    check_large()
    print("PASS")
