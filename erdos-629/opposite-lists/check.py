"""Checks the example in note.md. Colours are 0..15; adding vectors of (Z/2)^4 is ^ on integers. Standard library only."""
A_PLANES = [(1, 10, 11), (1, 14, 15), (3, 13, 14), (7, 8, 15), (7, 10, 13)]
B_PLANES = [(2, 4, 6), (2, 9, 11), (3, 5, 6), (4, 8, 12), (5, 9, 12)]

def cosets(planes):
    out = set()
    for a, b, c in planes:
        assert a ^ b == c
        for t in range(16):
            out.add(frozenset((t, t ^ a, t ^ b, t ^ c)))
    return sorted(out, key=sorted)

def uncovered(A, B):
    """number of paintings (T = blue colours) with no all-blue set in A and no all-red set in B"""
    a = [sum(1 << x for x in s) for s in A]
    b = [sum(1 << x for x in s) for s in B]
    return sum(1 for T in range(1 << 16)
               if not any(m & T == m for m in a) and not any(m & T == 0 for m in b))

A, B = cosets(A_PLANES), cosets(B_PLANES)
assert len(A) == len(B) == 20 and all(len(s) == 4 for s in A + B)
assert uncovered(A, B) == 0
print('20 + 20 lists of 4 colours; paintings not covered: 0 of 65536')
pairs = [(s, t) for s in A for t in B if not s & t]
assert len(pairs) == 24
print('pairs of opposite lists with no common colour:', len(pairs), 'e.g.', sorted(pairs[0][0]), sorted(pairs[0][1]))
assert all(uncovered(A[:i] + A[i+1:], B) > 0 for i in range(20))
assert all(uncovered(A, B[:i] + B[i+1:]) > 0 for i in range(20))
print('every one of the 40 lists is needed')
print('ALL CHECKS PASSED')
