"""Checks the seven upper bounds in proof.md by building every example in full.

A pair (A, B) of families of colour sets is an (a,b)-pair if all sets in A have size a, all sets in B
have size b, and every blue/red painting of the colours has an all-blue set of A or an all-red set of B.
Sets are Python integers used as bit masks. Needs numpy. k = 17 has 16 million sets and needs a few GB of memory.
usage: python3 check.py [k ...]"""
import itertools, sys
import numpy as np

def shift(F, s): return [x << s for x in F]
def join(F, G): return [x | y for x in F for y in G]
def flip(J): return J[1], J[0], J[2]

def OR(J, K):                       # Rule 1
    return J[0] + shift(K[0], J[2]), join(J[1], shift(K[1], J[2])), J[2] + K[2]
def AND(J, K): return flip(OR(flip(J), flip(K)))

def switch(J0, J1, J2):             # Rule 2
    s, t = J0[2], J0[2] + J1[2]
    return (join(J0[0], shift(J1[0], s)) + shift(J2[0], t),
            join(J0[1], shift(J2[1], t)) + shift(J1[1], s), t + J2[2])

def blow_up(outer, J):              # Rule 3
    def side(z):
        out = []
        for p in outer[z]:
            cur = [0]
            for i in range(outer[2]):
                if p >> i & 1: cur = join(cur, shift(J[z], i * J[2]))
            out += cur
        return out
    return side(0), side(1), outer[2] * J[2]

def pairs_step(J):                  # Rule 4 (Hanson, MacGillivray, Toft)
    A, B, n = J; k = A[0].bit_count() + 2
    P = [3 << (n + 2 * i) for i in range(k)]
    T = [[], []]
    for t in itertools.product((0, 1), repeat=k):
        T[sum(t) % 2].append(sum(1 << (n + 2 * i + t[i]) for i in range(k)))
    return join(A, P) + T[0], join(B, P) + T[1 if k % 2 == 0 else 0], n + 2 * k

def uncovered(J):                   # all 2^n paintings
    A, B, n = J
    blue, red = np.zeros(1 << n, bool), np.zeros(1 << n, bool)
    blue[A] = True; red[B] = True
    for h in (blue, red):
        for i in range(n):
            v = h.reshape(-1, 2, 1 << i); v[:, 1] |= v[:, 0]
    return int((~(blue | red[::-1])).sum())

def shape(J): return len(J[0]), len(J[1]), J[0][0].bit_count(), J[1][0].bit_count(), J[2]

p = ([1], [1], 1)                                       # one colour
tri = ([3, 5, 6], [3, 5, 6], 3)                         # triangle
L = [sum(1 << (x + i) % 7 for x in (0, 1, 3)) for i in range(7)]
fano = (L, L, 7)                                        # Fano plane
d21, d12 = AND(p, p), OR(p, p)
q = OR(d21, d21); r = flip(q)                           # (2,2)
j4 = pairs_step(q); i4 = flip(j4)                       # (4,4)
s4 = pairs_step(tri)                                    # (4,4)
h5 = pairs_step(fano)                                   # (5,5)
SMALL = dict(p=p, d21=d21, d12=d12, tri=tri, fano=fano, q=q, r=r, j4=j4, i4=i4, s4=s4, h5=h5)

def k8():
    x = OR(j4, j4)
    return AND(x, x)
def k11():
    u = AND(OR(d21, q), fano); v = OR(AND(d12, q), fano); f = AND(fano, fano)
    return AND(OR(u, OR(u, h5)), OR(f, OR(f, AND(v, v))))
def k12(): return blow_up(j4, fano)
def k13():
    x = switch(d21, OR(d21, OR(d21, OR(d21, r))), j4)   # (4,5)
    j1 = OR(flip(OR(j4, x)), blow_up(fano, fano))       # (9,13)
    y = OR(AND(d12, q), fano)                           # (3,5)
    j2 = flip(OR(flip(y), OR(h5, h5)))                  # (13,5)
    return switch(OR(j4, j4), j1, j2)
def k14():
    w = OR(AND(d12, AND(d12, r)), AND(OR(p, d12), fano))  # (4,5)
    j = OR(AND(w, h5), blow_up(fano, fano))             # (9,14)
    return switch(h5, j, flip(j))
def k16(): return blow_up(j4, s4)
def k17():
    e = AND(i4, i4)                                     # (8,4)
    x = AND(OR(j4, i4), AND(OR(AND(OR(d21, r), fano), h5), OR(e, e)))
    y = AND(OR(e, AND(OR(AND(d12, r), fano), h5)), blow_up(fano, fano))
    return OR(x, y)

WANT = {8: (1024, 1152), 11: (20367, 25195), 12: (38416, 57624), 13: (154595, 172551),
        14: (417971, 417971), 16: (2560000, 3840000), 17: (7182621, 9264145)}

if __name__ == '__main__':
    for name, J in SMALL.items():
        assert uncovered(J) == 0, name
        print('small pair', name, shape(J), 'uncovered paintings: 0')
    w = [uncovered((j4[0][:i] + j4[0][i+1:], j4[1], 12)) for i in range(16)]
    assert min(w) > 0
    print('test of the test: dropping any one set of A from j4 is noticed')
    x = switch(d21, OR(d21, OR(d21, OR(d21, r))), j4)   # Rule 2 on 24 colours
    assert uncovered(x) == 0
    print('Rule 2 example', shape(x), 'uncovered paintings: 0')
    for k in [int(z) for z in sys.argv[1:]] or sorted(WANT):
        A, B, n = globals()['k%d' % k]()
        assert (len(A), len(B)) == WANT[k]
        assert all(z.bit_count() == k for z in A) and all(z.bit_count() == k for z in B)
        assert max(A).bit_length() <= n and max(B).bit_length() <= n
        print('k = %d: %d + %d = %d sets of size %d, %d colours' % (k, len(A), len(B), len(A) + len(B), k, n), flush=True)
        del A, B
    print('ALL CHECKS PASSED')
