# Proposition 21 (check only; the proof in the text is by hand). Six different angles such that every five of them form, up to rotation,
# {0,+-36,+-108} (in Z_10) or {0,+-45,+-135} (in Z_8) degrees: none exist.
from itertools import combinations
def shape(s, n):                       # cyclic gaps up to rotation and reflection
    s = sorted(s); g = [(s[(i + 1) % len(s)] - s[i]) % n for i in range(len(s))]
    r = [tuple(g[i:] + g[:i]) for i in range(len(g))]; r += [t[::-1] for t in r]; return min(r)
for n in (8, 10):
    A = shape([0, 1, n - 1, 3, n - 3], n)
    six = [c for c in combinations(range(n), 6) if all(shape(f, n) == A for f in combinations(c, 5))]
    print('unit', 360 // n, 'degrees: five-point shape', A, 'six-point sets:', six); assert not six
