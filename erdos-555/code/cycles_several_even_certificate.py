#!/usr/bin/env python3
"""Exact checker for Step 5 of Theorem H on the page proof-cycles-several-even.md
(standard library only, all numbers are fractions).

    python3 cycles_several_even_certificate.py            check the certificate (exit 0 if valid)
    python3 cycles_several_even_certificate.py --fault X  damage a copy of it in memory in the way X;
                                                          it must be rejected (exit 1)
    python3 cycles_several_even_certificate.py --faults   all damages in turn; exit 0 only if
                                                          the certificate is valid and every
                                                          damaged copy is rejected

A type is a side, X or Y, and one letter for each of the three colours:
  H, Q, I   the point is in the large component of this colour, with cover value 1, 1/2, 0;
  B         it is in the small component of x0 (possible only if x0 is in a small component);
  o         it is in another small component.  In small components all values are 1/2.
The file gives only the branching types and the multipliers.  The types, the clashes,
the links, the components and all sums are computed here.

A tree is [type, tree if present, tree if absent].  A leaf is
[alpha, beta, [y1, ..., y6], [[colour, type, y], ...]]: y1..y3 belong to the large components
of the colours 0, 1, 2, y4..y6 to the small components of x0, and each entry of the last list
to the small component of this colour that contains the points of this type.
"""
import json
import os
import random
import sys
import time
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data',
                    'cycles-several-even-certificate.json')
VALUE = {'H': F(1), 'Q': F(1, 2), 'I': F(0), 'B': F(1, 2), 'o': F(1, 2)}
sys.setrecursionlimit(20000)


class Rejected(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Rejected(text)


def part(letter):
    return 'D' if letter in 'HQI' else letter


def meets(a, b):
    return part(a) == part(b) and VALUE[a] + VALUE[b] >= 1


def make_types(letters0):
    """All types that are possible together with a point x0 of X with the given letters."""
    choice = ['HQIo' + ('B' if a == 'B' else '') for a in letters0]
    out = []
    for word in map(''.join, product(*choice)):
        # fact (a): the pair z, x0 has a colour; the letters of x0 are never o
        if not any(meets(a, b) for a, b in zip(word, letters0)):
            continue
        out.append('Y' + word)
        if 'H' in word or word.count('I') <= 1:      # Step 3
            out.append('X' + word)
    return out


def relations(types):
    clash = {t: set() for t in types}
    link = {t: (set(), set(), set()) for t in types}
    for a in types:
        for b in types:
            if a[0] == 'Y' and b[0] == 'Y':
                continue
            common = [i for i in range(3) if meets(a[i + 1], b[i + 1])]
            if not common:
                clash[a].add(b)
            elif len(common) == 1 and a[common[0] + 1] == 'o':
                link[a][common[0]].add(b)
    return clash, link


def check_leaf(node, present, alive, link, x_bound, z_bound):
    al, be, main, extra = F(node[0]), F(node[1]), [F(y) for y in node[2]], node[3]
    need(al >= 0 and be >= 0 and al + be > 0, 'alpha, beta')
    need(len(main) == 6 and min(main) >= 0, 'negative multiplier')
    total = sum(main)
    cover = {t: sum((main[i] if part(t[i + 1]) == 'D' else main[i + 3] if t[i + 1] == 'B' else 0)
                    * VALUE[t[i + 1]] for i in range(3)) for t in alive}
    for i, seed, y in extra:
        y = F(y)
        need(y >= 0 and i in (0, 1, 2) and seed in present and seed[i + 1] == 'o', 'bad component')
        chain, todo = {seed}, [seed]
        while todo:
            for t in link[todo.pop()][i]:
                if t in present and t not in chain:
                    chain.add(t)
                    todo.append(t)
        total += y
        for t in alive:
            if any(t in link[u][i] for u in chain):
                need(t[i + 1] == 'o', 'letter')
                cover[t] += y / 2
    for t in alive:
        need(cover[t] >= be + (al if t[0] == 'X' else 0), 'type %s is not covered' % t)
    need(total <= al * x_bound + be * z_bound, 'the multipliers are too large')


def check_tree(letters0, tree, x_bound, z_bound):
    types = make_types(letters0)
    clash, link = relations(types)
    root = 'X' + letters0
    need(root in types and root not in clash[root], 'root')
    leaves = 0
    stack = [(tree, frozenset([root]), frozenset(types) - clash[root])]
    while stack:
        node, present, alive = stack.pop()
        need(present <= alive, 'a present type was removed')
        if len(node) == 4:
            check_leaf(node, present, alive, link, x_bound, z_bound)
            leaves += 1
            continue
        need(len(node) == 3, 'shape of the tree')
        t, yes, no = node
        need(t in alive and t not in present, 'branching type')
        # if t clashes with itself or with a present type, 'present <= alive' fails below
        stack.append((yes, present | {t}, alive - clash[t]))
        stack.append((no, present, alive - {t}))
    return len(types), leaves


def check(cert, quiet=True):
    x_bound, z_bound = F(cert['x_bound']), F(cert['z_bound'])
    want = {''.join(c) for c in combinations_with_replacement('IQB', 3) if c.count('I') <= 1}
    need(len(want) == 7 and set(cert['trees']) == want, 'the seven cases')
    total = 0
    for letters0 in sorted(want):
        nt, nl = check_tree(letters0, cert['trees'][letters0], x_bound, z_bound)
        total += nl
        if not quiet:
            print('  x0 = %s  %3d types  %3d leaves' % (letters0, nt, nl))
    return x_bound, z_bound, total


def leaves_of(tree):
    out, todo = [], [tree]
    while todo:
        a = todo.pop()
        if len(a) == 4:
            out.append(a)
        else:
            todo += a[1:]
    return out


def damage(name):
    """Copies of the certificate that must all be rejected."""
    def fresh():
        return json.load(open(DATA))
    rng = random.Random(5)
    out = []
    if name in ('three', 'four'):
        key, vals = (('x_bound', ('29/10', '299/100')) if name == 'three'
                     else ('z_bound', ('39/10', '399/100')))
        for v in vals:
            c = fresh()
            c[key] = v
            out.append(c)
    elif name == 'case':
        for k in list(fresh()['trees']):
            c = fresh()
            del c['trees'][k]
            out.append(c)
    elif name == 'lower':
        for _ in range(40):
            c = fresh()
            leaf = rng.choice(leaves_of(c['trees'][rng.choice(sorted(c['trees']))]))
            where = [(leaf[2], i) for i in range(6) if F(leaf[2][i]) > 0] + [(e, 2) for e in leaf[3]]
            box, i = rng.choice(where)
            box[i] = str(F(box[i]) + F(-1, 20))
            out.append(c)
    elif name == 'branch':                 # use the 'absent' tree also for 'present', or the
        for k in sorted(fresh()['trees']):  # other way round, at the root of each tree
            for j in (1, 2):
                c = fresh()
                c['trees'][k][3 - j] = c['trees'][k][j]
                out.append(c)
    elif name == 'cut':                    # the first leaf instead of the whole tree
        for k in sorted(fresh()['trees']):
            c = fresh()
            c['trees'][k] = leaves_of(c['trees'][k])[-1]
            out.append(c)
    return out


FAULTS = ['three', 'four', 'case', 'lower', 'branch', 'cut']


def rejected(cert):
    try:
        check(cert)
    except (Rejected, KeyError, IndexError):
        return True
    return False


def main():
    arg = sys.argv[1:]
    t0 = time.time()
    if len(arg) == 2 and arg[0] == '--fault' and arg[1] in FAULTS:
        copies = damage(arg[1])
        bad = sum(map(rejected, copies))
        print('%s: %d of %d damaged copies rejected' % (arg[1], bad, len(copies)))
        return 1 if bad == len(copies) else 0
    if arg and arg != ['--faults']:
        print(__doc__)
        return 2
    try:
        x_bound, z_bound, total = check(json.load(open(DATA)), quiet=False)
        need((x_bound, z_bound) == (3, 4), 'wrong bounds')
    except (Rejected, KeyError, IndexError) as e:
        print('REJECTED: %s' % e)
        return 1
    print('VALID: |X| <= %s nu or |Z| <= %s nu  (%d leaves)' % (x_bound, z_bound, total))
    ok = True
    if arg:
        for name in FAULTS:
            copies = damage(name)
            bad = sum(map(rejected, copies))
            ok &= bad == len(copies)
            print('  %-7s %2d of %2d damaged copies rejected' % (name, bad, len(copies)))
    print('[%.1fs]' % (time.time() - t0))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
