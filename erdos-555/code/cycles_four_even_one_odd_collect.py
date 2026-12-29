#!/usr/bin/env python3
"""Puts the results of the two checking programs together, for proof-cycles-four-even-one-odd.md (Sections 6 and 8).

Usage:  python3 cycles_four_even_one_odd_collect.py ORDER RESULTS1 RESULTS2 [ROOT...]

ORDER is a file with the roots in their order. RESULTS1 and RESULTS2 are folders with the output of the first and of the
second checking program, one file for each call. For each of the two programs it is tested that

- no call has refused a file or has ended without a result,
- for every root all parts K = 0, ..., M-1 are there, with the same M, D, number of branches and excluded classes,
  and every branch at the depth D was followed in one of them,
- every root excludes only classes that stand before it in ORDER, so that statement (a) of Section 6 holds.

Then the end step: all 12 classes of point types that Lemma 4 allows are in the list, so only star types are left, and
T <= 5 (Section 6). Only if all this holds, for both programs, the last line is "PROVED" and the exit code is 0.

With names of roots at the end, only these roots are looked at. Then the last line is never PROVED.
"""
import itertools
import os
import re
import sys

LINE = re.compile(r'ACCEPTED (\S{5}) part (\d+) of (\d+) depth (\d+) others (\d+) of (\d+) branches '
                  r'nodes (\d+)(.*) uses(.*)')
errors = []


def read(folder):
    """root -> list of (part, parts, depth, others, branches, nodes, rest, excluded classes)"""
    results = {}
    for name in sorted(os.listdir(folder)):
        with open(os.path.join(folder, name)) as f:
            text = f.read().strip()
        m = LINE.fullmatch(text)
        if not m:
            errors.append(f'{folder}/{name}: {text[:200] or "empty"}')
            continue
        entry = [int(x) for x in m.groups()[1:7]] + [m[8], frozenset(m[9].split())]
        results.setdefault(m[1], []).append(entry)
    return results


def accepted(program, root, entries, before):
    """tests the parts of one root; returns the excluded classes, or None"""
    if not entries:
        errors.append(f'{program}: no result for {root}')
        return None
    _, parts, depth, _, branches, _, _, uses = entries[0]
    for e in entries:
        if (e[1], e[2], e[4], e[7]) != (parts, depth, branches, uses):
            errors.append(f'{program}: the parts of {root} do not belong together')
            return None
    if sorted(e[0] for e in entries) != list(range(parts)):
        errors.append(f'{program}: {root} has {len(entries)} parts of {parts}, or some of them twice')
        return None
    if sum(branches - e[3] for e in entries) != branches:
        errors.append(f'{program}: not all branches of {root} were followed')
        return None
    if not uses <= before:
        errors.append(f'{program}: {root} excludes {" ".join(sorted(uses - before))}, which is not before it')
        return None
    return uses


def size(entries):
    """number of nodes, from the output of the first program: the nodes above the parts are in every part"""
    total = 0
    for i, e in enumerate(entries):
        above, skipped, skippedabove = map(int, re.fullmatch(r' above (\d+) skipped (\d+) above (\d+)', e[6]).groups())
        total += e[5] + skipped - (above + skippedabove if i else 0)
    return total


def pointclasses():
    """Lemma 4: a point type has a hub or at most one zero among its four even values"""
    result = set()
    for v in itertools.combinations_with_replacement('1h0', 4):
        if '1' in v or v.count('0') <= 1:
            result.add(''.join(v) + 'p')
    return result


def main():
    if len(sys.argv) < 4:
        sys.exit('usage: collect.py ORDER RESULTS1 RESULTS2 [ROOT...]')
    with open(sys.argv[1]) as f:
        order = f.read().split()
    named = sys.argv[4:]
    if len(set(order)) != len(order) or not set(named) <= set(order):
        sys.exit('wrong list of roots')
    first, second = read(sys.argv[2]), read(sys.argv[3])
    done, total = set(), 0
    for i, root in enumerate(order):
        if named and root not in named:
            continue
        before = set(order[:i])
        a = accepted('program 1', root, first.get(root), before)
        b = accepted('program 2', root, second.get(root), before)
        if a is None or b is None:
            continue
        if a != b:
            errors.append(f'{root}: the two programs did not see the same file')
            continue
        n = size(first[root])
        done.add(root)
        total += n
        print(f'{root} accepted by both programs, {n:,} nodes')
    for e in errors:
        print('ERROR', e)
    if named:
        ok = not errors and done == set(named)
        if not ok:
            print(f'NOT ACCEPTED: {len(done)} of {len(named)} named roots are accepted')
            return 1
        print(f'{len(done)} named roots accepted. This shows statement (a) of Section 6 for these roots only; '
              'it does not prove the theorem.')
        return 0
    missing = pointclasses() - done
    if missing:
        print('point classes without an accepted root:', ' '.join(sorted(missing)))
    capacities, claim = 5, 6  # five colours with capacity 1; star types only: T <= (2 * capacities) / 2
    if errors or missing or done != set(order) or len(pointclasses()) != 12 or capacities > claim:
        print('NOT PROVED')
        return 1
    print(f'{len(done)} roots, {total:,} nodes')
    print('PROVED')
    return 0


sys.exit(main())
