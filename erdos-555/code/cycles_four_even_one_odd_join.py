#!/usr/bin/env python3
"""Puts the pieces of one root together, for proof-cycles-four-even-one-odd.md (Section 8).

Usage:  python3 cycles_four_even_one_odd_join.py FOLDER ROOT > FILE

FOLDER is the folder of "search pieces": it holds ROOT.top and the pieces ROOT.K.gz and ROOT.K.J.gz. A line
"I NAME CLAUSES" stands for the lines of the piece NAME. The search numbers the clauses in every piece as if the
pieces beside it had none (CLAUSES is the number at the start of the piece), so the lines N get the final numbers here.

The checking programs only see the file that results. A mistake here cannot make a false proof.
Exit code: 0 if the file is complete, 1 if not.
"""
import gzip
import sys

count = 0  # clauses written so far


def copy(folder, lines, number, out):
    """number[i] is the final number of the clause that the search called i"""
    global count
    for line in lines:
        kind = line[0]
        if kind == 'I':
            _, name, before = line.split()
            if int(before) != len(number):
                sys.exit(f'{name}: {before} clauses expected before it, {len(number)} found')
            with gzip.open(f'{folder}/{name}.gz', 'rt') as piece:
                copy(folder, piece, list(number), out)
        elif kind == 'N':
            out.write('N ' + ' '.join(str(number[int(x)]) for x in line.split()[1:]) + '\n')
        else:
            if kind in 'Cc':
                number.append(count)
                count += 1
            out.write(line)


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: join.py FOLDER ROOT > FILE')
    folder, root = sys.argv[1:]
    try:
        with open(f'{folder}/{root}.top') as top:
            copy(folder, top, [], sys.stdout)
        sys.stdout.flush()
    except (OSError, EOFError, IndexError, ValueError) as error:
        sys.exit(f'{root}: {error!r}')


main()
