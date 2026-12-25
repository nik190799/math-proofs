#!/usr/bin/env python3
"""Check the certificates for M(3) <= 4 and M(4) <= 6 (Theorem 3 of proof-cycles-four-colours.md).

Usage:  python3 cycles_four_colours_check.py [--jobs N] FILE [FILE ...]

Every FILE (plain text or .gz) is one piece of the search tree below one root type.
The file format is described in Section 5 of the page and the rules in Section 4.
From the files the program reads only which pattern is branched on and the multipliers.
Lists of patterns, refinements, symmetries, inequalities and witnesses are rebuilt here.
All arithmetic is done with integers.

The exit code is 0 if all seven roots are closed with every branch covered, otherwise 1.

Conventions.
  * Values are doubled: 0, 1, 2 stand for 0, 1/2, 1.  Coefficients are doubled too.
  * Bounds and right sides are given in units of 1/10000.
  * A pattern is a pair (label, value) for every colour.  Named labels are 0, 1, 2, ...
    and STAR means "some label without a name".
"""
import argparse
import gzip
import itertools
import multiprocessing
import os
import sys
import zlib

import numpy as np

STAR = 99
MAX_NAMES = 26
KEY_BASE = 300
UNIT = 10000
MAX_MULTIPLIER = 2**40
MAX_ENTRIES = 1000
FEW = 60  # up to this number of weak patterns are looked at one by one
VALUE_OF = {"0": 0, "h": 1, "1": 2}

# M(1) = 2 and M(2) <= 3 are proved by hand.  M(3) <= 4 is used only for s = 4;
# it is what the three files with s = 3 prove, and these files are always required.
M_BOUND = {1: 2 * UNIT, 2: 3 * UNIT, 3: 4 * UNIT}

# The first lines of the seven cases:  H  s  10000t  root  row  [excluded profile].
# The roots with a hub come after the root hh0 or hhh0, so that type is excluded there.
CASES = (
    "H 3 40000 hh0 0",
    "H 3 40000 100 2 hh0",
    "H 3 40000 1h0 2 hh0",
    "H 4 60000 hhh0 0",
    "H 4 60000 1000 2 hhh0",
    "H 4 60000 1h00 2 hhh0",
    "H 4 60000 1hh0 2 hhh0",
)


class Rejected(Exception):
    """A file breaks one of the rules."""


def require(condition, message):
    """Reject the file unless the condition holds."""
    if not condition:
        raise Rejected(message)


class Node:
    """A node of the tree: the types F, the possible patterns A, the numbers of names."""

    def __init__(self, labels, values, chosen, names):
        self.labels = labels    # array (patterns of A) x (colours)
        self.values = values    # the same shape, doubled values
        self.chosen = chosen    # the list F, the root first
        self.names = names      # number of named labels for every colour

    def keep(self, mask):
        """Delete from A all patterns outside the mask."""
        self.labels = self.labels[mask]
        self.values = self.values[mask]


def pattern_keys(labels, values):
    """One integer for every pattern; different patterns get different integers."""
    keys = np.zeros(len(labels), np.int64)
    for c in range(labels.shape[1]):
        keys = keys * KEY_BASE + (labels[:, c] * 3 + values[:, c])
    return keys


def needs_witness(pattern, c):
    """Lemma 4: a positive entry needs a witness, except a half without another positive value."""
    value = pattern[c][1]
    if value == 2:
        return True
    others = [pattern[d][1] for d in range(len(pattern)) if d != c]
    return value == 1 and any(others)


class PieceChecker:
    """Checks one file."""

    def __init__(self, lines):
        self.lines = lines
        self.position = 0
        header = " ".join(self.next_line())
        require(header in CASES, "the first line '%s' is not one of the seven cases" % header)
        self.case = header
        fields = header.split()
        self.s = int(fields[1])
        self.threshold = int(fields[2])
        self.root = tuple((0, VALUE_OF[x]) for x in fields[3])
        self.has_root_row = fields[4] == "2"
        self.excludes_one_zero = len(fields) == 6
        self.nodes = 0
        self.branches = []      # patterns branched on at the root, in the order of the file
        self.branch_nodes = []  # nodes in this branch, or None if it is left to another piece
        self.complete = False   # True if the piece contains the closing line of the root

    def next_line(self):
        """The next line, split into words."""
        require(self.position < len(self.lines), "the file ends early")
        words = self.lines[self.position].split()
        self.position += 1
        require(words, "empty line")
        return words

    def run(self):
        """Check the whole piece."""
        self.complete = self.check_node(self.root_node(), 1)
        require(self.position == len(self.lines), "text after the end")

    # ---- lists of patterns ------------------------------------------------------------

    def root_node(self):
        """All patterns allowed by Lemma 5 and by the case, compatible with the root."""
        s = self.s
        labels = []
        values = []
        for v in itertools.product((0, 1, 2), repeat=s):
            zeros = v.count(0)
            has_hub = 2 in v
            if zeros == s:
                continue
            if not has_hub and zeros >= 2:
                continue
            if not has_hub and zeros == 1 and self.excludes_one_zero:
                continue
            for x in itertools.product((0, STAR), repeat=s):
                if any(x[c] == 0 and v[c] + self.root[c][1] >= 2 for c in range(s)):
                    labels.append(x)
                    values.append(v)
        labels = np.array(labels, np.int64)
        values = np.array(values, np.int64)
        return Node(labels, values, [self.root], [1] * s)

    def parse_pattern(self, text, node):
        """Read a pattern such as a0*1bh."""
        require(len(text) == 2 * self.s, "pattern of the wrong length")
        pattern = []
        for c in range(self.s):
            letter = text[2 * c]
            digit = text[2 * c + 1]
            require(digit in VALUE_OF, "unknown value in a pattern")
            if letter == "*":
                label = STAR
            else:
                label = ord(letter) - ord("a")
                require(0 <= label < node.names[c], "a pattern uses a label without a name")
            pattern.append((label, VALUE_OF[digit]))
        return tuple(pattern)

    def child(self, node, pattern):
        """The first branch: a type of this pattern joins F and its labels get names."""
        s = self.s
        new_type = []
        names = list(node.names)
        labels = node.labels
        values = node.values
        for c in range(s):
            label, value = pattern[c]
            if label == STAR:
                # A pattern with STAR in colour c may have the new label or still another one.
                label = names[c]
                names[c] += 1
                require(names[c] <= MAX_NAMES, "too many names")
                unnamed = labels[:, c] == STAR
                renamed = labels[unnamed].copy()
                renamed[:, c] = label
                labels = np.vstack([labels, renamed])
                values = np.vstack([values, values[unnamed]])
            new_type.append((label, value))
        compatible = np.zeros(len(labels), bool)
        for c in range(s):
            label, value = new_type[c]
            compatible |= (labels[:, c] == label) & (values[:, c] + value >= 2)
        chosen = node.chosen + [tuple(new_type)]
        return Node(labels[compatible], values[compatible], chosen, names)

    def orbit(self, node, pattern):
        """Images of the pattern under the symmetries that fix every type of F.

        A symmetry sends colour c to colour p[c] and renames the labels of every colour.
        """
        s = self.s
        images = {pattern}
        for p in itertools.permutations(range(s)):
            renaming = [self.label_map(node, c, p[c]) for c in range(s)]
            if None in renaming:
                continue
            image = [None] * s
            for c in range(s):
                label, value = pattern[c]
                image[p[c]] = (renaming[c][label], value)
            images.add(tuple(image))
        return images

    @staticmethod
    def label_map(node, c, target):
        """The renaming from colour c to colour target forced by F, or None if there is none."""
        if node.names[c] != node.names[target]:
            return None
        mapping = {}
        for x in node.chosen:
            if x[c][1] != x[target][1]:
                return None
            if mapping.setdefault(x[c][0], x[target][0]) != x[target][0]:
                return None
        if len(set(mapping.values())) != len(mapping):
            return None
        if len(mapping) != node.names[c]:
            return None
        mapping[STAR] = STAR
        return mapping

    def delete_orbit(self, node, pattern):
        """After the first branch is closed: delete the pattern and its images from A."""
        images = self.orbit(node, pattern)
        require(not any(x in images for x in node.chosen), "a type of F would be deleted")
        images = np.array(sorted(images), np.int64)
        image_keys = pattern_keys(images[:, :, 0], images[:, :, 1])
        node_keys = pattern_keys(node.labels, node.values)
        node.keep(~np.isin(node_keys, image_keys))

    # ---- Lemma 4 ----------------------------------------------------------------------

    def may_occur(self, node, pattern):
        """Does every entry of the pattern that needs a witness have a possible one in A?"""
        s = self.s
        for c in range(s):
            if not needs_witness(pattern, c):
                continue
            label, value = pattern[c]
            possible = (node.labels[:, c] == label) & (node.values[:, c] == 2 - value)
            for d in range(s):
                if d != c and pattern[d][0] != STAR:
                    same = node.labels[:, d] == pattern[d][0]
                    possible &= ~(same & (node.values[:, d] + pattern[d][1] >= 2))
            if not possible.any():
                return False
        return True

    def delete_some(self, node, candidates):
        """Lemma 4 for a few patterns only (a shortcut).  Returns True if one was deleted."""
        alive = np.ones(len(node.labels), bool)
        for j in candidates:
            pattern = tuple(zip(node.labels[j].tolist(), node.values[j].tolist()))
            alive[j] = self.may_occur(node, pattern)
        node.keep(alive)
        return not alive.all()

    def without_witness(self, node, c, label, value):
        """Indices of the patterns whose entry (label, value) in colour c has no possible witness."""
        labels = node.labels
        values = node.values
        here = labels[:, c] == label
        asking = here & (values[:, c] == value)
        if value == 1:
            asking &= np.delete(values, c, axis=1).any(axis=1)
        asking = np.flatnonzero(asking)
        partners = np.flatnonzero(here & (values[:, c] == 2 - value))
        if len(asking) == 0 or len(partners) == 0:
            return asking
        blocked = np.zeros((len(asking), len(partners)), bool)
        for d in range(self.s):
            if d != c:
                # Surely compatible through colour d: the same named label, values adding up to 1.
                label_x = labels[asking, d][:, None]
                label_y = labels[partners, d][None, :]
                total = values[asking, d][:, None] + values[partners, d][None, :]
                blocked |= (label_x == label_y) & (label_x != STAR) & (total >= 2)
        return asking[blocked.all(axis=1)]

    def witness_rule(self, node):
        """Delete patterns without a possible witness (Lemma 4) as long as possible.

        Returns False if a type of F has an entry without a possible witness: the node is closed.
        """
        while all(self.may_occur(node, x) for x in node.chosen):
            alive = np.ones(len(node.labels), bool)
            for c in range(self.s):
                for label in list(range(node.names[c])) + [STAR]:
                    for value in (1, 2):
                        alive[self.without_witness(node, c, label, value)] = False
            if alive.all():
                return True
            node.keep(alive)
        return False

    # ---- inequalities -----------------------------------------------------------------

    def inequality(self, node, name):
        """Doubled coefficients and right side (times 10000) of an inequality 'sum <= right side'."""
        s = self.s
        labels = node.labels
        values = node.values
        kind = name[0]
        numbers = [int(x) for x in name[1:].split(",")] if len(name) > 1 else []
        require(kind in "LTQURMO", "unknown inequality " + kind)
        expected = {"L": 2, "T": 2, "Q": 2, "U": 1, "R": 3, "M": 1, "O": 0}[kind]
        require(len(numbers) == expected, "wrong number of indices")
        if kind == "O":
            return self.root_inequality(node)
        if kind == "M":
            # (1): types that are 0 in all colours of the set C have weight at most M(s - |C|).
            subset = numbers[0]
            require(0 < subset < 2**s - 1, "wrong set of colours")
            colours = [c for c in range(s) if subset >> c & 1]
            zero = (values[:, colours] == 0).all(axis=1)
            return 2 * zero.astype(np.int64), M_BOUND[s - len(colours)]
        c = numbers[0]
        require(0 <= c < s, "wrong colour")
        value = values[:, c]
        if kind == "U":
            # Lemma 2, summed over all labels without a name: H - I <= 0.
            return (labels[:, c] == STAR) * (2 * (value == 2) - 2 * (value == 0)), 0
        for label in numbers[1:]:
            require(0 <= label < node.names[c], "an inequality uses a label without a name")
        here = labels[:, c] == numbers[1]
        if kind == "L":
            # The load of a label is at most 1.
            return here * value, UNIT
        if kind == "Q":
            # Lemma 2: H - I <= 0.
            return here * (2 * (value == 2) - 2 * (value == 0)), 0
        if kind == "T":
            # Lemma 2: H + Q + I >= 2 at a label with a hub.
            hub = (numbers[1], 2)
            require(any(x[c] == hub for x in node.chosen), "T for a label without a hub in F")
            return here * -2, -2 * UNIT
        # Lemma 3: the loads of two labels add up to at least 1.
        require(numbers[1] != numbers[2], "R needs two labels")
        either = here | (labels[:, c] == numbers[2])
        return either * -value, -UNIT

    def root_inequality(self, node):
        """Lemma 8 for the root x: sum w_y t(x,y) - sum (H_L + Q_L) - 3 H_K - Q_K <= 2s - 4 - 2a."""
        require(self.has_root_row, "O is not allowed for this root")
        total = np.zeros(len(node.labels), np.int64)
        halves = 0
        for c in range(self.s):
            root_value = self.root[c][1]
            here = node.labels[:, c] == 0
            value = node.values[:, c]
            total += 2 * (here & (value + root_value >= 2))
            if root_value == 1:
                halves += 1
                total -= 2 * (here & (value >= 1))
            if root_value == 2:
                total -= 6 * (here & (value == 2))
                total -= 2 * (here & (value == 1))
        return total, UNIT * (2 * self.s - 4 - 2 * halves)

    def weak_patterns(self, node, entries):
        """Linear programming duality: the patterns with a coefficient too small for the certificate.

        If there are none, then the multipliers give T <= t or a contradiction.
        """
        coverage = np.zeros(len(node.labels), np.int64)
        right_side = 0
        for name, multiplier in entries:
            coefficients, bound = self.inequality(node, name)
            coverage += multiplier * coefficients
            right_side += multiplier * bound
        if right_side < 0:
            # All coefficients >= 0 and a negative right side: a contradiction.
            enough = 0
        else:
            # The coefficients are doubled: all of them >= m > 0 gives m * T <= 2 * right_side.
            # So m must be positive with 2 * right_side <= threshold * m.
            enough = max(1, -(-2 * right_side // self.threshold))
        return np.flatnonzero(coverage < enough)

    def check_certificate(self, node, words):
        """A line P: the certificate must hold, if necessary after the witness rule."""
        require(0 < len(words) <= MAX_ENTRIES, "wrong number of multipliers")
        entries = []
        for word in words:
            name, _, multiplier = word.partition(":")
            multiplier = int(multiplier)
            require(0 < multiplier < MAX_MULTIPLIER, "multiplier out of range")
            entries.append((name, multiplier))
        weak = self.weak_patterns(node, entries)
        # Often it is enough to apply the witness rule to the few weak patterns.
        while 0 < len(weak) <= FEW and self.delete_some(node, weak):
            weak = self.weak_patterns(node, entries)
        if len(weak) == 0:
            return
        if not self.witness_rule(node):
            return
        require(len(self.weak_patterns(node, entries)) == 0, "a certificate fails")

    # ---- the tree ---------------------------------------------------------------------

    def check_node(self, node, depth):
        """Check a node and everything below it.  Returns False if the piece stops with END."""
        self.nodes += 1
        while True:
            words = self.next_line()
            kind = words[0]
            if kind == "P":
                self.check_certificate(node, words[1:])
                return True
            if kind == "X":
                require(len(words) == 1, "unknown line")
                require(not self.witness_rule(node), "X, but every type of F has possible witnesses")
                return True
            if kind == "END":
                require(depth == 1, "END below the root")
                return False
            if kind == "W":
                # Only a hint for the reader.  Nothing is concluded from it.
                require(len(words) == 3, "unknown line")
                continue
            require(kind in ("B", "S") and len(words) == 2, "unknown line")
            require(kind == "B" or depth == 1, "a branch below the root is left out")
            pattern = self.parse_pattern(words[1], node)
            before = self.nodes
            if kind == "B":
                self.check_node(self.child(node, pattern), depth + 1)
            if depth == 1:
                self.branches.append(words[1])
                self.branch_nodes.append(self.nodes - before if kind == "B" else None)
            self.delete_orbit(node, pattern)


def check_file(path):
    """Check one file.  Returns a dictionary that can be sent between processes."""
    result = {"path": path, "error": None}
    checker = None
    try:
        opener = gzip.open if path.endswith(".gz") else open
        with opener(path, "rt", encoding="ascii") as stream:
            lines = stream.read().splitlines()
        checker = PieceChecker(lines)
        checker.run()
    except Rejected as problem:
        where = "line %d: " % checker.position if checker else ""
        result["error"] = where + str(problem)
        return result
    except (OSError, EOFError, ValueError, IndexError, zlib.error) as problem:
        where = "line %d: " % checker.position if checker else ""
        result["error"] = where + "cannot be read (%s)" % problem
        return result
    result["case"] = checker.case
    result["nodes"] = checker.nodes
    result["branches"] = checker.branches
    result["branch_nodes"] = checker.branch_nodes
    result["complete"] = checker.complete
    return result


def combine(pieces):
    """Put the accepted pieces of one root together: (branches, nodes, list of problems)."""
    if not pieces:
        return 0, 0, ["no accepted file for this root"]
    longest = max((p["branches"] for p in pieces), key=len)
    problems = []
    if any(p["branches"] != longest[: len(p["branches"])] for p in pieces):
        problems.append("the pieces list different branches")
    complete = [p for p in pieces if p["complete"]]
    if not complete:
        problems.append("no piece closes the root after its branches")
    if any(p["branches"] != longest for p in complete):
        problems.append("the root is closed after different lists of branches")
    nodes = 1
    uncovered = []
    for i in range(len(longest)):
        counts = [p["branch_nodes"][i] for p in pieces if i < len(p["branch_nodes"])]
        counts = [x for x in counts if x is not None]
        if counts:
            nodes += counts[0]
        else:
            uncovered.append(str(i))
    if uncovered:
        problems.append("branches without a check (counted from 0): " + " ".join(uncovered))
    return len(longest), nodes, problems


def main():
    parser = argparse.ArgumentParser(description="Check the certificates for four colours.")
    parser.add_argument("files", nargs="*", metavar="FILE", help="pieces of the tree, .gz or text")
    parser.add_argument("--jobs", type=int, default=1, metavar="N", help="number of processes")
    options = parser.parse_args()

    results = {}
    # Large files first, so that several processes finish at about the same time.
    todo = sorted(set(options.files), key=lambda p: -os.path.getsize(p) if os.path.exists(p) else 0)
    with multiprocessing.Pool(max(1, options.jobs)) as pool:
        for result in pool.imap_unordered(check_file, todo):
            results[result["path"]] = result
            if result["error"] is None:
                verdict = "accepted, %d nodes" % result["nodes"]
            else:
                verdict = "REJECTED, " + result["error"]
            print("%s: %s" % (os.path.basename(result["path"]), verdict), flush=True)

    missing = []
    for path in sorted(results):
        if results[path]["error"] is not None:
            missing.append("%s: %s" % (os.path.basename(path), results[path]["error"]))

    print()
    print("%-3s %-3s %-6s %9s %9s  %s" % ("s", "t", "root", "branches", "nodes", "closed"))
    for case in CASES:
        accepted = [results[p] for p in sorted(results) if results[p]["error"] is None]
        pieces = [r for r in accepted if r["case"] == case]
        branches, nodes, problems = combine(pieces)
        fields = case.split()
        closed = "no" if problems else "yes"
        row = (fields[1], int(fields[2]) // UNIT, fields[3], branches, nodes, closed)
        print("%-3s %-3d %-6s %9d %9d  %s" % row)
        for problem in problems:
            missing.append("root %s: %s" % (fields[3], problem))

    if missing:
        print("NOT PROVED")
        for text in missing:
            print("  " + text)
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
