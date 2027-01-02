#!/usr/bin/env python3
"""Second check of Theorem 2 (the list of the optimal decks for four colours).

Usage:  python3 check2.py FOLDER     with the unpacked files hhhh, hhh0, 1000, 1h00 and 1hh0

The rules are in Section 3 of the page proof-cycles-four-colours-exact-2.md. This program shares
no code with check.cpp and uses other data structures. It needs only the standard library and
works with integers only. The files tell it which pattern is branched on and the multipliers;
everything else is rebuilt here. The exit code is 0 if everything is proved, otherwise 1.

An entry (label, value) is stored as the number 3 * label + 2 * value. The label STAR stands for
"some label without a name". A pattern is a tuple of four entries and a mask of its positive
entries. Coefficients are doubled; weights and right sides are not.
"""
import itertools
import sys
from fractions import Fraction

COLOURS = range(4)
STAR = 30
SIZE = 3 * STAR + 3
WEIGHT = 6
VALUES = "0h1"
M_BOUND = {1: 2, 2: 3, 3: 4}  # quoted: M(1) = 2, M(2) <= 3, M(3) <= 4
ROOTS = ("hhhh", "hhh0", "1000", "1h00", "1hh0")


class Rejected(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def pattern(entries):
    mask = sum(1 << c for c in COLOURS if entries[c] % 3)
    return tuple(entries) + (mask,)


def meets(x, y, c):
    """Do two cards surely meet in colour c: same named label, values with a sum >= 1?"""
    return x[c] // 3 == y[c] // 3 != STAR and x[c] % 3 + y[c] % 3 >= 2


# ---- one node of the tree -------------------------------------------------------------------------

class Node:
    def __init__(self, cards, names, patterns):
        self.cards = cards        # the list F, the root first
        self.names = names        # number of named labels of every colour
        self.patterns = patterns  # the list A
        self.pruned = False
        self.symmetries = None

    def has_partners(self, x):
        """Lemma 5 for one pattern: does every entry that needs a partner have a possible one?"""
        for c in COLOURS:
            value = x[c] % 3
            if value == 0 or (value == 1 and x[4] == 1 << c):
                continue
            wanted = x[c] - value + 2 - value
            if not any(y[c] == wanted and not any(meets(x, y, d) for d in COLOURS if d != c)
                       for y in self.patterns):
                return False
        return True

    def prune(self):
        """Lemma 5 as long as possible. Returns False if a card of F is deleted."""
        while not self.pruned:
            a = self.patterns
            at = [[0] * SIZE for _ in COLOURS]  # bit sets of the patterns with a given entry
            at0, at1, at2, at3 = at
            bit = 1
            for e0, e1, e2, e3, _ in a:
                at0[e0] |= bit
                at1[e1] |= bit
                at2[e2] |= bit
                at3[e3] |= bit
                bit <<= 1
            # meeting[c][e]: the patterns that surely meet an entry e in colour c
            meeting = [[0] * SIZE for _ in COLOURS]
            for c in COLOURS:
                row = at[c]
                for e in range(0, 3 * self.names[c], 3):
                    meeting[c][e] = row[e + 2]
                    meeting[c][e + 1] = row[e + 2] | row[e + 1]
                    meeting[c][e + 2] = row[e + 2] | row[e + 1] | row[e]
            m0, m1, m2, m3 = meeting
            # partner[c][e]: the patterns with the same label as e and the complementary value
            p0, p1, p2, p3 = [[row[e - e % 3 + 2 - e % 3] for e in range(SIZE)] for row in at]
            rest = []
            for x in a:
                e0, e1, e2, e3, mask = x
                n0, n1, n2, n3 = m0[e0], m1[e1], m2[e2], m3[e3]
                if mask & 1 and not p0[e0] & ~(n1 | n2 | n3) and (mask != 1 or e0 % 3 == 2):
                    continue
                if mask & 2 and not p1[e1] & ~(n0 | n2 | n3) and (mask != 2 or e1 % 3 == 2):
                    continue
                if mask & 4 and not p2[e2] & ~(n0 | n1 | n3) and (mask != 4 or e2 % 3 == 2):
                    continue
                if mask & 8 and not p3[e3] & ~(n0 | n1 | n2) and (mask != 8 or e3 % 3 == 2):
                    continue
                rest.append(x)
            if len(rest) == len(a):
                self.pruned = True
                break
            self.patterns = rest
            present = set(rest)
            if any(f not in present for f in self.cards):
                return False
        return True

    def child(self, y):
        """The branch in which the deck has a card of the pattern y."""
        names = list(self.names)
        card = list(y[:4])
        fresh = []
        for c in COLOURS:
            if y[c] // 3 == STAR:
                card[c] = 3 * names[c] + y[c] % 3
                names[c] += 1
                require(names[c] <= 26, "too many names")
                fresh.append(c)
        # the entries of colour c that surely meet the new card
        good = [[False] * SIZE for _ in COLOURS]
        for c in COLOURS:
            base = card[c] - card[c] % 3
            for v in range(2 - card[c] % 3, 3):
                good[c][base + v] = True
        g0, g1, g2, g3 = good
        a = self.patterns
        result = [x for x in a if g0[x[0]] or g1[x[1]] or g2[x[2]] or g3[x[3]]]
        new = a
        for c in fresh:
            # patterns without a name in colour c may also have the new name
            shift = 3 * (names[c] - 1) - 3 * STAR
            renamed = [x[:c] + (x[c] + shift,) + x[c + 1:] for x in new if x[c] >= 3 * STAR]
            result += [x for x in renamed if g0[x[0]] or g1[x[1]] or g2[x[2]] or g3[x[3]]]
            new = new + renamed
        return Node(self.cards + [pattern(card)], names, result)

    def images(self, y):
        """The images of y under the symmetries (colours and names) that fix every card of F."""
        if self.symmetries is None:
            self.symmetries = []
            for p in itertools.permutations(COLOURS):
                maps = []
                for c in COLOURS:
                    pairs = {(f[c], f[p[c]]) for f in self.cards}
                    names = {(a // 3, b // 3) for a, b in pairs}
                    if (any(a % 3 != b % 3 for a, b in pairs) or self.names[c] != self.names[p[c]]
                            or len({a for a, _ in names}) != len(names)
                            or len({b for _, b in names}) != len(names)):
                        break
                    maps.append(dict(names))
                else:
                    self.symmetries.append((p, maps))
        result = set()
        for p, maps in self.symmetries:
            z = [0] * 4
            for c in COLOURS:
                label = y[c] // 3
                z[p[c]] = 3 * (STAR if label == STAR else maps[c][label]) + y[c] % 3
            result.add(pattern(z))
        return result

    def remove(self, y):
        images = self.images(y)
        require(not any(f in images for f in self.cards), "a card of F would be deleted")
        size = len(self.patterns)
        self.patterns = [x for x in self.patterns if x not in images]
        if len(self.patterns) != size:
            self.pruned = False


# ---- inequalities ---------------------------------------------------------------------------------

class Combination:
    """A sum of the inequalities of Section 3 with positive integer multipliers."""

    def __init__(self, words, node, root):
        self.entry = [[0] * SIZE for _ in COLOURS]  # coefficient of an entry, for every colour
        self.by_mask = [0] * 16                     # coefficient that depends on the mask only
        self.right = 0
        self.strict = False
        require(words, "no inequality")
        for word in words:
            name, _, multiplier = word.partition(":")
            require(multiplier.isdigit() and int(multiplier) > 0, "bad multiplier " + word)
            self.add(name[0], name[1:], int(multiplier), node, root)

    def add(self, kind, rest, times, node, root):
        numbers = [int(t) for t in rest.split(",")] if rest else []
        require(len(numbers) == {"L": 2, "T": 2, "Q": 2, "U": 1, "R": 3, "M": 1, "O": 0}.get(kind),
                "unknown inequality " + kind + rest)
        if kind == "M":
            zero = numbers[0]
            require(0 < zero < 15, "wrong set of colours")
            for mask in range(16):
                if not mask & zero:
                    self.by_mask[mask] += 2 * times
            self.right += times * M_BOUND[4 - bin(zero).count("1")]
            return
        if kind == "O":
            require(root.count("1") == 1, "O is not allowed for this root")
            for c in COLOURS:
                r = VALUES.index(root[c])
                for v in range(3):
                    met = 1 if r + v >= 2 else 0
                    if r == 1:
                        met -= 1 if v else 0
                    if r == 2:
                        met -= (0, 1, 3)[v]
                    self.entry[c][v] += 2 * times * met  # the root has the label 0
            self.right += times * (4 - 2 * root.count("h"))
            return
        c, labels = numbers[0], numbers[1:]
        require(c in COLOURS and all(0 <= l < node.names[c] for l in labels), "no such label")
        row = self.entry[c]
        has_hub = bool(labels) and any(f[c] == 3 * labels[0] + 2 for f in node.cards)
        if kind == "L":    # the load is at most 1
            row[3 * labels[0] + 1] += times
            row[3 * labels[0] + 2] += 2 * times
            self.right += times
        elif kind == "T":  # the total weight at a label with a hub is above 2
            require(has_hub, "T for a label without a hub in F")
            for v in range(3):
                row[3 * labels[0] + v] -= 2 * times
            self.right -= 2 * times
            self.strict = True
        elif kind in "QU":  # hubs weigh at most as much as zeros, less if there is a hub
            e = 3 * (labels[0] if kind == "Q" else STAR)
            row[e] -= 2 * times
            row[e + 2] += 2 * times
            self.strict |= has_hub
        else:              # two loads add up to more than 1
            require(labels[0] != labels[1], "R needs two labels")
            for l in labels:
                row[3 * l + 1] -= times
                row[3 * l + 2] -= 2 * times
            self.right -= times
            self.strict = True

    def coefficients(self, patterns):
        w0, w1, w2, w3 = self.entry
        m = self.by_mask
        return [w0[a] + w1[b] + w2[c] + w3[d] + m[z] for a, b, c, d, z in patterns]

    def closes(self, node):
        """Is there no deck of weight 6 with F and with cards of the patterns of the node only?

        If all coefficients are at least m, then m/2 * 6 <= right side, and < if a strict
        inequality is used. Patterns with a smaller coefficient are first tested for partners.
        """
        if self.right < 0 or (self.right == 0 and self.strict):
            needed = 0
        elif self.strict:
            needed = max(1, -(-2 * self.right // WEIGHT))
        else:
            needed = 2 * self.right // WEIGHT + 1
        while True:
            weak = [x for x, v in zip(node.patterns, self.coefficients(node.patterns)) if v < needed]
            if not weak:
                return True
            if len(weak) <= 20 and not node.pruned:
                gone = {x for x in weak if not node.has_partners(x)}
                if gone:
                    node.patterns = [x for x in node.patterns if x not in gone]
                    if any(f in gone for f in node.cards):
                        return True
                    continue
            if node.pruned:
                return False
            if not node.prune():
                return True

# ---- the list of decks ----------------------------------------------------------------------------

def plane():
    points = list(itertools.product(range(3), repeat=2))
    return [(x * 3 + 1, y * 3 + 1, (x + y) % 3 * 3 + 1, (x + 2 * y) % 3 * 3 + 1) for x, y in points]


def stars(signs, hub_pairs):
    """Cards (i, e), i < 3, e < 2. K(i, e) is the label e of colour i; the pairs are in colour 3."""
    deck = []
    for i, e in itertools.product(range(3), range(2)):
        card = [0] * 4
        card[i] = 3 * e + 2
        for j in range(3):
            if j > i:    # the edge from (i, e) to (j, g) has colour i if g = e + sign, else j
                card[j] = 3 * ((1 + e + signs[i, j]) % 2)
            if j < i:
                card[j] = 3 * ((e + signs[j, i]) % 2)
        card[3] = 3 * i + ((2, 0)[e] if hub_pairs[i] else 1)
        deck.append(tuple(card))
    return deck


def isomorphic(deck, other):
    """Is there a permutation of colours, names and cards that takes one deck to the other?"""
    if len(deck) != len(other):
        return False

    def extend(p, k, maps, used):
        if k == len(deck):
            return True
        for j, y in enumerate(other):
            if j in used or any(deck[k][c] % 3 != y[p[c]] % 3 for c in COLOURS):
                continue
            new = [dict(m) for m in maps]
            if all(new[c].setdefault(deck[k][c] // 3, y[p[c]] // 3) == y[p[c]] // 3
                   and len(set(new[c].values())) == len(new[c]) for c in COLOURS):
                if extend(p, k + 1, new, used | {j}):
                    return True
        return False

    return any(extend(p, 0, [{}] * 4, frozenset()) for p in itertools.permutations(COLOURS))


def the_list():
    """The seven kinds of decks, with names."""
    kinds = [("plane", plane())]
    for hub_pairs in itertools.product((0, 1), repeat=3):
        for s in itertools.product((0, 1), repeat=3):
            deck = stars(dict(zip(((0, 1), (0, 2), (1, 2)), s)), hub_pairs)
            if not any(isomorphic(deck, d) for _, d in kinds):
                kinds.append(("paired stars with %d hub+zero pairs" % sum(hub_pairs), deck))
    return kinds


def check_prices(name, deck):
    """Lemma 1 of the page for one deck, by going through all cards that meet it."""
    for x, y in itertools.combinations(deck, 2):
        require(sum(meets(x, y, c) for c in COLOURS) == 1, "two cards do not meet exactly once")
    w = Fraction(WEIGHT, len(deck))
    labels = [sorted({x[c] // 3 for x in deck}) for c in COLOURS]
    price = {}
    for c in COLOURS:
        for l in labels[c]:
            here = [x[c] % 3 for x in deck if x[c] // 3 == l]
            require(w * sum(here) == 2, "a label is not full")
            if name == "plane":
                price[c, l] = Fraction(1, 2)
            elif c == 3:
                price[c, l] = Fraction(1, 2) if 2 in here else Fraction(1)
            else:  # the price 1 if the hub at this label is the zero of its pair
                hub = next(x for x in deck if x[c] == 3 * l + 2)
                price[c, l] = Fraction(1) if hub[3] % 3 == 0 else Fraction(1, 2)
    require(sum(price.values()) == WEIGHT, "wrong sum of prices")
    tried = 0
    other = 3 * 25  # a label that the deck does not have; its price is 0
    for z in itertools.product(*[[3 * l + v for l in labels[c] for v in range(3)] + [other]
                                 for c in COLOURS]):
        if all(any(meets(z, x, c) for c in COLOURS) for x in deck):
            tried += 1
            cost = sum(price.get((c, z[c] // 3), 0) * Fraction(z[c] % 3, 2) for c in COLOURS)
            require(cost > 1 or (cost == 1 and z in deck), "a cheap card")
    return tried


# ---- the tree -------------------------------------------------------------------------------------

class Tree:
    def __init__(self, lines, root, kinds):
        self.lines = iter(lines)
        self.root = root
        self.kinds = kinds
        self.nodes = self.ends = self.position = 0
        self.decks = []
        require(self.next() == ["H", root], "the first line does not name this root")
        card = pattern([VALUES.index(v) for v in root])
        patterns = []
        for entries in itertools.product([0, 1, 2, 3 * STAR, 3 * STAR + 1, 3 * STAR + 2], repeat=4):
            x = pattern(entries)
            values = [e % 3 for e in entries]
            zeros = values.count(0)
            if zeros == 4:
                continue                       # a card needs a positive value
            if 2 not in values and zeros > (1 if root == "hhh0" else 0):
                continue                       # Lemma 6 and the order of the roots
            if root == "hhhh" and 2 in values:
                continue
            if any(meets(x, card, c) for c in COLOURS):
                patterns.append(x)
        self.check(Node([card], [1] * 4, patterns))
        require(next(self.lines, None) is None, "text after the end")

    def next(self):
        line = next(self.lines, None)
        self.position += 1
        require(line is not None, "the file ends early")
        words = line.split()
        require(words, "empty line")
        return words

    def read_pattern(self, text, node):
        require(len(text) == 8, "a pattern of the wrong length")
        entries = []
        for c in COLOURS:
            name, value = text[2 * c], text[2 * c + 1]
            label = STAR if name == "*" else ord(name) - 97
            require(label == STAR or 0 <= label < node.names[c], "a label without a name")
            require(value in VALUES, "an unknown value")
            entries.append(3 * label + VALUES.index(value))
        return pattern(entries)

    def check(self, node):
        self.nodes += 1
        closed = False  # True if a card of F was deleted
        while True:
            words = self.next()
            kind = words[0]
            if kind == "P":
                rows = Combination(words[1:], node, self.root)
                require(closed or rows.closes(node), "a bound fails")
                break
            if kind == "E":
                rows = Combination(words[1:], node, self.root)
                closed = closed or not node.prune()
                if closed:
                    continue
                values = rows.coefficients(node.patterns)
                least = min(values)
                require(least > 0 and 2 * rows.right <= WEIGHT * least, "an equality fails")
                node.patterns = [x for x, v in zip(node.patterns, values) if v == least]
                node.pruned = False
                closed = any(f not in node.patterns for f in node.cards)
                continue
            if kind == "B":
                require(len(words) == 2, "unknown line")
                y = self.read_pattern(words[1], node)
                closed = closed or not node.prune()
                require(closed or y in node.patterns, "a branch that is not in the list")
                self.check(node.child(y))
                node.remove(y)
                continue
            require(len(words) == 1 and kind in "XK", "unknown line")
            if kind == "X":
                require(closed or not node.prune(), "X, but all cards of F have possible partners")
            else:
                f = [x[:4] for x in node.cards]
                names = [name for name, deck in self.kinds if isomorphic(f, deck)]
                require(len(names) == 1, "K, but F is not on the list")
                self.decks += names
            break
        self.ends += 1


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check2.py FOLDER")
    try:
        kinds = the_list()
        require(len(kinds) == 7, "the list does not have seven kinds")
        for name, deck in kinds:
            print("%-35s prices checked for %d cards" % (name, check_prices(name, deck)))
        nodes = 0
        for root in ROOTS:
            try:
                with open(sys.argv[1] + "/" + root, encoding="ascii") as f:
                    lines = f.read().splitlines()
                tree = None
                tree = Tree(lines, root, kinds)
            except Rejected as problem:
                raise Rejected("root %s: %s" % (root, problem))
            nodes += tree.nodes
            print("root %s: closed, %d nodes, decks: %s" % (root, tree.nodes, ", ".join(tree.decks) or "none"),
                  flush=True)
    except (Rejected, OSError, ValueError, IndexError) as problem:
        print("check2.py: NOT PROVED,", problem)
        sys.exit(1)
    print("check2.py: all 5 roots closed, %d nodes. Every deck found is on the list." % nodes)


if __name__ == "__main__":
    main()
