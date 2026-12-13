# Every bipartite graph on at most 31 vertices is 4-choosable: n(4) ≥ 32

## 1. Statement

A graph G is *k-choosable* if for every assignment of a list of k colours to each vertex there is a proper
colouring in which every vertex receives a colour from its list. Let n(k) be the least number of vertices of a
bipartite graph that is not k-choosable (Erdős problem 629). It is known that n(2) = 6, n(3) = 14 and
n(4) ≤ 40 [ERT, HMT].

**Theorem.** n(4) ≥ 32. Equivalently: every bipartite graph with at most 31 vertices is 4-choosable.

The proof is computer-assisted. Sections 2–4 are by hand and reduce the theorem to a finite list of *cells*;
each cell is closed by explicit probability laws on 2-colourings whose defining inequalities are verified in
exact integer arithmetic (Section 12). The files and the verifier are in `certificates/`.

Nothing in the proof depends on any earlier lower bound for n(4). (That n(4) is finite at all, i.e. some bipartite graph is not 4-choosable, is classical: for instance
K_{35,35} with the 35 four-subsets of 7 colours as lists on each side [ERT], or the bound n(4) ≤ 40 [HMT].)

## 2. From graphs to jams

**Definitions.** A *list* is a 4-element set of colours. A *pair of families* (L, R) consists of a finite set L
of lists (the *left* lists) and a finite set R of lists (the *right* lists); the same 4-set may occur in both.
Its *total* is N = |L| + |R| and its *palette* is the union of all its lists. A *painting* is a set T of colours
(the *red* colours; the others are *blue*). Under T a left list *fails* if it is disjoint from T (all blue) and
a right list *fails* if it is contained in T (all red). The pair (L, R) is a *jam* if every painting has at
least one failing list. A painting with no failing list is *good*.

**Lemma 2.1 (reduction; cf. [ERT], [HMT]).** If a bipartite graph with v vertices is not 4-choosable, there is a
jam with total N ≤ v. Conversely a jam (L, R) yields lists for which K_{|L|,|R|} has no proper list colouring.
Hence n(4) is the least total of a jam.

*Proof.* Let G have parts X, Y and lists of size 4 admitting no proper list colouring (lists of size more than
4 may be shrunk). Let L be the set of lists occurring on X and R the set of lists occurring on Y, so
|L| + |R| ≤ v. If some painting T were good, colour each vertex of X with a red colour of its list (its list
meets T) and each vertex of Y with a blue colour of its list (its list is not inside T). Adjacent vertices lie
in different parts and so get different colours: a proper list colouring, a contradiction. So (L, R) is a jam.
Conversely, let (L, R) be a jam and give the vertices of K_{|L|,|R|} the lists of L on one side and of R on the
other. In a proper list colouring let T be the set of colours used on the left side; no right vertex uses a
colour of T. Then every left list meets T and no right list lies inside T: T is good, a contradiction. ∎

Only the first half of the lemma is needed for the Theorem: **it suffices to show that there is no jam with
total N ≤ 31.**

**Lemma 2.2 (side exchange).** If (L, R) is a jam then so is (R, L), with the same total, palette and lists.

*Proof.* A list is disjoint from T iff it is contained in the complement of T. So a list of L fails under T in
(L, R) iff it fails under the complement of T in (R, L), and likewise for R. ∎

**Lemma 2.3 (first moment).** Let (L, R) be a pair of families, H a subset of its lists (counted with sides) and
D a probability distribution on paintings such that (i) no list of H fails under any painting of positive
probability, and (ii) the failure probabilities of the lists not in H sum to less than 1. Then (L, R) is not a jam.

*Proof.* The expected number of failing lists is less than 1, so some painting of positive probability has no
failing list. ∎

## 3. Minimal palette

Suppose, for a contradiction, that a jam with total at most 31 exists. Among all jams with total at most 31
fix one, (L, R), **whose palette is as small as possible**; let n be the size of its palette and N ≤ 31 its
total. Everything below refers to this jam.

**Lemma 3.1 (palette law; cf. [HMT, Lemma 1]).** Every two colours of the palette lie together in some list of
L or of R.

*Proof.* Suppose colours u ≠ v lie together in no list. Replace v by u in every list. No list contains both, so
every list still has 4 colours; let (L′, R′) be the resulting families (lists that become equal are identified,
which can only lower the total). Its palette has n − 1 colours. It is a jam: given a painting T′ of the new
palette, let T be T′, together with v if u ∈ T′. Some list of (L, R) fails under T; since u and v have the same
colour under T, its image is a list on the same side that fails under T′. This contradicts the choice of
(L, R). ∎

**Corollary 3.2.** n ≤ 19.

*Proof.* Each list contains 6 pairs of colours, so 6N ≥ C(n, 2). For n ≥ 20 this gives 6N ≥ 190 > 186 = 6·31. ∎

**Lemma 3.3 (cf. [HMT, Theorem 1]).** A jam whose palette has at most 12 colours has total at least 33.
Hence n ≥ 13.

*Proof.* Let P be a 12-set containing the palette and let T be a uniformly random 6-subset of P. A fixed list is
disjoint from T with probability C(8,6)/C(12,6) = 28/924 = 1/33 and is contained in T with probability
C(8,2)/C(12,6) = 1/33. So the expected number of failing lists is N/33, and it is at least 1 for a jam. ∎

(This is the case of 12 colours, level 6, of the general bound of [HMT, Theorem 1]:
a + c ≥ max_l 2·C(m, l) / (C(m − k, l) + C(m − k, l − k)) for lists of size k on m colours.)

So **13 ≤ n ≤ 19**. The remaining sections exclude each of these seven values.

**Degrees.** For a colour c let d(c) be the number of lists through c, a list of L and a list of R being counted
separately (so a 4-set lying in both L and R counts twice). The *star* of c is the collection of these d(c)
lists; the *tail* of a list through c is the list minus c, a triple of colours.

**Lemma 3.4.** (i) Σ_c d(c) = 4N ≤ 124. (ii) For every colour c the tails of the star of c cover all other
n − 1 colours; hence 3·d(c) ≥ n − 1. (iii) If 3·d(c) = n − 1 the tails at c are pairwise disjoint and partition
the other colours; in particular the lists through c are distinct 4-sets, each on one side only.

*Proof.* (i) Each list has 4 colours. (ii) By Lemma 3.1 every other colour lies in a list through c. (iii) is
(ii) with equality. ∎

## 4. Protected stars and laws

Throughout, x (and y) denote chosen colours, U the palette minus the chosen colours, and Z = T ∩ U.

### 4.1 One protected star

Fix a colour x of degree d, with a left lists x + A_1, …, x + A_a and d − a right lists x + B_1, …, x + B_{d−a}
(tails A_i, B_j ⊆ U, |U| = n − 1). By Lemma 2.2 we may and do assume **a ≤ d − a**, i.e. a ≤ ⌊d/2⌋. The left
tails are distinct, because L is a set of lists. The N − d ≤ 31 − d lists not through x are 4-subsets of U.

**Lemma 4.1 (x blue).** If x ∉ T and T meets each of A_1, …, A_a, then no list through x fails.

*Proof.* Right lists through x contain the blue colour x, so are not inside T. A left list x + A_i meets T. ∎

**Lemma 4.2 (x allowed in T).** Call a pair (b, Z), b ∈ {0, 1}, Z ⊆ U, *valid* if either b = 0 and Z meets every
left tail A_i, or b = 1 and Z contains no right tail B_j. For a valid pair let T = Z if b = 0 and T = Z ∪ {x}
if b = 1. Then no list through x fails under T.

*Proof.* b = 0 is Lemma 4.1. If b = 1, the left lists contain the red colour x, and a right list x + B_j is
inside T only if B_j ⊆ Z. ∎

**Definition (law, p).** A *law* is a probability distribution D on valid pairs (in the situation of Lemma 4.1:
on sets Z meeting every left tail, with b = 0). Its *value* is

  p(D) = max over all 4-subsets S of U of max( Pr[S ⊆ Z], Pr[S ∩ Z = ∅] ).

**Lemma 4.3 (one-star certificate).** If there is a law D with (31 − d)·p(D) < 1, then (L, R) is not a jam.

*Proof.* Under D no list through x fails (Lemmas 4.1, 4.2). A list S not through x is a 4-subset of U; whether it
fails depends on Z only, and it fails with probability Pr[S ∩ Z = ∅] if it is a left list and Pr[S ⊆ Z] if it
is a right list, at most p(D) in either case. There are N − d ≤ 31 − d such lists (a set in both L and R
counted twice). Apply Lemma 2.3. ∎

Note that the value p(D) maximises over *all* 4-subsets of U on *both* sides. So nothing is assumed about the
lists outside the star: not their sides, their number beyond N − d ≤ 31 − d, nor their positions.

**Star classes.** The *type* of a point u ∈ U is the set of tails (of those under consideration) that contain u.
Up to renaming the points of U, a system of tails is determined by the multiset of the types of the points; in
it every tail occurs in exactly three types. Renaming points, and permuting the left tails among themselves and
the right tails among themselves, carries valid pairs to valid pairs and preserves p. Hence it is enough to
give one law for each *class*: an orbit of type multisets under S_a × S_{d−a}.

* In the situation of Lemma 4.1 only the a left tails are considered: a class is an isomorphism class of
  a distinct triples inside a set of n − 1 points (points in no left tail have empty type). For a = 0, 1, 2, 3, 4
  there are 1, 1, 3, 12, 66 classes (for every n − 1 ≥ 12).
* In the situation of Lemma 4.2 all d tails are considered. By Lemma 3.4(ii) they cover U, so every type is
  non-empty. The census used is the set of all multisets of n − 1 non-empty types in which every tail occurs
  exactly three times, modulo S_a × S_{d−a}. Systems with repeated tails are included; this is harmless (a
  superset of what can occur).

### 4.2 Two protected stars

Fix two colours x, y. In each application below a family H of sets of colours (the *core*) is specified,
and the following property is proved:

 (∗) if a painting T meets every member of H and contains no member of H, then no list through x or y fails
   under T, whatever the sides of these lists.

(When H is the set of all lists through x or y, (∗) is immediate: a list that meets T and is not inside T fails
on neither side.)

Let U be the palette minus {x, y}. Call Z ⊆ U *valid* if for some choice of the colours of x and y the painting
T ⊇ Z, T ∩ U = Z, meets every member of H and contains none. A *law* is a probability distribution on valid
sets Z, and p(D) is defined as before (maximum over all 4-subsets S of U of Pr[S ⊆ Z] and Pr[S ∩ Z = ∅]).

**Lemma 4.4 (two-star certificate).** If the lists not through x or y number at most N_out, and there is a law D
with N_out·p(D) < 1, then (L, R) is not a jam.

*Proof.* For each Z in the support choose colours for x and y as in the definition of valid; by (∗) no list
through x or y fails. A list through neither is a 4-subset of U and fails with probability at most p(D). Apply
Lemma 2.3. ∎

### 4.3 The three kinds of law used

All laws have integer weights, so all probabilities are rational numbers with explicit denominators.

* **Group laws** (one star; n = 13–16). The points of U are split into groups, a group being the set of points of
  one type. A law is a list of rows (b; s_1, …, s_g; w): with probability w/D, x is red iff b = 1 and Z is the
  union of independent uniformly random s_i-subsets of the groups.
* **Key laws** (one star; n = 16, 17). The *key* of a pair (b, Z) is (b, |Z|, the sorted sizes |Z ∩ A_i|, the
  sorted sizes |Z ∩ B_j|). Validity depends only on the key. A law assigns an integer mass to some keys; every
  pair with that key receives that mass, and the law is the normalised measure.
* **Class laws** (two stars; n = 16, 18, 19). The key of Z ⊆ U records |Z| and the sizes of the intersections of
  Z with the blocks of the core (precise form in the bundle's README). A law assigns a weight to some keys; the
  class of a key is the set of all valid Z with that key; a class is chosen with probability proportional to
  its weight and Z uniformly inside it.

For each law the verifier checks from the definitions that it is a probability distribution supported on valid
pairs (sets), computes p exactly, and tests N_out·p < 1 with integers.

## 5. n = 13

Let x be a colour of least degree d. By Lemma 3.4, 3d ≥ 12 and 13d ≤ Σ d(c) ≤ 124, so 4 ≤ d ≤ 9, and
a ≤ ⌊d/2⌋ ≤ 4. Use Lemma 4.1 (x blue). |U| = 12. For each of the 1 + 1 + 3 + 12 + 66 = 83 classes of a ≤ 4 distinct
left tails there is a group law (`n13/laws_q13.json`). Let P_a be the largest value p among the classes with a
tails:

 P_0 = 1/33, P_1 = 1040749/31500000, P_2 = 21241381/600000000, P_3 = 1109603/30000000, P_4 = 402299/10000000.

For every pair (d, a) with 4 ≤ d ≤ 9 and 0 ≤ a ≤ ⌊d/2⌋ one has (31 − d)·P_a < 1; the largest value is at
(d, a) = (4, 2): 27·P_2 = 191172429/200000000 = 0.955862. By Lemma 4.3, n ≠ 13.

## 6. n = 14

Let x be a colour of least degree d: 3d ≥ 13 and 14d ≤ 124 give 5 ≤ d ≤ 8, a ≤ ⌊d/2⌋ ≤ 4, |U| = 13.

*All (d, a) except (5, 2).* Lemma 4.1 with the 83 group laws of `n14/laws_q14.json`:
P_0 = 5/143, P_1 = 1840987/50000000, P_2 = 77111/2000000, P_3 = 397819/10000000, P_4 = 1501193/35000000, and
(31 − d)·P_a < 1 for (d, a) ≠ (5, 2), d = 5..8, a ≤ ⌊d/2⌋. The largest value is 25·P_3 = 397819/400000 =
0.994548 at (6, 3); next 23·P_4 = 0.986498 at (8, 4).

*(d, a) = (5, 2).* The two left tails A_1 ≠ A_2 meet in h ∈ {0, 1, 2} points.
 * h = 1 or 2 (two of the three classes of two triples): Lemma 4.1; the two laws have p ≤ 8544441/224000000,
  26p ≤ 0.991765.
 * h = 0. Here Lemma 4.1 is not enough (the law in the file gives 26p = 1.0024) and Lemma 4.2 is used. The five
  tails cover the 13 points of U (Lemma 3.4), with A_1 ∩ A_2 = ∅. The census of such systems (multisets of 13
  non-empty types on 5 tails, each tail three times, no type containing both left tails, modulo S_2 × S_3) has
  10 classes; `n14/laws_q14_d5_bit.json` has a group law for each, with p ≤ 352853/10000000,
  26p ≤ 0.917418.

By Lemma 4.3, n ≠ 14.

## 7. n = 15

Let x be a colour of least degree d: 3d ≥ 14 and 15d ≤ 124 give 5 ≤ d ≤ 8, a ≤ ⌊d/2⌋, |U| = 14.

| (d, a) | lemma | classes / laws | file | worst (31 − d)·p |
|---|---|---|---|---|
| (5, 0), (5, 1) | 4.1 | 1, 1 | n15/laws1_q15.json | 26·4112023/110000000 = 0.971933 |
| (5, 2) | 4.2 | 3 (5 tails covering 14 points) | n15/bitlaws_q15_d5_a2.json | 26·705983/20000000 = 0.917778 |
| (6, 0), (6, 1), (6, 2) | 4.1 | 1, 1, 3 | n15/laws1_q15.json | 25·787059/20000000 = 0.983824 |
| (6, 3) | 4.2 | 295 (6 tails covering 14 points) | n15/bitlaws_q15_d6_a3.json | 25·361373/10000000 = 0.903432 |
| (7, a), a ≤ 3 | 4.1 | 1, 1, 3, 12 | n15/laws1_q15.json | 24·63303/1562500 = 0.972334 |
| (8, a), a ≤ 4 | 4.1 | 1, 1, 3, 12, 66 | n15/laws1_q15.json | 23·4320969/100000000 = 0.993823 |

These are all pairs (d, a) with 5 ≤ d ≤ 8 and a ≤ ⌊d/2⌋. By Lemma 4.3, n ≠ 15.

## 8. n = 16

Here |U| = 15 for one star, and by Lemma 3.4 every degree is at least 5. If there were at most one colour of
degree 5 and no colour of degree 6 or 7, the degree sum would be at least 5 + 15·8 = 125 > 124. So one of the
following three cases occurs (the chosen colour need not have least degree).

**Case A: two colours x, y of degree 5.** By Lemma 3.4(iii) the five tails at x partition the other 15 colours,
and likewise at y. So y lies in exactly one list through x: exactly one list {x, y, u, v} contains both. The
other four x-tails A_1..A_4 avoid y, u, v and partition the remaining 12 colours W; the other four y-tails
B_1..B_4 avoid x, u, v and partition W as well. The core H consists of the 9 lists through x or y; (∗) holds
trivially. The other N − 9 ≤ 22 lists are 4-subsets of U = {u, v} ∪ W (14 colours). Up to renaming colours the
core is determined by the 4×4 matrix M_ij = |A_i ∩ B_j|, which has all line sums 3; permuting rows or columns
renames tails, transposing swaps x and y. There are 2008 such matrices in 12 classes. For each class
`n16/tslaws/` contains a class law; the largest value is p = 338287417/7875000000, 22p = 0.945057. Lemma 4.4.

**Case B: a colour x of degree 6**, a ≤ 3.
 * a = 0, 1: Lemma 4.1, `n16/laws1_q16.json`: P_0 = 1/26, P_1 = 98400233/2475000000; 25·P_1 = 98400233/99000000 =
  0.993942.
 * a = 2: Lemma 4.2; six tails covering 15 points: 62 classes; `n16/bitlaws_q16_d6_a2.json`; 25p ≤ 0.968420.
 * a = 3: Lemma 4.2; 73 classes; `n16/bitlaws_q16_d6_a3.json`; 25p ≤ 0.969784.

**Case C: a colour x of degree 7**, a ≤ 3.
 * a = 0, 1, 2: Lemma 4.1, `n16/laws1_q16.json`: P_2 = 51371/1250000, 24·P_2 = 0.986323.
 * a = 3: Lemma 4.2. Seven tails (3 left, 4 right) covering 15 points: the census has 595456 type multisets in
  6925 classes under S_3 × S_4. `n16/laws_d7_a3.txt` contains a key law for each class; the largest value is
  p = 408363203/10000000065, 24p = 0.980072.

By Lemmas 4.3 and 4.4, n ≠ 16.

## 9. n = 17

By Lemma 3.4 every degree is at least 6 (3d ≥ 16), and since 17·8 = 136 > 124 some colour x has degree 6 or 7.
By Lemma 2.2, a ≤ 3. |U| = 16.

| case | lemma | classes / laws | file | worst N_out·p |
|---|---|---|---|---|
| d = 6, a = 0 | 4.2 | 4 | n17/laws6.txt | 25·128205141/3333332575 = 0.961539 |
| d = 6, a = 1 | 4.2 | 9 | n17/laws6.txt | 0.990001 |
| d = 6, a = 2 | 4.2 | 15 | n17/laws6.txt | 25·397537274/10000000333 = 0.993843 |
| d = 6, a = 3 | 4.2 | 17 | n17/laws6.txt | 0.992215 |
| d = 7, a = 0 | 4.1 | 1 (Z uniform among 8-subsets of U; p = C(12,4)/C(16,8) = 1/26) | n17/laws_nobit.txt | 24/26 = 0.923077 |
| d = 7, a = 1 | 4.1 | 1 (one left tail) | n17/laws_nobit.txt | 24·36762805/909090793 = 0.970538 |
| d = 7, a = 2 | 4.2 | 1182 | n17/laws7_2.txt | 0.982764 |
| d = 7, a = 3 | 4.2 | 1725 | n17/laws7_3.txt | 24·411995929/9999999833 = 0.988790 |

The censuses for Lemma 4.2 are: six tails covering 16 points (140 type multisets; 4, 9, 15, 17 classes under
S_a × S_{6−a} for a = 0, 1, 2, 3) and seven tails covering 16 points (118300 type multisets; 1182 and 1725
classes for a = 2, 3). All laws are key laws. By Lemma 4.3, n ≠ 17.

## 10. n = 18

By Lemma 3.4 every degree is at least 6 (3d ≥ 17). If at most one colour had degree 6 the degree sum would be
at least 6 + 17·7 = 125 > 124. So there are two colours x, y of degree 6.

*Stars of degree 6.* The six tails at x have 18 places and cover the 17 other colours. So exactly one colour
r_x lies in two tails and every other colour in exactly one; in particular the six lists through x are distinct
and no two of their tails coincide. The number of lists containing both x and y is the number of x-tails
containing y, and also the number of y-tails containing x. Hence r_x = y if and only if r_y = x, and there are
two types.

**Type II: r_x = y (two common lists).** The common lists are {x, y, u, v} and {x, y, u′, v′} with u, v, u′, v′
distinct (only y is repeated at x). The other four x-tails A_1..A_4 partition the remaining 12 colours W, and
so do the other four y-tails B_1..B_4 (at y only x is repeated, and x, u, v, u′, v′ lie in the two common tails). Core H = the 10 lists through x or y. N_out = N − 10 ≤ 21, U = {u, v, u′, v′} ∪ W (16 colours). The
core is determined up to renaming by the 4×4 matrix |A_i ∩ B_j| with line sums 3 (12 classes, as in Section 8).

**Type I: r_x ≠ y (one common list {x, y, u, v}).** Let W be the other 14 colours. The five other x-tails
A_1..A_5 do not contain y, have 15 places and cover W. Either (a) r_x ∈ {u, v}: one tail is {r_x} plus two
colours of W and the tails partition W ∪ {r_x}; or (b) r_x ∈ W: two tails meet exactly in r_x, and otherwise the
tails are disjoint and lie in W. Define *x-blocks* P_1..P_5, a partition of W into four triples and one pair:
in (a) the four tails inside W and the pair (tail containing r_x) minus r_x; in (b) one of the two tails
through r_x, the other one minus r_x (a pair), and the three remaining tails. Each block lies inside one of
the tails A_i, and different blocks in different tails. Define y-blocks Q_1..Q_5 in the same way.

Core: H = { {x, y, u, v} } ∪ { {x} ∪ P_i } ∪ { {y} ∪ Q_j }, 11 sets. Property (∗): if T meets {x} ∪ P_i and
does not contain it, then T meets the larger set x + A_i and does not contain it; so the list x + A_i fails on
neither side. The same holds for y, and {x, y, u, v} is itself in H. All 11 lists through x or y are thus
protected, N_out = N − 11 ≤ 20, and U = {u, v} ∪ W (16 colours). Up to renaming colours, H is determined by the
5×5 matrix M_ij = |P_i ∩ Q_j|, whose row sums and column sums are (3, 3, 3, 3, 2); the symmetries are the
permutations of the four triple rows, of the four triple columns, and the transpose. There are 70512 such
matrices in 129 classes.

`n18/laws18/` contains a class law for each of the 129 + 12 classes. Type I: largest value
p = 2177035207577/43553999738676, 20p = 0.999695 (pattern 21000 11001 01200 00120 00011). Type II: largest
21p = 0.958640. By Lemma 4.4, n ≠ 18.

## 11. n = 19

By Lemma 3.4 every degree is at least 6 (3d ≥ 18), and by Lemma 3.4(iii) the six tails of a colour of degree 6
partition the other 18 colours. If at most one colour had degree 6 the degree sum would be at least
6 + 18·7 = 132 > 124. Let x, y be two colours of degree 6. As in Section 8, Case A: exactly one list
{x, y, u, v} contains both; the other five x-tails A_1..A_5 and the other five y-tails B_1..B_5 are two
partitions of the remaining 15 colours W into triples. Core H = the 11 lists through x or y; N_out = N − 11 ≤ 20;
U = {u, v} ∪ W (17 colours). The core is determined up to renaming by the 5×5 matrix |A_i ∩ B_j| with all line
sums 3, modulo row permutations, column permutations and transposition: 153040 matrices, 30 classes.
`n19/laws/` contains a class law for each class; the largest value is p = 678353172139/14295937500000,
20p = 0.949015. By Lemma 4.4, n ≠ 19.

## 12. Conclusion and verification

Sections 5–11 contradict 13 ≤ n ≤ 19 (Section 3). So no jam with total at most 31 exists, and by Lemma 2.1
every bipartite graph on at most 31 vertices is 4-choosable. ∎

**What the computer checks.** `certificates/verify_all.py` (see `certificates/README.md`) establishes, in exact
arithmetic, the following statements, which are all that Sections 5–11 take from the computer:

1. *Census counts:* the numbers of classes quoted above (1, 1, 3, 12, 66 triple systems; the star censuses
   10; 3, 295; 62, 73, 6925; 4, 9, 15, 17, 1182, 1725; the matrix censuses 12, 129, 30). Star censuses are
   counted by Burnside's lemma, triple systems and matrices by complete enumeration.
2. *Completeness:* the laws in each file belong to pairwise different classes of the relevant census, and their
   number equals the number of classes; so each class has a law.
3. *Validity:* each law has positive integer weights, is a probability distribution, and every painting of
   positive probability satisfies the protection condition (Lemma 4.1, Lemma 4.2, or "meets every member of H
   and contains none"), tested from the definition.
4. *Value:* p is the exact maximum over all 4-subsets S of U of Pr[S ⊆ Z] and Pr[S ∩ Z = ∅], and N_out·p < 1
   with N_out as stated in each section.

The output of the run is `certificates/verify_all.log`; its last line is `ALL PALETTES CERTIFIED`.

| n | cells | laws | largest N_out·p |
|---|---|---|---|
| 13 | least degree 4..9, a ≤ ⌊d/2⌋ | 83 | 0.955862 |
| 14 | least degree 5..8, a ≤ ⌊d/2⌋ | 83 + 10 | 0.994548 |
| 15 | least degree 5..8, a ≤ ⌊d/2⌋ | 83 + 3 + 295 | 0.993823 |
| 16 | two colours of degree 5; a colour of degree 6; a colour of degree 7 | 12 + 83 + 62 + 73 + 6925 | 0.993942 |
| 17 | a colour of degree 6 or 7 | 45 + 2 + 1182 + 1725 | 0.993843 |
| 18 | two colours of degree 6 (types I, II) | 129 + 12 | 0.999695 |
| 19 | two colours of degree 6 | 30 | 0.949015 |

## References

[ERT] P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Proc. West Coast Conference on Combinatorics,
Graph Theory and Computing (Arcata, 1979), Congressus Numerantium 26 (1980), 125–157.

[HMT] D. Hanson, G. MacGillivray, B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996),
183–192. (Lemma 1: on a minimal palette every pair of colours lies in a common list. Theorem 1: the counting
bound quoted after Lemma 3.3. Theorem 3: n(k) ≤ k·n(k − 2) + 2^k, whence n(4) ≤ 40.)
