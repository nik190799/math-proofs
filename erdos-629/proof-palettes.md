# Jams of total at most 39: lower bounds on small and large palettes (Erdős problem 629, k = 4)

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

A graph is *k-choosable* if every assignment of k-element lists to its vertices admits a proper colouring from the
lists. Let n(k) be the least number of vertices of a bipartite graph that is not k-choosable (Erdős problem 629).
The problem goes back to [ERT]; it is known that n(4) ≤ 40 [HMT], and the earlier note [N33] proves n(4) ≥ 33. This note does not improve
that bound. It proves four lower bounds that hold for jams on particular palettes, and it shows that these pin
down where a counterexample to n(4) = 40 could lie.

We use the notions of [N33] (restated in Section 2): a *jam* is a pair (L, R) of families of 4-sets of colours
such that every painting has a failing list; its *total* is N = |L| + |R|; its *palette* is the set of colours
used. A bipartite graph on v vertices that is not 4-choosable yields a jam of total at most v [N33, Lemma 2.1].
We call a jam *pair-covering* if every two colours of its palette lie together in some list (left or right).
"A jam on n colours" means a jam whose palette has exactly n colours.

**Theorem 1.** Every jam whose palette has at most 11 colours has total at least 40.

**Theorem 2.** A pair-covering jam on 20 colours has total at least 35; on 21 colours, at least 37; on 22
colours, at least 40.

**Theorem 3.** A pair-covering jam on 12 colours has total at least 36.

**Theorem 4.** A pair-covering jam on 13 colours has total at least 35.

**Corollary 5.** Suppose a jam of total N ≤ 39 exists. Then there is a pair-covering jam of total at most N on
n colours with

* 12 ≤ n ≤ 21 in general;
* n ≤ 20 if N ≤ 36, and n ≤ 19 if N ≤ 34;
* n ≥ 13 if N ≤ 35, and n ≥ 14 if N ≤ 34.

So a jam of total 33 or 34 would yield a pair-covering jam on 14 to 19 colours, and one of total 35 a
pair-covering jam on 13 to 20 colours.

Remarks on sharpness. The jam of Hanson, MacGillivray and Toft [HMT] (20 left and 20 right lists on 11 colours)
has total 40, so Theorem 1 is sharp. A jam with 16 left and 24 right lists on 12 colours (Section 6.4) shows that
Theorem 3 cannot be pushed beyond 40 on 12 colours. The bounds 35 and 37 of Theorem 2 are the pair-covering
numbers C(20, 4, 2) = 35 and C(21, 4, 2) = 37 [Sch, Mi, GS, LJCR]; they use only the pair-covering property,
and the counting argument cannot give more. The bound 40 on 22 colours uses the jam property: C(22, 4, 2) = 39,
and the coverings with 39 blocks are excluded by a blocking set (Section 5).

The 20- and 21-colour cases of Theorem 2 and the reductions are by hand. Theorem 1, the 22-colour case of
Theorem 2, and Theorems 3 and 4 are computer-assisted: each computer step is a finite check of explicit stored
objects (class lists of triple systems, probability laws with integer weights, an exhaustive enumeration),
done in exact integer arithmetic by `certificates-palettes/verify_all.py` (Section 9). No LP or SAT solver is trusted
anywhere.

## 2. Definitions and facts used from the earlier note

**Definitions** ([N33, Section 2]). A *list* is a 4-element set of colours. A *pair of families* (L, R) consists
of a finite set L of lists (left lists) and a finite set R of lists (right lists); the same 4-set may lie in both.
Its *total* is N = |L| + |R| and its *palette* is the union of its lists. A *painting* is a set T of colours (the
red colours). Under T a left list *fails* if it is disjoint from T, and a right list *fails* if it is contained
in T. (L, R) is a *jam* if every painting has a failing list.

The following facts are proved in [N33]; we use them as stated.

* **Reduction** [N33, Lemma 2.1]. If a bipartite graph on v vertices is not 4-choosable, there is a jam of total
  at most v.
* **Side exchange** [N33, Lemma 2.2]. If (L, R) is a jam, so is (R, L), with the same total and palette (a list
  misses T iff it lies in the complement of T).
* **First moment** [N33, Lemma 2.3]. If for some probability distribution on paintings the failure
  probabilities of all lists sum to less than 1, then (L, R) is not a jam.
* **Palette law** [N33, Lemma 3.2; HMT, Lemma 1]. If two colours u ≠ v of a jam lie in no common list, then
  replacing v by u everywhere gives a jam of total at most the original total on one colour fewer.

Two immediate consequences:

* **Padding.** If (L, R) is a jam and S is a 4-subset of its palette not in L, then (L ∪ {S}, R) is a jam with the
  same palette, total one larger, and it is pair-covering if (L, R) is (any painting has a failing list of
  (L, R)).
* **Minimal palette.** If some jam has total at most N, take one of total at most N with the fewest colours. By the
  palette law it is pair-covering. (The minimum is over all jams of total *at most* N; this is what makes the
  palette law applicable.)

**Stars.** Fix a jam (L, R) of total N on a palette P of n colours and a colour x. Put U = P ∖ {x}, u = |U| = n − 1.
The *left tails* of x are the triples S ∖ {x} for the left lists S through x, the *right tails* those of the right
lists through x. Since L and R are sets, the l left tails are distinct triples, and so are the r right tails
(a left tail may equal a right tail). The *degree* of x is d = l + r and its *type* is (d; l, r), also written
(l, r). The other N − d lists (the *outside* lists) are 4-subsets of U; L_o = |L| − l of them are left lists and
R_o = |R| − r right lists. Counting incidences, Σ_x d(x) = 4N, Σ_x l(x) = 4|L| and Σ_x r(x) = 4|R|. If the jam is
pair-covering, the tails at x cover U, so 3d ≥ n − 1.

## 3. The capacity inequality and its consequences

Throughout this section x is a colour of a jam of total N with left tails A = {A_1, ..., A_l} and right tails
B = {B_1, ..., B_r}, on U with |U| = u. A set Z ⊆ U is *valid* (for the star (A, B)) if Z meets every A_i or Z
contains no B_j. A *law* is a probability distribution on valid sets; for a law D put

  p_out(D) = max over 4-sets S ⊆ U of Pr[Z ∩ S = ∅],  p_in(D) = max over 4-sets S ⊆ U of Pr[S ⊆ Z],

p(D) = max(p_out, p_in), and call 1/p(D) the *value* of D.

**Lemma 3.1 (capacity inequality).** For every law D on valid sets, L_o·p_out(D) + R_o·p_in(D) ≥ 1. In particular
(N − d)·p(D) ≥ 1, that is, N − d ≥ value(D).

*Proof.* For a valid Z put T = Z if Z meets every A_i, and T = Z ∪ {x} otherwise (then Z contains no B_j). In the
first case x is blue: right lists through x cannot fail, and a left list {x} ∪ A_i fails iff A_i ∩ Z = ∅, which does
not happen. In the second case x is red: left lists through x cannot fail, and a right list {x} ∪ B_j fails iff
B_j ⊆ Z, which does not happen. So under T no list through x fails, and an outside left (right) list S fails iff
S ∩ Z = ∅ (S ⊆ Z). Since (L, R) is a jam, some outside list fails for every valid Z; summing over the outside lists,
1 ≤ Σ_S Pr[S fails] ≤ L_o·p_out + R_o·p_in. ∎

This is the first moment (Lemma 2.3 of [N33]) applied to a law protecting the star of x; read backwards it says
that every star of a jam of total N has "capacity" d + 1/p* at most N, where p* is the least p(D).

**Certified values.** A law with positive integer weights w_Z (total W) has
p(D) = M/W where M = max over 4-sets S of max(Σ_{Z ∩ S = ∅} w_Z, Σ_{S ⊆ Z} w_Z), so value(D) = W/M is an exact
rational. All values below are of this form.

**Lemma 3.2 (complementation).** Z ↦ U ∖ Z maps the valid sets of (A, B) onto the valid sets of (B, A), and maps a
law on the first onto a law on the second with p_out and p_in exchanged; the value is unchanged. ∎

**One-sided values.** For a system E of distinct triples of U let g_u(E) be the largest value of a law on the sets
meeting every member of E (with B = ∅ these are valid; with x blue every right list through x is safe). For
t ≥ 0 let g_u(t) = min over systems E of t distinct triples of g_u(E). A law on the transversals of A is a law on
valid sets of (A, B) for every B, and by Lemma 3.2 a law on the transversals of B gives one (with the same value)
on the sets containing no B_j. Hence:

**Lemma 3.3 (one-sided bound).** N − d ≥ max(g_u(A), g_u(B)) ≥ g_u(min(l, r)). ∎

For t = 0 the uniform law on the k-subsets gives g_10(0) ≥ 252/6 = 42 (k = 5), g_12(0) ≥ 924/28 = 33 (k = 6), and
the even mixture of 5- and 6-subsets gives g_11(0) ≥ 924/28 = 33. In particular (padding the palette to 10
colours and taking T uniform among its 5-subsets, as in [N33, Lemma 4.1]):

**Lemma 3.4 (level law).** A jam whose palette has at most 10 colours has total at least 42: under T uniform among
the 5-subsets of a 10-set containing the palette every list fails with probability 6/252 = 1/42. ∎

**Lemma 3.5 (cut K1).** For every 0 ≤ k ≤ u,

  l·C(u−3, k) + L_o·C(u−4, k) + R_o·C(u−4, k−4) ≥ C(u, k)  and  r·C(u−3, k−3) + L_o·C(u−4, k) + R_o·C(u−4, k−4) ≥ C(u, k).

*Proof.* Paint x blue (resp. red) and let Z be uniform among the k-subsets of U. Under x blue the right lists
through x are safe and a left list through x fails with probability C(u−3, k)/C(u, k); under x red symmetrically
with C(u−3, k−3)/C(u, k); an outside left (right) list fails with probability C(u−4, k)/C(u, k)
(C(u−4, k−4)/C(u, k)). Apply the first moment and multiply by C(u, k). ∎

Similarly, with T uniform among the k-subsets of the palette P (no colour fixed):

**Lemma 3.6 (sided level law).** |L|·C(n−4, k) + |R|·C(n−4, k−4) ≥ C(n, k) for every k. ∎

**Lemma 3.7 (valid-k-set lemma).** Let V_k be the number of valid k-subsets of U and
bad_k(A, B) = C(u, k) − V_k the number of k-subsets that miss some A_i and contain some B_j. Then for every k

  V_k ≤ L_o·C(u−4, k) + R_o·C(u−4, k−4),  equivalently  bad_k(A, B) ≥ need_k := C(u, k) − L_o·C(u−4, k) − R_o·C(u−4, k−4).

*Proof.* By the proof of Lemma 3.1 every valid Z has an outside list that fails under the corresponding painting:
a left list S with S ∩ Z = ∅ or a right list S with S ⊆ Z. A left list S is disjoint from at most C(u−4, k)
k-sets and a right list lies in at most C(u−4, k−4) of them. Count pairs (valid Z, failing outside list). ∎

For u = 10 and k = 5 both coefficients equal 6, so V_5 ≤ 6(N − d) whatever the side split is (the uniform law on
valid 5-sets has value V_5/6, so this is also Lemma 3.1 for that law). By Lemma 3.2, bad_k(A, B) = bad_{u−k}(B, A),
and the inequality for (B, A) at size u − k is the inequality for (A, B) at size k with L_o and R_o exchanged.

**Type conditions.** Combining these: in a pair-covering jam of total N on n colours with |L| = N_L, every colour
has a type (l, r) with

* 3(l + r) ≥ n − 1, l ≤ N_L, r ≤ N − N_L;
* (K1) of Lemma 3.5 for every k;
* N − d ≥ g_{n−1}(min(l, r)) (Lemma 3.3, with any certified lower bound for g),

and the n types satisfy Σ l = 4N_L, Σ r = 4(N − N_L); moreover N_L satisfies Lemma 3.6. We call such types
*admissible* (at n, N, N_L).

### Table 1

For u = 10, 11, 12 and small t, the isomorphism classes of systems of t distinct triples on u points were
listed, and for each class one law on its transversals is stored. The verifier re-checks (Section 9, C1 and C2):

* *completeness of the class lists*: the orbit sizes u!/|Aut(E)| add up to C(C(u, 3), t), and no two listed
  systems are isomorphic (so the list has exactly one system per class; |Aut| is counted by exhaustive search);
* *the laws*: every support set meets every triple of its class, weights are positive integers, and the value
  W/M is computed exactly.

| u | t: number of classes | certified g_u(t) ≥ |
|---|---|---|
| 10 | 1: 1, 2: 3, 3: 12, 4: 64, 5: 402, 6: 3385 | 38.5, 35.739, 33.154, 30.333, 28.0336, 25.0964 |
| 11 | 1: 1, 2: 3, 3: 12, 4: 65, 5: 429 | 30.984, 29.249, 27.963, 25.434, 24.587 |
| 12 | 1: 1, 2: 3, 3: 12, 4: 66, 5: 439 | 30.266, 28.246, 27.036, 24.857, 23.856 |

(The entries are the exact certified values rounded down; the verifier prints them. The certified values of the
individual classes are also used, to discard classes in Sections 4, 6 and 7. g_10(1) = 38.5 exactly is attained
by the stored law.)

## 4. Theorem 1: palettes of at most 11 colours

**Reduction.** Let J be a jam of total at most 39 whose palette has at most 11 colours. By Lemma 3.4 the palette
has exactly 11 colours. Choose such a J with the fewest colours among jams of total at most 39: by Lemma 3.4
again it has 11 colours, and by the palette law it is pair-covering (merging two colours would give a jam of
total ≤ 39 on 10 colours). Padding it with 4-subsets of the palette (there are 330) gives a pair-covering jam of
total exactly 39 on 11 colours. **So it suffices to show that no pair-covering jam of total 39 on 11 colours
exists.** Fix one; u = 10, Σd = 156, and 3d ≥ 10, so d ≥ 4.

**Step 1 (low types).** By Lemma 3.3 with Table 1 (g_10(t) > 38, 35, 33, 30, 28, 25 for
t = 1..6 and g_10(0) = 42), a colour of degree d ≤ 13 needs g_10(min(l, r)) ≤ 39 − d:

| d | 39 − d | needs min(l, r) ≥ | possible? |
|---|---|---|---|
| 4 | 35 | 3 | no (min ≤ 2) |
| 5 | 34 | 3 | no |
| 6 | 33 | 4 | no |
| 7 | 32 | 4 | no |
| 8 | 31 | 4 | only (4, 4) |
| 9 | 30 | 5 | no |
| 10 | 29 | 5 | only (5, 5) |
| 11 | 28 | 6 | no |
| 12 | 27 | 6 | only (6, 6) |
| 13 | 26 | 6 | only (6, 7), (7, 6) |

**Step 2 (the four types die).** Let x have one of the types (8; 4, 4), (10; 5, 5), (12; 6, 6), (13; 6, 7), and
by Lemma 3.2 (which preserves V_5 and exchanges the sides) assume the side A with t = min(l, r) tails is the left
side. By Lemma 3.3 the class of A has certified value at most 39 − d (otherwise x is already excluded). For every
such class A (9, 35, 109 and 5 classes respectively), an exact branch and bound over *all* systems B of at most
s = max(l, r) triples of U (no condition on B) gives

| type | 39 − d | classes A | max_B \|X_A ∩ C_B\| | V_5 ≥ | 6(39 − d) |
|---|---|---|---|---|---|
| (8; 4, 4) | 31 | 9 | 54 | 198 | 186 |
| (10; 5, 5) | 29 | 35 | 71 | 181 | 174 |
| (12; 6, 6) | 27 | 109 | 86 | 166 | 162 |
| (13; 6, 7) | 26 | 5 | 89 | 163 | 156 |

where X_A is the set of 5-subsets of U missing some A_i and C_B the set of 5-subsets containing some B_j, so that
bad_5(A, B) = |X_A ∩ C_B| and V_5 = 252 − |X_A ∩ C_B|. In every case V_5 > 6(39 − d), contradicting Lemma 3.7.
(The bound of the branch and bound at a node is the current count plus the sum of the largest remaining
single-triple gains, which is an upper bound by the union bound.)

**Step 3 (parity).** So every colour has degree at least 14. As 11·14 = 154 and Σd = 156, the degree multiset is
14^9 15^2 or 14^10 16. For d ∈ {14, 15, 16} we have 39 − d ≤ 25 < g_10(t) for all t ≤ 6, so min(l, r) ≥ 7, and the
types are (7, 7), (7, 8), (8, 7), (8, 8), (7, 9), (9, 7). Hence l − r = 0 at the degree-14 colours and
|l − r| ≤ 2 in total over the other colours: |Σ_x (l − r)| ≤ 2. But Σ_x (l − r) = 4(|L| − |R|), and |L| − |R| is
odd because |L| + |R| = 39. So |Σ(l − r)| ≥ 4, a contradiction. ∎

The verifier also confirms Steps 1–3 mechanically: for every |L| = 0..39 it lists the admissible types of
degree at most 13 (exactly the four above, up to l ↔ r) and checks that no multiset of 11 admissible types other
than these four has the required sums (Section 9, C3).

## 5. Theorem 2: palettes of 20, 21 and 22 colours

**Counting.** In a pair-covering jam on n colours every colour has 3d ≥ n − 1, so 4N = Σd ≥ n⌈(n − 1)/3⌉ (this is
Schönheim's bound [Sch] for the multiset of the N lists, which is a covering of the pairs). For n = 20, 21, 22
this gives N ≥ 35, ⌈147/4⌉ = 37 and ⌈154/4⌉ = 39. This proves the 20- and 21-colour statements, and leaves total
39 on 22 colours. (These bounds are the covering numbers: C(v, 4, 2) equals Schönheim's bound for v ≥ 11,
v ≠ 19 [Mi]; see also [GS] and [LJCR].)

Now let (L, R) be a pair-covering jam of total 39 on 22 colours. Count the N lists with multiplicity (a 4-set in
both L and R counts twice), and let m(v, w) be the number of lists containing both v and w.

**Lemma 5.1 (structure).** There are two colours a, b of degree 8 with m(a, b) = 4, all other colours have degree
7, every other pair has m = 1, and the 39 lists are 39 distinct 4-sets (L ∩ R = ∅).

*Proof.* The *excess* of v is e_v = 3d_v − 21 = Σ_{w ≠ v} (m(v, w) − 1) ≥ 0. Then Σ_v e_v = 3·156 − 22·21 = 6, each e_v
is a multiple of 3, and Σ_pairs (m − 1) = 6·39 − 231 = 3. If one colour had e_v = 6, every pair with m ≥ 2 would
contain it, and its other end would also have positive excess. So exactly two colours a, b have e = 3, all others
e = 0; every pair with m ≥ 2 has both ends in {a, b}, so m(a, b) = 4 and all other m = 1. A 4-set counted twice
would give six pairs with m ≥ 2. ∎

**Lemma 5.2 (frame).** Up to renaming, the colours are a, b, the 8 colours of Q = {12, ..., 19} and the 12 colours
of P = {0, ..., 11}, where P is identified with the off-diagonal cells (i, j), i ≠ j, of a 4 × 4 grid, and the 12
lists through a or b are {a} ∪ (row i), {b} ∪ (column i) (i = 0..3, each row and column has 3 cells) and
{a, b, 12 + 2i, 13 + 2i} (i = 0..3). The other 27 lists are 4-subsets of P ∪ Q covering exactly once each pair of
P ∪ Q that is not inside a row, a column or one of the pairs {12 + 2i, 13 + 2i} (162 pairs).

*Proof.* The four lists through {a, b} are {a, b, x_i, y_i}; since m(a, ·) = 1 otherwise, the 8 colours x_i, y_i are
distinct: call them Q. The other four lists through a contain neither b nor a colour of Q, so their triples
partition the remaining 12 colours P; likewise for b. An a-triple and a b-triple share at most one colour (m = 1),
so P maps injectively into the 4 × 4 grid (a-triple, b-triple), with 3 cells per row and per column; the 4 empty
cells form a permutation matrix, and renaming the b-triples puts them on the diagonal. All pairs through a or b
are now covered (m(a, ·) = m(b, ·) = 1 apart from m(a, b) = 4), and so are the 12 + 12 + 4 pairs inside rows,
columns and Q-pairs. The remaining 39 − 12 = 27 lists therefore avoid a and b and cover each of the other
C(20, 2) − 12 − 12 − 4 = 162 = 27·6 pairs of P ∪ Q exactly once. ∎

**Lemma 5.3 (blocking sets).** If a painting T meets every list and contains no list, then T is good for every
split of the lists into left and right, so (L, R) is not a jam. ∎ (No left list is disjoint from T and no right
list lies in T.)

**Computation (Section 9, C4).** Every completion of the frame has a blocking set. The colour 0 ∈ P has degree 7
and lies in 2 frame lists, so its other 5 lists partition its 15 remaining partners into triples of allowed
pairs; there are 140096 such *root neighbourhoods*. The group of permutations of the 22 colours generated by
permuting the grid indices simultaneously in rows and columns, transposing the grid (which exchanges a and b),
and permuting and flipping the four Q-pairs maps the frame onto itself (checked for each of its 18432 elements);
its subgroup fixing the colour 0 has 1536 elements and splits the root neighbourhoods into 153 orbits (orbit sizes
add up to 140096). Any completion is mapped by an element of this subgroup to a completion containing one of the
153 representative neighbourhoods; blocking sets are mapped to blocking sets. For each representative an exact
cover search (dancing links over the 162 pairs and the 1769 admissible 4-sets) lists all completions containing
it: 4 completions in total. Each is checked to be a covering of the stated kind (pair {a, b} four times, every
other pair once, frame included), and each has exactly 16 blocking sets among the 2^22 paintings; one of them is
T = {0, 2, 4, 5, 7, 8, 9, 10, 12, 13, a} for the completion listed in Appendix A.

So no pair-covering jam of total 39 on 22 colours exists, and with the counting above no pair-covering jam of
total at most 39 on 22 colours. ∎

*Remark.* The 4 completions form one orbit of the frame group (2304 labelled completions, stabiliser of order 8),
so the (22, 4, 2) covering with 39 blocks is unique up to isomorphism. This is checked but not used.

## 6. Theorem 3: 12 colours

**Reduction.** By padding (Section 2) it suffices to exclude a pair-covering jam of total exactly 35 on 12 colours,
and by side exchange we may assume |L| ≤ 17. Then u = 11, Σd = 140 < 12·12, so some colour has degree d ≤ 11
(a *low* colour). We show that no admissible low type survives.

**Lemma 6.1.** Let (l, r) be an admissible type at (12, 35, |L|) with d = l + r ≤ 11. Put t = min(l, r),
s = max(l, r), and use Lemma 3.2 to make the t-side the left side A (exchanging L_o and R_o if l > r). If x has this
type then:

1. A is a system of t distinct triples whose class has certified one-sided value at most 35 − d (Lemma 3.3);
2. B is a system of s distinct triples with A ∪ B covering U (pair-covering);
3. bad_k(A, B) ≥ need_k for every k with need_k > 0 (Lemma 3.7, with the sides as arranged);
4. **every** law on valid sets of (A, B) has value at most 35 − d (Lemma 3.1).

So x is excluded as soon as one law on valid sets of (A, B) with value > 35 − d is exhibited.

**Computation (Section 9, C5).** For each |L| ≤ 17 that satisfies Lemma 3.6 and admits a multiset of 12 admissible
types with the right sums, the verifier lists the admissible low types; t ≥ 1 always (min(l, r) = 0 would need
35 − d ≥ g_11(0) = 33, i.e. d ≤ 2, against 3d ≥ 11), and t ≤ 5. For each such type and each class A allowed by
item 1 (with A the listed representative, which is no loss since the whole problem is invariant under renaming
U), it enumerates **all** labelled systems B satisfying items 2 and 3 (a C program with valid pruning; every
survivor is re-checked by direct counting in Python), and for every survivor it checks a stored law (integer
weights on explicit subsets of U) for validity and computes its exact value. The feasible |L| are 14, 15, 16, 17.

| |L| | admissible low types (l, r) | surviving labelled stars | least law value | 35 − d |
|---|---|---|---|---|
| 14 | (2,3), (3,4), (4,5) | 0 | | |
| 15 | (1,3), (2,3), (3,4), (4,5) | 0 | | |
| 16 | (1,3), (2,2), (2,3), (3,3), (3,4), (4,4), (4,5), (5,5) | 0 | | |
| 17 | (2,2) | 15 | 32.630 | 31 |
| 17 | (2,3) | 300 (60 + 240, two classes A) | 32.200 | 30 |
| 17 | (3,4) | 9 | 31.855 | 28 |
| 17 | (4,4) | 2 (two classes A) | 30.608 | 27 |
| 17 | (3,2), (3,3), (4,3), (4,5), (5,4), (5,5) | 0 | | |

So every colour has degree at least 12 and Σd ≥ 144 > 140, a contradiction. ∎

### 6.4 A jam of total 40 on 12 colours

The 20 + 20 jam of [HMT] on 11 colours: with the pairs {0,1}, {2,3}, {4,5}, {6,7} and the edges {8,9}, {8,10},
{9,10}, both L and R contain the 12 lists (pair) ∪ (edge); in addition L contains the 8 transversals of the four
pairs that take the second element of an odd number of pairs, and R the 8 others. Replacing the three edges by
the gadget K = {{8,9}, {10,11}} on the left and M = {{8,10}, {8,11}, {9,10}, {9,11}} on the right gives 8 + 8 = 16
left and 8 + 16 = 24 right lists on 12 colours. Both are jams (the verifier checks all 2^11 and 2^12 paintings).
They are quoted only for sharpness and are not used.

## 7. Theorem 4: 13 colours

By padding it suffices to exclude a pair-covering jam of total exactly 34 on 13 colours; by side exchange
|L| ≤ 17. Now u = 12 and Σd = 136 < 13·11, so some colour has degree at most 10. Lemma 6.1 holds verbatim with 35
replaced by 34 (and g_12(0) = 33 excludes t = 0 since 3d ≥ 12). The computation (Section 9, C6) is the same as in
Section 6:

| |L| | admissible low types (l, r) (d ≤ 10) | surviving labelled stars | least law value | 34 − d |
|---|---|---|---|---|
| 13 | (2,2), (2,3), (3,3) | 0 | | |
| 13 | (4,5) | 108 | 31.219 | 25 |
| 14–17 | (2,2), (2,3), (3,2), (3,3), (5,5) | 0 | | |
| 14–17 | (4,4) | 139 (109 + 30, two classes A) | 29.535 | 26 |
| 14–17 | (4,5), and (5,4) at 15–17 | 864 each | 31.039 | 25 |

So every degree is at least 11 and Σd ≥ 143 > 136. ∎

## 8. Proof of Corollary 5

Let J be a jam of total N ≤ 39 and take a jam J′ of total N′ ≤ N with the fewest colours among jams of total at
most N; it is pair-covering (Section 2), on n colours say. By Theorem 1, n ≥ 12. If n ≥ 23, then
4N′ ≥ n⌈(n − 1)/3⌉ ≥ 23·8 = 184 > 156, impossible. By Theorem 2, n ≠ 22; n = 21 needs N′ ≥ 37 and n = 20 needs
N′ ≥ 35. By Theorem 3, n = 12 needs N′ ≥ 36; by Theorem 4, n = 13 needs N′ ≥ 35. Since N′ ≤ N, the stated ranges
follow. ∎

## 9. What the computer checks

`certificates-palettes/verify_all.py` (see `certificates-palettes/README.md`) recomputes everything below from the stored data and
prints one line per theorem; a complete run takes about 35 seconds on one core. It uses Python integers,
Fractions and integer numpy arrays (with an explicit bound guaranteeing that no int64 sum overflows), and two
small C programs that it compiles itself. No LP or SAT solver is used: the stored laws are certificates and are
only evaluated.

* **C1 (class lists).** `lib.check_class_list`: for u = 10 (t ≤ 6), u = 11 and u = 12 (t ≤ 5), the stored systems
  satisfy Σ u!/|Aut(E)| = C(C(u, 3), t) and are pairwise non-isomorphic; |Aut| and isomorphism by exhaustive
  backtracking on the covered points (times the factorial of the number of uncovered points).
* **C2 (one-sided laws).** `cells.onesided_values`: one law per class (files `data/os_u10`, `os_u11`, `os_u12`);
  each support set meets every triple of the class; the value W/M is computed exactly over all 4-sets. The level
  values g_u(0) are recomputed from the uniform laws. Output: Table 1.
* **C3 (Theorem 1).** `part11.run`: (a) the admissible types of degree ≤ 13 at total 39, for every |L| = 0..39,
  are exactly (4,4), (5,5), (6,6), (6,7) up to l ↔ r; (b) the branch and bound of Section 4, Step 2, for every
  class A of value ≤ 39 − d; (c) for every |L| = 0..39 there is no multiset of 11 admissible types, other than the
  four, with Σl = 4|L| and Σr = 4(39 − |L|).
* **C4 (Theorem 2).** `part22.run` with `dlx_cover.c`: the 140096 root neighbourhoods and their 153 orbits under
  the 1536-element stabiliser (each group element checked to preserve the frame); exact cover search from each
  orbit representative (all completions, 4 in total); each completion checked to be a covering of the stated
  kind; blocking sets counted over all 2^22 paintings (16 each). Also the uniqueness remark.
* **C5, C6 (Theorems 3, 4).** `cells.verify_cell` with `enum_stars.c` and the stored star laws (`data/stars`):
  the feasible |L|, the admissible low types, the classes A of value ≤ N − d, the enumeration of all labelled B
  (re-checked in Python by direct counting of bad_k for every survivor and of the cover condition), and for every
  survivor a stored law that is valid for (A, B) and has exact value > N − d. The stored star laws are attached to
  labelled stars, so no isomorphism argument is involved in the check.

Pruning in `enum_stars.c`: a partial system is abandoned if it cannot cover U with the remaining triples (each
triple covers at most 3 new points) or if, for some k with need_k > 0, the current number of bad k-sets plus the
sum of the m largest single-triple contributions among the remaining candidates (m = number of triples still to be
chosen) is below need_k. Both are valid upper bounds, so no surviving system is lost.

## 10. What is and is not proved

Proved here (computer-assisted where stated, with every computational step re-checked by the verifier):

* Theorem 1 (any jam on at most 11 colours has total ≥ 40). Computer input: the tables g_10(t), t ≤ 6, and the
  branch and bound of Section 4; the parity step is by hand.
* Theorem 2. The 20- and 21-colour statements are pure counting. The 22-colour statement uses the hand
  structure (Lemmas 5.1, 5.2) and the exhaustive exact-cover enumeration of Section 5.
* Theorem 3 (12 colours, total ≥ 36) and Theorem 4 (13 colours, total ≥ 35).
* Corollary 5, as stated.

Not proved here:

* Theorem 4 is stated with 35, not 36. Excluding total 35 on 13 colours requires killing the low types
  {4,4}, {4,5}, {4,6} and {5,5} on 12 points by the same method; this involves several million labelled stars,
  and no checked certificate for it is included.
* Nothing is claimed for palettes 14 to 19 (or 20, 21 at totals above their covering numbers), so n(4) ≥ 34 does
  not follow. The earlier note [N33] gives n(4) ≥ 33.
* The theorems for 12, 13, 20, 21 and 22 colours concern pair-covering jams; by the palette law this is what is
  needed for Corollary 5, but they say nothing directly about jams whose palette is not minimal.
* Uniqueness of the (22, 4, 2) covering with 39 blocks is checked but not used.

## Appendix A. The completion of Section 5

Colours 0..11 = P (cell (i, j) of the grid, i ≠ j, in the order (0,1), (0,2), (0,3), (1,0), (1,2), (1,3), (2,0),
(2,1), (2,3), (3,0), (3,1), (3,2)), 12..19 = Q, 20 = a, 21 = b. The 39 lists:

{1,5,7,9}, {2,4,6,10}, {0,3,8,11}, {0,4,12,14}, {7,11,13,14}, {8,9,12,15}, {2,3,13,15}, {6,11,12,16},
{0,5,13,16}, {2,9,14,16}, {1,10,15,16}, {1,3,12,17}, {8,10,13,17}, {5,6,14,17}, {4,7,15,17}, {5,10,12,18},
{4,9,13,18}, {1,8,14,18}, {0,6,15,18}, {3,7,16,18}, {2,11,17,18}, {2,7,12,19}, {1,6,13,19}, {3,10,14,19},
{5,11,15,19}, {4,8,16,19}, {0,9,17,19}, {0,1,2,20}, {3,4,5,20}, {6,7,8,20}, {9,10,11,20}, {2,5,8,21},
{3,6,9,21}, {0,7,10,21}, {1,4,11,21}, {12,13,20,21}, {14,15,20,21}, {16,17,20,21}, {18,19,20,21}.

A blocking set: T = {0, 2, 4, 5, 7, 8, 9, 10, 12, 13, 20}. It meets each of the 39 lists in 1 to 3 colours (this
can be checked by hand).

## References

[ERT] P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Proc. West Coast Conference on Combinatorics,
Graph Theory and Computing (Arcata, 1979), Congressus Numerantium 26 (1980), 125–157.

[GS] D. M. Gordon, D. R. Stinson, *Coverings*, in: C. J. Colbourn, J. H. Dinitz (eds.), Handbook of Combinatorial
Designs, 2nd ed., Chapman & Hall/CRC, 2007.

[HMT] D. Hanson, G. MacGillivray, B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996),
183–192.

[LJCR] D. M. Gordon, *La Jolla Covering Repository*, https://ljcr.dmgordon.org (tables of covering numbers
C(v, k, t)).

[Mi] W. H. Mills, *On the covering of pairs by quadruples I*, J. Combin. Theory Ser. A 13 (1972), 55–78;
*II*, J. Combin. Theory Ser. A 15 (1973), 138–166.

[N33] N. Kadalge, *Every bipartite graph on at most 32 vertices is 4-choosable: n(4) ≥ 33*, with certificates
Zenodo, 2026, https://doi.org/10.5281/zenodo.25176576
(the earlier note; its Lemmas 2.1–2.3 and 3.2 are used here).

[Sch] J. Schönheim, *On coverings*, Pacific J. Math. 14 (1964), 1405–1411.
