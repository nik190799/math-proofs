# Every bipartite graph on at most 32 vertices is 4-choosable: n(4) ≥ 33

## 1. Statement

A graph G is *k-choosable* if for every assignment of a list of k colours to each vertex there is a proper
colouring in which every vertex receives a colour from its list. Let n(k) be the least number of vertices of a
bipartite graph that is not k-choosable (Erdős problem 629). It is known that n(2) = 6, n(3) = 14 and
n(4) ≤ 40 [ERT, HMT], and n(4) ≥ 32 [N32].

**Theorem.** n(4) ≥ 33. Equivalently: every bipartite graph with at most 32 vertices is 4-choosable.

The proof is computer-assisted and has the same architecture as [N32]. Sections 2–5 are by hand. They reduce the
theorem to a finite list of *cells*. Each cell is closed by explicit probability laws on 2-colourings, and the
defining inequalities of these laws are verified in exact integer arithmetic (Section 13). The laws and the
verifier are in `certificates-n4-33/`. The only external input is the theorem of [N32] (no jam of total at most 31),
which is used once, in Section 3.

## 2. Jams and the first moment

**Definitions** (as in [N32]). A *list* is a 4-element set of colours. A *pair of families* (L, R) consists of a
finite set L of lists (the *left* lists) and a finite set R of lists (the *right* lists); the same 4-set may occur
in both. Its *total* is N = |L| + |R|; its *palette* is the union of all its lists. A *painting* is a set T of
colours (the *red* colours; the others are *blue*). Under T a left list *fails* if it is disjoint from T and a right
list *fails* if it is contained in T. (L, R) is a *jam* if every painting has a failing list; a painting with no
failing list is *good*.

**Lemma 2.1 (reduction; [N32, Lemma 2.1]).** If a bipartite graph on v vertices is not 4-choosable, there is a jam
of total at most v. Hence **it suffices to show that there is no jam of total at most 32.**

*Proof.* Let G have parts X, Y and lists of size 4 with no proper list colouring. Let L (R) be the set of lists
used on X (Y); |L| + |R| ≤ v. If T were good, colour each vertex of X by a red colour of its list and each vertex of
Y by a blue colour of its list; this is a proper list colouring. ∎

**Lemma 2.2 (side exchange).** If (L, R) is a jam, so is (R, L), with the same total and palette.
*Proof.* A list misses T iff it lies in the complement of T. ∎

**Lemma 2.3 (first moment).** Let D be a probability distribution on paintings. If the failure probabilities of all
lists sum to less than 1, then (L, R) is not a jam. In particular this holds if a set H of lists never fails on the
support of D and the failure probabilities of the other lists sum to less than 1. ∎

**Lemma 2.4 (sided first moment).** In Lemma 2.3, a left list fails only by missing T and a right list only by lying
inside T. So if L_o left lists and R_o right lists are not protected and each is a 4-set inside a set U of colours,
the expected number of failures among them is at most L_o·p_out + R_o·p_in, where
p_out = max over 4-sets S ⊆ U of Pr[S ∩ T = ∅] and p_in = max over 4-sets S ⊆ U of Pr[S ⊆ T]. ∎

Write p = max(p_out, p_in); then L_o·p_out + R_o·p_in ≤ (L_o + R_o)·p, which is the unsided bound used in [N32].

## 3. The minimal jam

Suppose, for a contradiction, that a jam of total at most 32 exists, and among all such jams fix one, (L, R),
**whose palette is as small as possible**. Let n be its palette size.

**Lemma 3.1 (total).** N = |L| + |R| = 32.
*Proof.* By [N32] there is no jam of total at most 31. ∎

**Lemma 3.2 (palette law; [HMT, Lemma 1], [N32, Lemma 3.1]).** Every two colours of the palette lie together in
some list.
*Proof.* If u ≠ v lie in no common list, replace v by u everywhere. Lists keep 4 colours; equal lists on one side
are identified, so the total does not increase. The result is a jam (a good painting T′ of it gives the good
painting T′ ∪ {v : u ∈ T′} of (L, R)) of total at most 32 on n − 1 colours, contradicting minimality. ∎

**Degrees.** For a colour c let d(c) be the number of lists through c (a list of L and a list of R counted
separately), l(c) and r(c) the numbers of left and right lists through c (d = l + r). The *star* of c is the set of
lists through c; their *tails* are the lists minus c (triples). The *type* of c is (d; l, r). For colours x ≠ y let
m(x, y) = m_L + m_R ≥ 1 be the number of lists (left plus right) containing both.

**Lemma 3.3 (degrees).** (i) Σ_c d(c) = 4N = 128. (ii) For every colour c the tails at c cover the other n − 1
colours, so 3d(c) ≥ n − 1. (iii) The *excess* of c, 3d(c) − (n − 1) = Σ_{u ≠ c} (mult_c(u) − 1), where mult_c(u) is
the number of lists through c containing u; in particular m(c, u) = mult_c(u) ≤ 1 + excess.
(iv) d(c) ≤ 32, and l(c) ≤ |L|, r(c) ≤ |R|.
*Proof.* (i) Lemma 3.1. (ii) Lemma 3.2. (iii) counts the 3d(c) places of the tails. (iv) L and R are sets. ∎

## 4. The palette range is 13..19

**Lemma 4.1 ([HMT, Theorem 1], [N32, Lemma 3.3]).** A jam whose palette has at most 12 colours has total at least 33.
*Proof.* Let P ⊇ palette with |P| = 12 and T a uniform 6-subset of P. A list misses T with probability
C(8,6)/C(12,6) = 1/33 and lies inside T with probability C(8,2)/C(12,6) = 1/33. A jam needs N/33 ≥ 1. ∎

**Lemma 4.2.** n ≤ 19.
*Proof.* For n ≥ 21, Lemma 3.2 needs 6N ≥ C(n, 2) ≥ 210 > 192. For n = 20, Lemma 3.3(ii) gives 3d ≥ 19, so every
degree is at least 7 and Σd ≥ 140 > 128, contradicting Lemma 3.3(i). ∎

So **13 ≤ n ≤ 19**. Sections 6–12 exclude these seven values.

## 5. Tools

Throughout, the *chosen* colours are one or two colours x (and y); U is the palette minus the chosen colours and
Z = T ∩ U. All laws have integer weights, so every probability is an explicit rational number.

### 5.1 Conditions, padding and complementation

A painting protects the lists through the chosen colours in one of two ways. Either a list is *safe*, because it
contains a chosen colour whose colour makes it unable to fail on its side (a left list containing a red colour, a
right list containing a blue colour), or it imposes a *condition* on Z:
a left list c + A with c blue imposes "Z meets A" (a *hit* or *meet* condition), and a right list c + B with c red
imposes "B ⊄ Z" (a *not-inside*, or *nc*, condition). A *system* is a family of such conditions on U; a law for a
system is a distribution on sets Z satisfying all of them.

* **Padding.** A law for a system S is a law for every subsystem of S. So a system may be enlarged by further
  conditions (for instance further triples, distinct from the others of their family) before a law is chosen.
* **Complementation.** Replacing Z by U ∖ Z turns hit conditions into nc conditions and conversely, exchanges
  p_out and p_in (and L_o and R_o in Lemma 2.4), and leaves p unchanged.
* **Monotonicity.** A law certified with L_o′ ≥ L_o, R_o′ ≥ R_o (or N_out′ ≥ N_out) certifies the smaller numbers.

These are the only reductions used. **A list through a chosen colour is never dropped and then counted as an
outside list:** every list through a chosen colour is either safe, a condition, or counted at an explicit bound
on its own failure probability (Section 5.4).

### 5.2 One star ([N32, Section 4.1])

Let x have a left lists x + A_1, …, x + A_a and d − a right lists x + B_j (by Lemma 2.2 one may assume a ≤ d − a);
|U| = n − 1, and the A_i are distinct (L is a set). The N − d = 32 − d lists not through x are 4-subsets of U.

**Lemma 5.1 (x blue).** If x ∉ T and Z meets every A_i, no list through x fails.
**Lemma 5.2 (x-bit).** Call (b, Z) valid if b = 0 and Z meets every A_i, or b = 1 and Z contains no B_j; with
T = Z ∪ {x} if b = 1, no list through x fails.
**Lemma 5.3 (one-star certificate).** If a law on valid pairs has (32 − d)·p < 1, then (L, R) is not a jam.

*Proofs.* As in [N32]: for b = 1 the left lists contain red x; a right list x + B_j fails iff B_j ⊆ Z. Lemma 5.3 is
Lemma 2.3 with p as an upper bound for each outside list. ∎

For a system of a distinct triples let P_a(m) be the largest value p, over the classes of a distinct triples in an
m-set, of the x-blue law given for that class. Then (32 − d)·P_a(n − 1) < 1 excludes every colour of degree d whose
smaller side has a lists (Lemma 2.2 applied to that colour); x need not have least degree.

### 5.3 Two stars ([N32, Section 4.2])

For chosen x, y and a family H of sets (the core): if every painting of the support meets every member of H and
contains none, and this protects every list through x or y, then N_out·p < 1 excludes the jam, where N_out is the
number of lists through neither x nor y, which is 32 − d(x) − d(y) + m(x, y). In the *free-bit* form, Z is valid if
*some* choice of colours of x and y protects all lists through x and y; in the *fixed-bit* form the colours of x and
y are fixed in advance and the lists through x or y give safe lists and conditions as in Section 5.1.

### 5.4 Extension laws (one star, lists counted at triple bounds)

Let x have type (d; l, r) with left tails A_1..A_l (distinct) and right tails B_1..B_r (distinct). Choose a *base*:
k_L of the left tails and k_R of the right tails. A *group law* on the base (points of U with the same set of base
tails through them form a group) is a list of rows (b; s; w): with probability w/D, x is red iff b = 1, and Z is the
union of independent uniform s_i-subsets of the groups. Define

* m3 = max over triples t ⊆ U of Pr[b = 0 and t ∩ Z = ∅],  c3 = max over triples t ⊆ U of Pr[b = 1 and t ⊆ Z].

**Lemma 5.4 (extension law).** Suppose every row with b = 0 meets every base left tail and every row with b = 1
contains no base right tail. Then the expected number of failing lists is at most

  E = L_o·p_out + R_o·p_in + (l − k_L)·m3 + (r − k_R)·c3,

with L_o = |L| − l and R_o = |R| − r. If E < 1 the pair is not a jam. In the unsided form (used at n = 15, with
k_R = 0, a = l ≤ r) the bound is E = (32 − d)·p + (a − k)·m3 + (d − a)·c3.

*Proof.* Under b = 0, the right lists through x contain blue x and are safe, the base left lists are met, and a
non-base left list x + A fails iff A ∩ Z = ∅, with probability at most m3 jointly with b = 0. Under b = 1 the left
lists through x are safe, base right lists are not inside Z, and a non-base right list fails with probability at
most c3 jointly with b = 1. Outside lists are bounded by Lemma 2.4. Apply Lemma 2.3 with no protected set. ∎

**Lemma 5.5 (mixed law).** In Lemma 5.4 the hard base constraints may be replaced by exact costs: for any group law
on the base,

  E = L_o·p_out + R_o·p_in + Σ_{base A_j} Pr[b = 0, A_j ∩ Z = ∅] + Σ_{base B_j} Pr[b = 1, B_j ⊆ Z]
      + (l − k_L)·m3 + (r − k_R)·c3,

and E < 1 excludes the jam. *Proof.* Each list through x is counted once at an exact upper bound of its failure
probability. ∎

**Lemma 5.6 (structure-free law).** With k_L = k_R = 0 and Z a uniform j-subset of U with probability λ_{b,j}, all
quantities of Lemma 5.4 are explicit: for |U| = u,
Pr[S ⊆ Z] = C(u−4, j−4)/C(u, j), Pr[S ∩ Z = ∅] = C(u−4, j)/C(u, j) for 4-sets, and
Pr[t ∩ Z = ∅] = C(u−3, j)/C(u, j), Pr[t ⊆ Z] = C(u−3, j−3)/C(u, j) for triples. ∎

### 5.5 Censuses

All censuses are of systems of triples (and pairs) on a fixed point set, up to renaming points and permuting the
members of each family (and, where stated, exchanging two families). A system is recorded as the multiset of its
point *types* (the set of members through a point). Censuses are regenerated by the verifier; completeness is
checked either by Burnside's lemma, by complete enumeration, or by the labelled count
Σ_classes |orbit| · (placements of the class on the point set) = Π_families (C(u, 3))_(family size)
(falling factorials), together with pairwise non-isomorphism of the classes.

## 6. n = 13

Let x be a colour of least degree d. Since 3d ≥ 12 and 13·10 > 128, 4 ≤ d ≤ 9; by Lemma 2.2, a ≤ ⌊d/2⌋ ≤ 4; |U| = 12.
The 83 x-blue group laws of [N32] (1, 1, 3, 12, 66 classes of a = 0..4 distinct triples) give

 P_0 = 1/33, P_1 = 1040749/31500000, P_2 = 21241381/600000000, P_3 = 1109603/30000000, P_4 = 402299/10000000,

and (32 − d)·P_a < 1 for all 4 ≤ d ≤ 9, a ≤ ⌊d/2⌋. The largest value is 28·P_2 = 148689667/150000000 = 0.991264 at
(d, a) = (4, 2). By Lemma 5.3, n ≠ 13.

## 7. n = 14

Let x have least degree d: 3d ≥ 13 and 14·10 > 128 give 5 ≤ d ≤ 9; a ≤ ⌊d/2⌋; |U| = 13. x-blue values (83 laws of
[N32]): P_0 = 5/143, P_1 = 1840987/50000000, P_2 = 77111/2000000, P_3 = 397819/10000000, P_4 = 1501193/35000000.

| (d, a) | lemma | classes | worst (32 − d)·p |
|---|---|---|---|
| (5, 0), (5, 1) | 5.1 | 1, 1 | 27·P_1 = 0.994133 |
| (5, 2) | 5.2 | 14 (5 tails covering 13 points, mod S_2 × S_3) | 27·882779/25000000 = 0.953401 |
| (6, 0), (6, 1) | 5.1 | 1, 1 | 26·P_1 = 0.957313 |
| (6, 2) | 5.2 | 839 (6 tails covering 13 points, mod S_2 × S_4) | 26·3556624/99999999 = 0.924722 |
| (6, 3) | 5.2 | 1047 (mod S_3 × S_3) | 26·3570007/99999995 = 0.928202 |
| (7, a ≤ 3) | 5.1 | 1, 1, 3, 12 | 25·P_3 = 0.994548 |
| (8, a ≤ 3) | 5.1 | 1, 1, 3, 12 | 24·P_3 = 0.954766 |
| (8, 4) | 5.1 + Lemma 7.1 | 66 | 24p = 0.998952 for the 65 classes other than K4 |
| (9, a ≤ 4) | 5.1 | 1, 1, 3, 12, 66 | 23·P_4 = 0.986498 |

The censuses for Lemma 5.2 consist of all multisets of 13 non-empty types on d tails in which every tail occurs
three times (repeated tails allowed, a harmless superset), modulo S_a × S_{d−a}; they are counted by Burnside's lemma.

**Lemma 7.1 (the cell (8, 4) is empty).** Among the 66 classes of four distinct triples, exactly one has 24p ≥ 1:
the class K4 in which 6 points each lie in exactly two of the four triples (24p = 1.029389). If x has least degree
8 and a = 4, and its left tails are not K4, the x-blue law gives 24p ≤ 0.998952 < 1. Otherwise apply Lemma 2.2 to the
jam: in (R, L) the colour x again has least degree 8 and 4 left lists, whose tails are the original right tails,
which are distinct because R is a set. So they must also form K4. Then the 8 tails of x cover at most 6 + 6 = 12 < 13
colours, contradicting Lemma 3.3(ii). ∎

All cells are closed, so n ≠ 14.

## 8. n = 15

Here |U| = 14 and every degree is at least 5 (3d ≥ 14). Lemma 5.3 is applied to *any* colour c (not only one of
least degree); a always denotes the smaller side of c. Write *c is killed* if some certificate excludes every jam
containing c with its type.

**x-blue values at 14 points** (a = 0..4: 83 laws of [N32]; a = 5: 444 laws; a = 6: 4262 laws):
P_0 = 5/143, P_1 = 4112023/110000000, P_2 = 787059/20000000, P_3 = 63303/1562500, P_4 = 4320969/100000000,
P_5 = 10581850/233333331 = 0.0453508, P_6 = 348768939/7000000028 = 0.0498241.
The classes of k distinct triples in a 14-set number 1, 1, 3, 12, 66, 444, 4262 for k = 0..6. (For k ≤ 5 they are
enumerated directly. For k = 6 they are obtained by adding a sixth distinct triple in all ways to each 5-class;
this is complete because deleting a triple from a 6-system leaves a 5-system.)

**x-bit laws (Lemma 5.2)** with censuses of d tails covering 14 points modulo S_a × S_{d−a} (Burnside):
(5, 1): 2 classes, 27p = 0.947446; (5, 2): 3 classes, 0.953077; (6, 2): 243 classes, 26p = 0.931692;
(6, 3): 295 classes, 0.939570.

**Lemma 8.1 (low degrees).** Every colour of degree 5, 6, 9, 10 or 11 is killed, and so is every colour of
degree 7 with a ≤ 2 and of degree 8 with a ≤ 3.
*Proof.* (5, 0): 27·P_0 = 0.944056; (5, 1), (5, 2), (6, 2), (6, 3): the x-bit laws above; (6, a ≤ 1): 26·P_1 =
0.971933; (7, a ≤ 2): 25·P_2 = 0.983824; (8, a ≤ 3): 24·P_3 = 0.972334; (9, a ≤ 4): 23·P_4 = 0.993823;
(10, a ≤ 5): 22·P_5 = 0.997717; (11, a ≤ 5): 21·P_5 = 0.952367. ∎

So in a jam every colour has degree at least 7, and hence every degree is at most 128 − 14·7 = 30.

**Lemma 8.2 (high degrees).** Every colour of degree 12 ≤ d ≤ 30 is killed.
*Proof.* If a ≤ 6: (32 − d)·P_a ≤ 20·P_6 = 0.996483 (the values P_a increase with a). If a ≥ 7 (so d ≥ 14): the
structure-free law (Lemma 5.6, with λ given to denominator 10^9) gives E < 1 for every (d, a) with 14 ≤ d ≤ 30,
7 ≤ a ≤ ⌊d/2⌋ except the 16 cells (14..19, 7), (16..20, 8), (18..20, 9), (20, 10), (21, 10). For these, Lemma 5.4 is
used with a base of k = 6 left tails (a ≤ 9; 4262 base classes) or k = 5 left tails (a = 10; 444 classes): for every
base class there is a law with E = (32 − d)·p + (a − k)·m3 + (d − a)·c3 < 1. The worst values per cell are

| cell | worst E | cell | worst E | cell | worst E | cell | worst E |
|---|---|---|---|---|---|---|---|
| (14,7) | 0.968260 | (17,7) | 0.876309 | (18,9) | 0.994868 | (20,8) | 0.850729 |
| (15,7) | 0.934445 | (17,8) | 0.935959 | (19,7) | 0.801511 | (20,9) | 0.904997 |
| (16,7) | 0.905377 | (18,7) | 0.847241 | (19,8) | 0.879797 | (20,10) | 0.931662 |
| (16,8) | 0.967919 | (18,8) | 0.908865 | (19,9) | 0.949858 | (21,10) | 0.887771 |

The structure-free law closes the other 65 cells with a ≥ 7 (worst E = 0.989011). ∎

**Conclusion for n = 15.** By Lemmas 8.1 and 8.2 every colour of a jam has degree 7 or 8, so Σd ≤ 15·8 = 120 < 128,
contradicting Lemma 3.3(i). So n ≠ 15.

## 9. n = 16

Here every degree is at least 5 (3d ≥ 15). By Lemma 2.2 we may assume |L| = 16 + e ≥ |R| = 16 − e, e ≥ 0. A colour of
type (d; l, r) has L_o = 16 + e − l outside left lists and R_o = 16 − e − r outside right lists (one star).

### 9.1 At most one colour of degree 5

If x, y both have degree 5, their tails partition the other 15 colours (Lemma 3.3(iii), excess 0), so exactly one
list contains both. The core is the 9 lists through x or y, N_out = 23, U has 14 colours, and up to renaming the core
is given by the 4×4 matrix |A_i ∩ B_j| of the other tails (line sums 3; 2008 matrices, 12 classes under row and
column permutations and transposition). The 12 two-star class laws of [N32, Section 8] give 23p ≤
23·338287417/7875000000 = 0.988014. So **at most one colour has degree 5.**

### 9.2 One-star sided tables (x blue)

Paint x blue (Lemma 5.1) with its l ≤ 5 left tails as hit conditions; Lemma 2.4 bounds the outside lists by
L_o·p_out + R_o·p_in. For k = 0..5 and splits (L_o, R_o) a law is given for each class of k distinct triples on 15
points (1, 1, 3, 12, 66, 445 classes); the certified splits are a frontier of 25, 17, 16, 14, 12, 2 splits for
k = 0..5, with worst values 0.974359, 0.995091, 0.991473, 0.986888, 0.988502, 0.986041. By monotonicity a type
(d; l, r) is *closed by a table* if l ≤ 5 and (l; L_o, R_o) lies below a certified split, or r ≤ 5 and
(r; R_o, L_o) does (Lemma 2.2 applied to x).

### 9.3 Extension cells

For each e and each type not closed by a table that is needed below, a *cell* is certified by Lemma 5.4
(sided, possibly after side exchange of x): a base of k_L left tails (k_L = 0..5, k_R = 0) and, for every class of the
base census, a law with E < 1. There are 1039 cells: 904 with k_L = 0 (structure-free group law), 28, 36, 36, 25 with
k_L = 1, 2, 3, 4 and 10 with k_L = 5 (445 classes each). The worst value over all cells is E = 0.998023. The ten
k_L = 5 cells are (e; type) = (0; 12;6,6), (0; 14;7,7), (0; 16;8,8), (1; 12;6,6), (1; 13;7,6), (1; 15;8,7),
(2; 11;6,5), (2; 13;7,6), (3; 9;5,4), (3; 14;8,6), with worst E between 0.949 and 0.984.

### 9.4 Profiles

Call a type *open* at e if it is closed neither by a table nor by a cell. A *profile* is a multiset of 16 open types
(5 ≤ d ≤ 32, l ≤ 16 + e, r ≤ 16 − e) with Σd = 128, Σl = 4(16 + e) and at most one type of degree 5. A jam gives a
profile. The verifier enumerates the types that occur in some profile:

* e = 0: only (8; 4, 4); the only profile is 16 × (8; 4, 4).
* e = 1: the types occurring are (5; l, 5 − l) for l = 1..5, (6; 2..5, ·), (7; 3..5, ·), (8; 4, 4), (8; 5, 3) and
  (9; 5, 4). Every profile without (9; 5, 4) is 12 × (8; 4, 4) + 4 × (8; 5, 3).
* e ≥ 2: no profile.

So it remains to exclude (A) e = 0, all colours (8; 4, 4); (B) e = 1, twelve colours (8; 4, 4) and four (8; 5, 3);
(C) e = 1 with a colour of type (9; 5, 4).

### 9.5 Type (9; 5, 4) at e = 1

Here L_o = 12, R_o = 11, U has 15 colours, x has left tails A_1..A_5 and right tails B_1..B_4. A *level-k system* is
B_1..B_4 together with k of the left tails (a multiset of point types, up to S_k × S_4). Lemma 5.5 is used with the
base consisting of the four right tails and the k left tails of the system (so there is no c3 term).

Let C_1 be the census of one triple and four distinct triples on 15 points (1791 classes) and B_k ⊆ C_k the systems
for which no law with E < 1 is given. Let C_{k+1} be the set of systems obtained from a member of B_k by adding one
left tail distinct from its left tails, all of whose k-element restrictions (delete one left tail) lie in B_k.

**Lemma 9.1 (pruned base tree).** If x of type (9; 5, 4) lies in a jam, then for every k ≤ 5 every system formed by
B_1..B_4 and k of its left tails lies in B_k.
*Proof.* Induction on k. A level-1 system lies in C_1; if it were certified, Lemma 5.5 would exclude the jam. For
k + 1: all k-restrictions lie in B_k by induction, and the system extends one of them, so it lies in C_{k+1}; it is
not certified, so it lies in B_{k+1}. ∎

The verifier finds: level 1, 1791 systems, 1647 certified (worst E = 0.999811), 144 not; level 2, 4717 systems, all
certified (worst E = 0.994157). So B_2 = ∅, and by Lemma 9.1 no jam contains a colour of type (9; 5, 4).

### 9.6 Cases (A) and (B): two stars with fixed bits

**Lemma 9.2 (two-star fixed-bit lemma, sided).** Paint x blue and z red; U = palette ∖ {x, z} (14 colours). Common
lists are safe (each contains blue x and red z). The left lists of x not containing z give a = l_x − c_L hit
triples (distinct), the right lists of z not containing x give b = r_z − c_R nc triples (distinct), where c_L, c_R
are the numbers of common left and right lists. All other lists through x or z are safe. The outside lists are
L_o = |L| − (l_x + l_z − c_L) left and R_o = |R| − (r_x + r_z − c_R) right lists. ∎

A *setup* (a, b, L_o, R_o) is certified by a law for every class of systems of a distinct and b distinct triples on
14 points (triples of different families may coincide) with L_o·p_out + R_o·p_in < 1. Certified kinds:

| kind | classes | worst | kind | classes | worst |
|---|---|---|---|---|---|
| 0M0N@(12,12) | 1 | 0.839161 | 1M3N@(11,9) | 180 | 0.871102 |
| 0M1N@(12,11) | 1 | 0.855437 | 0M4N@(12,8) | 66 | 0.862879 |
| 0M2N@(12,10) | 3 | 0.864081 | 2M2N@(10,10) | 260 | 0.933333 |
| 1M1N@(11,11) | 4 | 0.888889 | 1M4N@(11,8) | 1790 | 0.900508 |
| 0M3N@(12,9) | 12 | 0.850737 | 2M3N@(10,9) | 3380 | 0.904175 |
| 1M2N@(11,10) | 23 | 0.884568 | **K1 = 3M3N@(9,9)** | 36213 (mod S_3 × S_3 and swap) | 0.956045 |
| | | | **K2 = 2M4N@(10,8)** | 54063 | 0.952565 |

(In K1 the swap of the two families is complementation of Z, which exchanges p_in and p_out; since L_o = R_o one law
per swap orbit suffices.) A setup is covered if, after possibly complementing (a, b, L_o, R_o) → (b, a, R_o, L_o), it
is componentwise at most a certified kind (padding and monotonicity).

*(A) e = 0, all colours (8; 4, 4).* Σ_{x≠y} m(x, y) = 6·32 = 192 > 120 = C(16, 2), so some pair has m ≥ 2. Its setup is
(4 − c_L, 4 − c_R, 8 + c_L, 8 + c_R) with c_L + c_R = m ≥ 2. All 22 such setups are covered; the ones needing K1 or K2
are (3, 3, 9, 9), (2, 4, 10, 8) and (4, 2, 8, 10).

*(B) e = 1.* Take x of type (8; 4, 4) (blue) and z of type (8; 5, 3) (red), any pair (m ≥ 1 by Lemma 3.2). The setup is
(4 − c_L, 3 − c_R, 8 + c_L, 8 + c_R). All 19 setups are covered: (1, 0) gives (3, 3, 9, 8) ≤ K1 and (0, 1) gives
(4, 2, 8, 9), whose complement (2, 4, 9, 8) ≤ K2.

With Sections 9.1–9.6, n ≠ 16.

## 10. n = 17

Every degree is at least 6 (3d ≥ 16). Σd = 128 = 17·8 − 8, so with k_d the number of colours of degree d,
2k_6 + k_7 = 8 + Σ_{d≥9}(d − 8) ≥ 8; in particular there are at least 4 *low* colours (degree 6 or 7). A degree-6
colour has excess 2, so its tails are distinct and m(x, ·) ≤ 3 for it. For a pair x ≠ y,
N_out = 32 − d_x − d_y + m and |U| = 15.

### 10.1 Lemma M* (opposite sides)

**Lemma 10.1 (M*).** If x ≠ y, d_x + d_y ≥ 13, l_x ≤ 3 and r_y ≤ 3, then (L, R) is not a jam.
*Proof.* Paint x blue and y red. Safe: right lists through x, left lists through y, and the common lists. Conditions:
h = l_x − m_L hit triples (distinct) and nc = r_y − m_R nc triples (distinct), so h, nc ≤ 3, h + nc ≤ 6 − m, m ≤ 6, and
N_out ≤ 19 + m. By padding and complementation it suffices to have, for every class of the following kinds (h hit,
nc nc triples on 15 points; triples of different families may coincide), a law with N_out·p < 1:

| m | kinds | N_out | classes | worst N_out·p |
|---|---|---|---|---|
| 1 | (2,3) | 20 | 3381 | 0.983717 |
| 2 | (2,2), (1,3) | 21 | 260, 180 | 0.986364, 0.957963 |
| 3 | (1,2), (0,3) | 22 | 23, 12 | 0.953650, 0.936188 |
| 4 | (1,1), (0,2) | 23 | 4, 3 | 0.958333, 0.945225 |
| 5 | (0,1) | 24 | 1 | 0.954184 |
| 6 | (0,0) | 25 | 1 | 0.961538 |

Lemma 2.3 applies. ∎

**Lemma 10.2 (H*).** If x ≠ y, l_x, l_y ≤ 3 and no left list contains both, paint both blue: the right lists are safe
and the conditions are k = l_x + l_y hit triples (distinct within each family). The pair is excluded if
(k ≤ 3, N_out ≤ 23), (k = 4, N_out ≤ 22), (k = 5, N_out ≤ 21) or (k = 6, N_out ≤ 19). Certified meet tables: k = 4: 66
classes, 22p ≤ 0.994166; k = 5: 445 classes, 21p ≤ 0.980479; k = 6: 4273 classes, 19p ≤ 0.979908; k ≤ 3: the (0, 3)
law at 23 gives 23p = 0.978742. ∎

### 10.2 The dichotomy

Let A_L = {c : l_c ≤ 3} and A_R = {c : r_c ≤ 3}; every low colour lies in A_L ∪ A_R. By Lemma 10.1 a jam survives
only if every pair x ∈ A_L, y ∈ A_R, x ≠ y has d_x = d_y = 6. Suppose A_L, A_R ≠ ∅ and some u ∈ A_L has d_u ≥ 7.
Then A_R ⊆ {u}, so A_R = {u}; then every x ∈ A_L ∖ {u} has d_x + d_u ≥ 13, so A_L = {u}, contradicting the existence
of 4 low colours. The case u ∈ A_R is symmetric. Hence one of the following holds:

* **(α)** one of A_L, A_R is empty; by Lemma 2.2, A_R = ∅: every colour has r_c ≥ 4;
* **(γ)** A_L, A_R ≠ ∅ and both consist of degree-6 colours: k_7 = 0, k_6 ≥ 4, and every colour of degree ≥ 8 has both
  sides at least 4.

### 10.3 Case (γ)

Since A_L ∪ A_R contains the at least 4 degree-6 colours, there are x ∈ A_L, y ∈ A_R with x ≠ y, both of degree 6.
Paint x blue and y red as in Lemma 10.1: N_out = 20 + m with 1 ≤ m ≤ 3, h = l_x − m_L, nc = r_y − m_R.

* *l_x ≤ 2 or r_y ≤ 2.* Then h + nc ≤ 5 − m, and padding lands in the kinds (1,3), (2,2) at 21 (m = 1), (0,3), (1,2) at
  22 (m = 2), (0,2), (1,1) at 23 (m = 3) of Lemma 10.1.
* *l_x = r_y = 3.* The x-tails restricted to U have excess (2 − (m − 1)) = 3 − m (Lemma 3.3(iii): y has
  multiplicity m in the star of x), and so does every subfamily; the same holds for y. So each family of conditions
  has excess at most 3 − m (excess of a family = Σ over points of (number of members through it − 1)⁺).
  * m = 1, (m_L, m_R) = (1, 0): **K1** = (2 hit, 3 nc) at 21 with excess ≤ 2 in each family; (0, 1) is K1 after
    complementation.
  * m = 2: (1, 1) gives **K2** = (2, 2) at 22, excess ≤ 1; (2, 0) gives **K3** = (1, 3) at 22, excess ≤ 1; (0, 2) is
    K3 after complementation.
  * m = 3: (1, 2) or (0, 3) at 23 (or complements).

Certified: K1: 3381 classes before and 1597 after the excess restriction; 1595 have a fixed-bit law with
21p ≤ 0.996741. K2: 260 / 130 classes, 128 certified, 22p ≤ 0.998430. K3: 180 / 26 classes, all certified,
22p ≤ 0.979584. m = 3: (1, 2) at 23: 0.996998; (0, 3) at 23: 0.978742.

**Lemma 10.3 (free x-bit for the remaining base classes).** (i) K1 with the common list on the left. The three right
lists x + E_1, x + E_2, x + E_3 of x do not contain y. Painting x red and y red is also protective if Z contains no
N-triple and no E-triple. So the valid sets are those satisfying b_1 ∨ b_2 with b_1 = (Z meets every hit triple and
contains no N-triple), b_2 = (Z contains no N-triple and no E-triple). Since the 5 tails of x not containing y lie
in U with excess at most 2, excess(H ∪ E) ≤ 2, where H is the family of hit triples. (The common pair is left out of
this count; that only relaxes the constraint and enlarges the census.) The mirror case (common list on the right)
is the same after complementing Z and freeing the y-bit, with E = the left tails of y.
(ii) K2 (one common list on each side). Painting x red as well adds the conditions D_1 ⊄ Z, D_2 ⊄ Z for the two
right lists of x not containing y, and Q ⊄ Z, where Q is the common right list minus x, y; the constraint is
excess(H ∪ D ∪ Q) ≤ 1.
*Proof.* Under b_2 every left list through x or y contains a red chosen colour; the right lists through x or y fail
only if their tail (an E-, D-, N-set or Q) lies inside Z. ∎

The two failing K1 base classes (fixed-bit values 1.021284 and 1.001602) have 27 and 45 extension classes, the two
failing K2 base classes (1.033333 and 1.002110) have 1 and 3; all extension classes are enumerated from the base
(every labelled extension, canonicalised) and each has a free-bit law, with worst values 21p = 0.897627, 0.896317 and
22p = 0.930025, 0.923936. So **no jam lies in case (γ).**

### 10.4 Case (α)

Every r_c ≥ 4, so 4|R| = Σr ≥ 68, |R| ≥ 17. Write |L| = 16 + e, |R| = 16 − e; then e ≤ −1. Also |L| ≥ 4 (otherwise one
colour from each left list forms a painting of at most 3 red colours, which contains no right list, and is good),
so −12 ≤ e ≤ −1. Moreover Σ_c (r_c − 4) = −4 − 4e, so (r_x − 4) + (r_y − 4) ≤ −4 − 4e for any two colours. Low colours
have type (6; l ≤ 2, r) or (7; l ≤ 3, r).

A *cell* is (e; type of x; type of y; m_L, m_R) for two low colours, with 1 ≤ m ≤ 3 if a degree-6 colour is involved
and m ≤ 6 otherwise, and L_o = 16 + e − l_x − l_y + m_L ≥ 0, R_o = 16 − e − r_x − r_y + m_R ≥ 0. A cell is closed by
one of:

* **B (both blue).** Right lists are safe; conditions are t = l_x + l_y − 2m_L hit triples and q = m_L hit pairs
  (the common left lists minus x, y). If q = 0, the unsided tables of Lemmas 10.1/10.2 are used. Otherwise a sided
  table B(t′, q′; L_o′, R_o′) with t′ ≥ t, q′ ≥ q, L_o′ ≥ L_o, R_o′ ≥ R_o is used (triples and pairs are padded
  separately; a pair is never replaced by a triple). Certified: B(2,1) (16 classes) at 22 splits, worst 0.991191 at
  (10, 11); B(4,1) (897 classes) at 11 splits, worst 0.996320 at (8, 11) — except at (7, 12), where exactly one class,
  F, fails (1.001255).
* **M (x blue, y red, or the reverse).** h = l_x − m_L hit, nc = r_y − m_R nc triples: the kinds of Lemma 10.1 and the
  kind (1, 4) at 20 (1791 classes, 20p = 0.992660); K3 when the red colour has degree 6 and m = 2; and the sided kind
  (1, 4) at (L_o, R_o) = (9, 12) (1791 classes, 0.963527) and its complement.

The verifier enumerates all 3368 ordered cells with −12 ≤ e ≤ −1. **Every cell closes except one:** e = −4,
x = y = (7; 3, 4), (m_L, m_R) = (1, 0), option B(4, 1) at (7, 12), failing only on the class F.

**Lemma 10.4 (A4).** No jam contains this cell.
*Proof.* (1) Every other cell at e = −4 closes, so in a surviving jam every two low colours form the open cell. Hence
every low colour has type (7; 3, 4), k_6 = 0 and k_7 ≥ 8. (2) Every pair of low colours has m = 1 with the common list
on the left. Take such a pair x, y with common left list {x, y} ∪ P, and the system of the two other left tails of x,
the two other left tails of y and the pair P. (3) If a left tail of x equals a left tail of y, pad the system with a
triple meeting no other set (there are enough free points); F has no triple disjoint from all the other sets, so the
padded system is not F and closes. (4) Otherwise the system has four distinct triples and P. Each of the k_7 − 2 ≥ 6
other low colours z lies in exactly one list of x and in exactly one list of y, both on the left (step 2). So z either
lies in P and in no triple, or lies outside P and in exactly two triples (one of x, one of y). The class F has only
2 points of these two kinds; so the system is not F, and the cell closes. ∎

So no jam lies in case (α), and n ≠ 17.

## 11. n = 18

Every degree is at least 6 (3d ≥ 17). Let k_6 be the number of degree-6 colours.

### 11.1 Case A: k_6 ≥ 2 ([N32, Section 10])

Let x, y have degree 6. The six tails at x have 18 places on 17 colours, so exactly one colour r_x lies in two
x-tails. r_x = y iff r_y = x.

*Type II (r_x = y; two common lists {x, y, u, v}, {x, y, u′, v′}).* The other four x-tails A_1..A_4 and y-tails
B_1..B_4 partition the remaining 12 colours. Core = the 10 lists through x or y; N_out = 22; U = 16 colours; the core
is given by the 4×4 matrix |A_i ∩ B_j| with line sums 3 (12 classes).

*Type I (one common list {x, y, u, v}).* With W the other 14 colours, define x-blocks P_1..P_5 (four triples and a
pair partitioning W, each inside a different tail of x, as in [N32, Section 10]) and y-blocks Q_1..Q_5. Core
H = {{x, y, u, v}} ∪ {{x} ∪ P_i} ∪ {{y} ∪ Q_j}; if T meets {x} ∪ P_i and does not contain it, it meets x + A_i and does
not contain it, so all 11 lists through x or y are protected. N_out = 21; the core is given by the 5×5 matrix
|P_i ∩ Q_j| with line sums (3, 3, 3, 3, 2) (70512 matrices, 129 classes).

*Cell laws.* The cells of U are the shared pair(s) and the non-empty P_i ∩ Q_j (A_i ∩ B_j); a law gives the same
integer mass to every Z with a given occupancy vector (|Z ∩ cell| for each cell). Validity (some colours of x, y make
every core set split by T) is checked on all 2^16 sets Z. Type I: 129 laws, worst 21p = 21·15793465107751/
332030657473208 = 0.998892 (pattern 11100 11010 10110 01110 00002). Type II: 12 laws, worst 22p = 0.944975.

### 11.2 Case B: k_6 ≤ 1

Since Σd = 128 with all degrees ≥ 7 except at most one 6, the degree multiset is one of {7^16, 8^2}, {7^17, 9},
{6, 7^14, 8^3}, {6, 7^15, 8, 9}, {6, 7^16, 10}; at most 4 colours have degree other than 7.

A degree-7 colour c has 21 tail places on 17 colours, excess 4. Its *minority side* s(c) is the side with
a_c ≤ 3 of its lists (unique, 7 being odd). *Fixed bits:* c is painted blue if s(c) = L and red if s(c) = R.

**Lemma 11.1 (fixed minority bits).** Let x, y have degree 7 and share exactly one list, {x, y, u, v}. With fixed
bits, the majority lists of x and y are safe, and so is every minority list containing the other chosen colour,
except when s(x) = s(y) and the common list lies on that side (kind *Pr*, giving the condition "Z meets {u, v}" or its
complement). Otherwise:
(i) if s(x) = s(y), the conditions are at most 3 + 3 hit triples (after complementing Z if both are red): kind **H**;
(ii) if s(x) ≠ s(y), the common list contains one blue and one red chosen colour and is safe; it is a minority list of
exactly one of x, y, so the conditions are at most 2 hit and 3 nc triples, after complementation if needed: kind
**M2**. The core is the 13 lists through x or y, N_out = 19, |U| = 16.
*Proof.* A majority list of x lies on the side where x's colour makes it safe (x blue and the list on R, or x red
and the list on L); a minority list of x not containing y is a condition (hit if left, nc if right). Complementation
swaps hit and nc and preserves p. Padding allows the full-size censuses. ∎

**Lemma 11.2.** Let x have degree 7 and let S_1(x) be the set of colours c with mult_x(c) = 1 whose x-list is on the
majority side of x. Then |S_1(x)| ≥ 13 − 3a_x ≥ 4.
*Proof.* The excess is 4, so the set K of colours with multiplicity ≥ 2 has |K| ≤ 4 and K occupies |K| + 4 ≤ 8
places. The majority side has 3(7 − a_x) places, each held by a colour of S_1(x) or of K, so
3(7 − a_x) ≤ |S_1(x)| + 8. ∎

**Lemma 11.3 (Pr can be avoided).** Some pair x, y of degree-7 colours with m(x, y) = 1 is not of kind Pr.
*Proof.* Suppose every such pair is Pr. A degree-7 colour y ∈ S_1(x) gives a pair whose common list is on the
majority side of x, which is not Pr; so S_1(x) consists of colours of degree ≠ 7, of which there are at most 4.
By Lemma 11.2 all its inequalities are equalities: a_x = 3, |K| = 4, all places of K lie on the majority side, the
multiset is {6, 7^14, 8^3}, and S_1(x) is the set of the 4 colours of degree ≠ 7. So the 9 minority places of x hold 9
distinct degree-7 colours of multiplicity 1; each forms a Pr pair with x, so that list is also a minority list of
that colour. This holds for each of the 14 degree-7 colours x. Hence every degree-7 colour has exactly 3 minority
lists, each consisting of 4 degree-7 colours and a minority list of all four. Counting incidences,
14·3 = 42 = 4·(number of such lists), which is impossible. ∎

**Certificates.** Kind M2 (2 hit + 3 nc triples on 16 points, mod S_2 × S_3): 3381 classes, worst 19p = 0.945164.
Kind H (3 + 3 hit triples, mod S_3 × S_3 and the exchange of x and y): 36262 classes, worst 19p =
19·6742326794/129953707414 = 0.985768. Completeness by the labelled count (560·559·560·559·558 and (560·559·558)^2).
So no jam has k_6 ≤ 1, and n ≠ 18.

## 12. n = 19

Every degree is at least 6 (3d ≥ 18), and 6 + 18·7 = 132 > 128, so there are two colours x, y of degree 6. Their tails
partition the other 18 colours (excess 0), so exactly one list {x, y, u, v} contains both; the other five x-tails and
y-tails are two partitions of the remaining 15 colours into triples. Core = the 11 lists through x or y, N_out = 21,
|U| = 17, given by the 5×5 matrix |A_i ∩ B_j| with line sums 3 (153040 matrices, 30 classes). The 30 class laws of
[N32, Section 11] give 21p ≤ 21·678353172139/14295937500000 = 0.996466. So n ≠ 19.

## 13. Conclusion and verification

Sections 6–12 contradict 13 ≤ n ≤ 19 (Section 4). So no jam has total at most 32, and by Lemma 2.1 every bipartite
graph on at most 32 vertices is 4-choosable. ∎

**What the computer checks.** `certificates-n4-33/verify_all.py` (see `certificates-n4-33/README.md`) runs one or more check
scripts per palette. They establish, in exact arithmetic, all the statements that Sections 6–12 take from the
computer:

1. *Censuses* are regenerated, never read: triple systems by enumeration (and, at n = 15, k = 6 by augmentation),
   star censuses by Burnside's lemma, meet matrices by enumeration, two-star and fixed-bit censuses by canonical
   extension with the labelled-count completeness check and pairwise non-isomorphism.
2. *Completeness:* every class has a law (and, where stated, exactly one).
3. *Validity:* every law has positive integer weights, and every set of positive mass satisfies its conditions
   (or the free-bit condition), checked from the definitions.
4. *Values:* p, p_out, p_in, m3, c3 and the per-tail costs are exact maxima over all 4-sets (3-sets), and every
   inequality N_out·p < 1, L_o·p_out + R_o·p_in < 1 or E < 1 is an integer or Fraction comparison. The worst laws of
   the large families are re-evaluated by an independent brute force over all sets Z.
5. *Case splits:* the n = 16 profile enumeration (Section 9.4), the n = 16 setup coverage (Section 9.6), the n = 17
   (α) cell enumeration and the data of Lemma 10.4, and the extension censuses of Lemma 10.3.

The output is `certificates-n4-33/verify_all.log`; its last line is `ALL PALETTES CERTIFIED`.

| n | cases | laws (classes) | largest value |
|---|---|---|---|
| 13 | least degree 4..9 | 83 | 0.991264 |
| 14 | least degree 5..9; (8,4) by Lemma 7.1 | 83 + 14 + 839 + 1047 | 0.998952 |
| 15 | degrees 5, 6, 9..30 killed | 83 + 2 + 3 + 243 + 295 + 444 + 4262; 65 structure-free; 16 extension cells (552 laws) | 0.997717 |
| 16 | ≤ 1 colour of degree 5; tables; 1039 cells; (9;5,4) tree; (A), (B) | 12; 1940; 7572; 1647 + 4717; 5720 + 36213 + 54063 | 0.999811 |
| 17 | M*, H*; (γ) with free bit; (α) cells + Lemma 10.4 | 3865; 4784; 1753 + 76; 10219 + 1791 + 1791 | 0.998430 |
| 18 | k_6 ≥ 2 (types I, II); k_6 ≤ 1 (kinds H, M2) | 129 + 12; 36262 + 3381 | 0.998892 |
| 19 | two colours of degree 6 | 30 | 0.996466 |

The smallest margins are at n = 16 (level-1 tree law, 0.999811), n = 18 type I (0.998892), n = 14 (8, 4) (0.998952)
and n = 17 K2 (0.998430); all are exact.

## References

[ERT] P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Proc. West Coast Conference on Combinatorics,
Graph Theory and Computing (Arcata, 1979), Congressus Numerantium 26 (1980), 125–157.

[HMT] D. Hanson, G. MacGillivray, B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996),
183–192.

[N32] *Every bipartite graph on at most 31 vertices is 4-choosable: n(4) ≥ 32*, with certificates and verifier
(companion proof, `proof-n4-32.md` in this folder; archived at doi:10.5281/zenodo.25167013; its Lemmas 2.1–4.4, its law formats and its laws for n = 13, 14, 15 (k ≤ 4), 16 (two colours of
degree 5) and 19 are reused here).
