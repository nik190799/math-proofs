# The smallest bipartite graphs that are not (3,4)-choosable have 25 vertices

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

A bipartite graph with sides X and Y is *(3,4)-choosable* if it has a proper colouring from the lists whenever every vertex of X has a list of 3 colours
and every vertex of Y a list of 4 colours [ACK]. Let n(3,4) be the least number of vertices of a bipartite graph that is not (3,4)-choosable.
It is a mixed form of the numbers n(k) of Erdős, Rubin and Taylor [ERT] (Erdős problem 629), where all lists have size k; n(3) = 14 [HMT].

**Theorem.** n(3,4) = 25. In words: every bipartite graph on at most 24 vertices can be properly coloured whenever the vertices on one side have lists of 3 colours and those on the other side lists of 4 colours, and for 25 vertices this is false.

The proof of the lower bound is computer-assisted: it uses the finite checks C1 to C4 of Section 3, all reproduced by `verify.py`.
Alon, Cambie and Kang [ACK] report that K_{20,7} is not (3,4)-choosable, which gives n(3,4) ≤ 27. The lower bound n(3,4) ≥ 25 is implicit in Castro Puertas's computer-assisted proof that n(4) = 40 [CP]: his Proposition 2 covers jams with sets of sizes 2, 3 and 4 together, and its table of admitted counts contains no entry that allows 3-sets on one side and 4-sets on the other with total 24 or less. The value of n(3,4) is not stated there, and the paper says that it makes no claim about other list sizes. The proof below is separate and does not use that work. I know of no earlier statement of the exact value.

## 2. Jams

Let L be a finite family of 3-sets and R a finite family of 4-sets of colours. A *painting* makes every colour red or blue. (L, R) is a *jam* if every painting
leaves an all-blue set of L or an all-red set of R. Its *total* is |L| + |R|.

**Lemma 1.** n(3,4) is the least total of a jam.
*Proof.* Given a non-colourable graph with its lists, let L and R be the lists on the two sides. If some painting left no all-blue L-list and no all-red R-list, colour each vertex of X
with a red colour of its list and each vertex of Y with a blue one: a proper colouring. Conversely, give the vertices of a complete bipartite graph the sets of a jam as lists. In a proper
colouring, paint the colours used on X red and all others blue; the jam has an all-blue L-set, impossible, or an all-red R-set, impossible. ∎

A *3-jam* is defined in the same way with 3-sets on both sides; exchanging red and blue exchanges its sides. A *transversal* of a family is a set of colours that meets all its members.
A family 𝔅 *serves* a family 𝔉 if every transversal of 𝔉 contains a member of 𝔅. Painting a transversal red and the rest blue gives

(1) (L, R) is a jam ⇔ R serves L ⇔ L serves R; the same holds for 3-jams.

Three remarks are used throughout. Serving stays true if a serving set is replaced by a subset of it or if serving sets are added; it also stays true if sets are added to the family 𝔉 being served.
So if no family of n distinct sets (without further conditions) is served by given numbers of sets, no smaller family is served, nor is any family served by fewer or larger sets.

**Upper bound.** These are jams with total 25 (all paintings are checked by `verify.py`).
* 14 + 11, colours 0 to 9: L = 012 018 037 046 059 134 159 167 236 247 259 368 478 589; R = 0128 0357 0379 0456 0469 1345 1349 1567 1679 2368 2478.
* 16 + 9, colours in two groups ab|cd|ef and gh|ij|kl: L = all sets with one colour from each pair of one group (8 + 8); R = the unions of a pair of the first group and a pair of the second.

## 3. The computer checks

Each statement is about all families of distinct sets, up to renaming colours. The *degree* of a colour is the number of sets of the family that contain it.

* **C1.** No family of 3, 4, 5, 6 triples is served by 13, 12, 11, 10 triples, respectively. The only family of 7 triples served by 8 triples is the set of lines of the Fano plane.

* **C2.** (four-sets served by pairs and triples, no condition on degrees)
  None of 5 four-sets by 21 triples. None of 3 by 7 pairs and 11 triples, or by 8 pairs and 9 triples. None of 4 by 5 pairs and 12 triples. None of 5 by 4 pairs and 10 triples. None of 6 by 3 pairs and 10 triples.

For the other checks we need a notion of *fitting*. Let r be a number (it will be |R|) and put E = 72 + 3r. For a family F let e(F) be the *excess*: the number of pairs of colours in the sets of F, counted with multiplicity, minus the number of different pairs that occur.
F *fits* (r, μ) with m colours if m ≥ μ, F has at most m colours and e(F) ≤ E − m(m−1)/2. Since the right side falls as m grows, it is enough to test the least possible m.

* **C3.** For the parameters in the table let 𝒜 be the set of families of n = r − K four-sets that have all degrees ≤ K, are served by δ pairs and q = 24 − r − δ triples, and fit (r, μ) with some m larger than their number of colours.

  | r | K | μ | δ, q (number of families) |
  |---|---|---|---|
  | 6 | 2 | 12 | 5, 13 (0); 6, 12 (6); 7, 11 (12) |
  | 7 | 3 | 10 | 5, 12 (0); 6, 11 (3); 7, 10 (30) |
  | 7 | 2 | 14 | 4, 13 (0); 5, 12 (1); 6, 11 (11); 7, 10 (36) |
  | 8 | 4 | 8 | 5, 11 (0); 6, 10 (2) |
  | 8 | 3 | 11 | 3, 13 (0); 4, 12 (1); 5, 11 (114); 6, 10 (691) |
  | 9 | 4 | 9 | 4, 11 (0); 5, 10 (32) |
  | 9 | 3 | 12 | 3, 12 (0); 4, 11 (88); 5, 10 (2116) |
  | 10 | 4 | 10 | 3, 11 (0); 4, 10 (79) |
  | 10 | 3 | 14 | 3, 11 (0); 4, 10 (415) |
  | 11 | 4 | 11 | 2, 11 (0); 3, 10 (6) |

  (The numbers are the lengths of the lists printed by `serve.cpp`, which may contain a family more than once; `verify.py` compares with these lengths. They are not used in the proof, except that an entry (0) means that 𝒜 is empty.) In no line is there a family R of r distinct four-sets, with all degrees ≤ K and fitting (r, μ), and a colour y of degree K such that the R-sets avoiding y are in 𝒜, and
  (i) for every colour z of degree K the R-sets avoiding z are served by δ pairs and q triples,
  (ii) the R-sets avoiding y together with the triples B∖{y}, y ∈ B ∈ R, are served by q triples,
  (iii) R is served by δ + q triples.

  Condition (iii) is needed: in the line r = 10, K = 4, δ + q = 4 + 10 one family, eghy fgiy eijy fhjy abef abgj abhi cdgj cdhi cdef, satisfies (i) and (ii), but it is not served by 14 triples.
* **C4.** Let (d, a) be one of (8,4), (7,4), (6,4), (5,5), (4,6), (3,7), (2,7), let 3 ≤ n ≤ 9, or n = 10 if d = 2, and n ≥ 7 if d = 8; put r = 24 − d − n and p = r − a. There is no family L of n + d distinct triples, with all degrees ≤ d and fitting (r, 0), and a colour x of degree d such that
  (i) for every colour z of degree d the L-sets avoiding z are served by p triples and a four-sets, and (ii) L is served by r four-sets.

*How they are checked.* `serve.cpp` generates the families by adding one set at a time and merging only families that become equal after a relabelling, so no class is lost. For a family 𝔉 it looks for
non-negative integer weights w on transversals of 𝔉. If P smaller and Q larger sets serve 𝔉, the total weight is at most P·m₁ + Q·m₂, where m₂ is the largest weight of the transversals containing a fixed larger set and
m₁ the same for a fixed set of either size. Weights that violate this, checked in integers, exclude 𝔉. Otherwise the program branches over all subsets of an unserved transversal.
For C3 and C4 it lists the families of the sets avoiding y (or x); `extendR.cpp` and `extendL.cpp` then add the sets through y (or x) in all ways, with the same routines, and test the conditions.
For n = 9 and d = 4, …, 8 in C4 one list serves for all d: a family with largest degree D is tested only with the numbers (p, a) for the least d ≥ max(D, 4), which are (5,6), (5,5), (5,4), (4,4), (3,4) for d = 4, …, 8. This is enough, since serving with the numbers for a larger d implies serving with those for a smaller one.

**Consequences of C1.**

(2) A 3-jam in which one side has at most 6 sets has total at least 17. (A side with at most 2 sets has a transversal of at most 2 colours, which contains no triple.) So every 3-jam has total at least 14, and in a
3-jam of total 14 or 15 both sides have 7 or 8 sets.

(3) In a 3-jam of total 14 or 15 there is a Fano plane all of whose 7 lines belong to both sides. Indeed one side has 7 sets and is a Fano plane by C1 (if its sets were not distinct, (2) would be violated). The 3-element
transversals of the Fano plane are its lines, and each must contain a set of the other side.

## 4. Set-up for the lower bound

Suppose there is a jam of total at most 24. Among all of them choose one with the fewest colours. If two colours a, b lay in no common set, replacing b by a everywhere would keep all set sizes and the jam property
(a painting after the replacement is a painting before it in which a and b have the same colour), with fewer colours. So

(P) every two colours lie in a common set of L ∪ R.

There are at least 7 colours: with at most 5, paint three red (or all, if there are fewer) and the others blue; with exactly 6, a painting with three red and three blue colours needs its blue triple in L, so |L| = 20, and one with four red and two blue colours needs its red four-set in R, so |R| = 15.
Drop repeated sets and then add new triples of the same colours (there are at least C(7,3) = 35) until there are exactly 24 distinct sets; (P) stays true. From now on m is the number of colours.

The sets of L and R contain 3|L| + 6|R| = 72 + 3|R| pairs, counted with multiplicity. By (P),

(P′) m(m−1)/2 ≤ 72 + 3|R|, and L ∪ R has excess 72 + 3|R| − m(m−1)/2. In particular every subfamily of L or of R fits (|R|, μ) with this m, for every μ ≤ m.

 Write d(c) for the number of L-sets and D(c) for the number of R-sets containing a colour c.
Let d be the largest d(c) and x a colour with d(x) = d. Let L₀ be the L-sets avoiding x, and A the R-sets avoiding x.

**Painting x red.** The L-sets through x are no longer all blue. Delete x from each R-set containing it: the resulting |R| − |A| triples together with the sets of A serve L₀.

(4) L₀, a family of 24 − d − |R| distinct triples with all degrees at most d, is served by |R| − |A| triples and |A| four-sets.

If moreover one arbitrary colour is deleted from each set of A, then L₀ and the resulting family R′ of |R| triples form a 3-jam of total 24 − d, for every choice of the deleted colours.

**Painting a colour y blue.** Now the R-sets through y are out, and

(5) the |R| − D(y) R-sets avoiding y are served by d(y) ≤ d pairs and |L| − d(y) triples.

## 5. Large and small d

**d ≥ 11.** The 3-jam (L₀, R′) has total at most 13, against (2).

**d = 10 or 9.** Its total is 14 or 15. By (3), L₀ and R′ contain all lines of a Fano plane Π. Π does not depend on the deleted colours: L₀ is fixed and has at most 8 sets, so two Fano planes with all lines in L₀ share at least 6
lines and coincide. Two lines meet in one colour, so a four-set contains at most one line, and each set of A can be cut down to a triple that is not a line. Do this for all sets of A at once. The 7 lines then come from R-sets
through x, so |A| ≤ |R| − 7 ≤ 1. Paint x blue, also one colour of the set in A if there is one, and everything else red. No R-set is all red, and no L-set is all blue because at most two colours are blue. Contradiction.

**d ≤ 2.** Choose a colour from each L-set, independently and uniformly, and let T be the set of chosen colours. A colour lies in T with probability at most 1 − (2/3)^d. For distinct colours,

(6) Pr[c₁, …, c_m ∈ T] ≤ Pr[c₁ ∈ T] ⋯ Pr[c_m ∈ T].

(Condition on c₁ ∉ T: choices stay independent and no other colour becomes less likely in any set, so Pr[c₂, …, c_m ∈ T | c₁ ∉ T] ≥ Pr[c₂, …, c_m ∈ T], hence Pr[c₁, …, c_m ∈ T] ≤ Pr[c₁ ∈ T] Pr[c₂, …, c_m ∈ T]; induct.)
T is a transversal of L, so it contains an R-set. If d ≤ 1 this gives |R| ≥ 3⁴ = 81. If d = 2 it gives |R| ≥ (9/5)⁴ > 10, so |R| ≥ 11.

From now on 2 ≤ d ≤ 8.

## 6. Few R-sets

**Lemma 2.** |R| + d ≥ 15, or |R| = 12 and d = 2.

*Proof.* Let r = |R| and suppose d ≤ 14 − r. If d = 2, then r ≥ 11 by Section 5.

If r ≤ 2, some transversal of R has at most 2 colours and contains no L-set. If 3 ≤ r ≤ 5, then |L| ≤ 21, against C2. If r = 6 and d = 8, then |L₀| = 10 and the 3-jam (L₀, R′) has total 16 and a side with 6 sets, against (2). If r ≥ 12, then r = 12 and d = 2, which is allowed.
So let 6 ≤ r ≤ 11, with d ≤ 7, 7, 6, 5, 4, 3 for r = 6, 7, 8, 9, 10, 11.

If all D ≤ 1, the R-sets are pairwise disjoint. Choose one colour from each at random. The chosen set contains a given L-set with probability at most 1/64, and it always contains one, so |L| ≥ 64, a contradiction. So let K ≥ 2 be the largest D(y), and among the colours with D(y) = K
let y be one with the largest d(y). Write δ = d(y). By (5), the r − K R-sets avoiding y are served by δ pairs and q = 24 − r − δ triples; write "δ + q" for this. A serving triple may be replaced by a pair contained in it, so a family served by δ′ + q′ with δ′ < δ and δ′ + q′ = δ + q is also served by δ + q. Hence a statement that excludes δ + q also excludes δ′ + q′.

For a colour z with D(z) = K we have d(z) ≤ δ, so by the same remark the R-sets avoiding z are served by δ + q as well. Painting y red shows that the R-sets avoiding y together with the triples B∖{y} (y ∈ B ∈ R), which are distinct, are served by the q = |L| − δ L-sets avoiding y. And R is served by L, that is by δ + q triples.
Since all D ≤ K and the degrees sum to 4r, we have m ≥ 4r/K; let μ be 4r/K rounded up. By (P′), R fits (r, μ), and so do the R-sets avoiding y, which do not contain the colour y. So C3 excludes every pair δ, q in its table. It remains to go through the values of K; "small δ" are those covered by an entry (0) in C3.

* r = 6, δ ≤ 7. K ≥ 3: at most 3 four-sets, 7 + 11, C2. K = 2: C3.
* r = 7, δ ≤ 7. K ≥ 4: at most 3 four-sets, 7 + 10, C2 (even 7 + 11). K = 3, 2: C3.
* r = 8, δ ≤ 6. K ≥ 5: at most 3 four-sets, 6 + 10, C2 (even 7 + 11). K = 4, 3: C3. K = 2: m ≥ 16, but m(m−1)/2 ≤ 96 by (P′).
* r = 9, δ ≤ 5. K ≥ 5: at most 4 four-sets, 5 + 10, C2 (even 5 + 12). K = 4, 3: C3. K = 2: m ≥ 18, but m(m−1)/2 ≤ 99.
* r = 10, δ ≤ 4. K ≥ 5: at most 5 four-sets, 4 + 10, C2. K = 4, 3: C3. K = 2: m ≥ 20, but m(m−1)/2 ≤ 102.
* r = 11, δ ≤ 3. K ≥ 5: at most 6 four-sets, 3 + 10, C2. K = 4: C3. K = 2: m ≥ 22, but m(m−1)/2 ≤ 105. K = 3: m ≥ 15 and m(m−1)/2 ≤ 105, so m = 15 and by (P′) the excess is 0: every pair of colours lies in exactly one set. Counting the pairs at a colour c gives 3D(c) + 2d(c) = 14,
  so D(c) is even, hence D(c) ≤ 2 for all c and 44 = ΣD(c) ≤ 30, a contradiction.
∎

**Bounds for |A|.** By (5) with y = x, the sets of A are served by d pairs and |L₀| = 24 − d − |R| triples, and |L₀| ≤ 9 by Lemma 2, or |L₀| = 10 and d = 2.

* d = 8, 7, 6: |A| ≥ 4 by C2 (3 four-sets, 8 + 9).
* d = 5: |A| ≥ 5 by C2 (4 four-sets, 5 + 9, even 5 + 12).
* d = 4: |A| ≥ 6 by C2 (5 four-sets, 4 + 9).
* d = 3, 2: |A| ≥ 7 by C2 (6 four-sets, 3 + 10).

These bounds hold for every colour x with d(x) = d.

## 7. The end of the proof

Let n = |L₀|, so n ≤ 9, or n = 10 and d = 2, and r = |R| = 24 − d − n. We have n ≥ 3: a family of at most 2 sets has a transversal of at most 2 colours, which contains no triple and no four-set. If d = 8, the 3-jam (L₀, R′) has total 16, so n ≥ 7 by (2).
With a the bound for |A| just found, (4) says that for every colour z with d(z) = d the L-sets avoiding z are served by r − a triples and a four-sets (a serving four-set may be replaced by a triple in it). Moreover L is served by the r sets of R, all degrees d(c) are at most d, and L fits (r, 0) by (P′).
This contradicts C4. So there is no jam of total at most 24, and n(3,4) ≥ 25. ∎

## 8. Files

* `serve.cpp`, `extendR.cpp`, `extendL.cpp`: the programs for C1 to C4. `verify.py`: runs all checks, the two jams of total 25 and some controls with known answers. `python3 verify.py i k` does every k-th run starting with number i. Needs Python 3 and g++ with OpenMP; about two hours on 4 cores.

Not peer reviewed and not formalised in Lean.

## References

* [ACK] N. Alon, S. Cambie, R. J. Kang, Asymmetric list sizes in bipartite graphs, Ann. Comb. 25 (2021), arXiv:2004.07457.
* [CP] A. Castro Puertas, The minimum order of a bipartite graph that is not 4-choosable, Hexagon 2612.06139v1, 22 December 2026, https://hexagonmath.org/2612.06139v1 (preprint).
* [ERT] P. Erdős, A. L. Rubin, H. Taylor, Choosability in graphs, Congr. Numer. 26 (1980), 125–157.
* [HMT] D. Hanson, G. MacGillivray, B. Toft, Choosability of bipartite graphs, Ars Combin. 44 (1996), 183–192.
* The facts about 3-jams of total 14 and 15 behind (3) also appear in S. L. Fitzpatrick, G. MacGillivray, Non 3-choosable bipartite graphs and the Fano plane (2003), and W. Charoenpanitseri, N. Punnim, C. Uiyyasathian, On non 3-choosable
  bipartite graphs, LNCS 8296 (2013), 42–56. They are proved again here by C1.
