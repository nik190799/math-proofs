# Upper bounds for Erdős problem 629 from uneven list sizes

Let $`n(k)`$ be the least number of vertices of a bipartite graph that is not $`k`$-choosable (Erdős, Rubin and Taylor; [Erdős problem 629](https://www.erdosproblems.com/629)).

**Theorem.** $`n(8)\le 2176`$, $`n(11)\le 45562`$, $`n(12)\le 96040`$, $`n(13)\le 327146`$, $`n(14)\le 835942`$, $`n(16)\le 6400000`$ and $`n(17)\le 16446766`$.

| $`k`$ | new bound | sides | $`2m(k)`$, from published bounds |
|---|---|---|---|
| 8 | 2,176 | 1,024 + 1,152 | 2,424 |
| 11 | 45,562 | 20,367 + 25,195 | 50,898 |
| 12 | 96,040 | 38,416 + 57,624 | 110,446 |
| 13 | 327,146 | 154,595 + 172,551 | 401,778 |
| 14 | 835,942 | 417,971 + 417,971 | 1,056,436 |
| 16 | 6,400,000 | 2,560,000 + 3,840,000 | 6,616,998 |
| 17 | 16,446,766 | 7,182,621 + 9,264,145 | 20,751,564 |

The last column is $`2m(k)`$, where $`m(k)`$ is the least number of sets in a $`k`$-uniform family without property B, with the upper bounds for $`m(k)`$ tabulated in [5]. The recursion of [1] gives nothing smaller for these $`k`$. The bound for $`k=8`$ follows at once from the proof of Lemma 5.8 in Zhu [2] together with [1]; it is listed for completeness. These are upper bounds only. They are not claimed to be best possible, and they say nothing about how fast $`n(k)`$ grows.

## Definitions

Let $`A`$ and $`B`$ be finite families of sets of colours. Call $`(A,B)`$ an **$`(a,b)`$-pair** if every set in $`A`$ has $`a`$ elements, every set in $`B`$ has $`b`$ elements, and

> every painting of the colours blue and red has an all-blue set in $`A`$ or an all-red set in $`B`$.

Its type is $`(|A|,|B|)`$. Swapping the two families (and the words blue and red) turns an $`(a,b)`$-pair of type $`(M,N)`$ into a $`(b,a)`$-pair of type $`(N,M)`$, its *mirror image*.

**Lemma 0.** If a $`(k,k)`$-pair of type $`(M,N)`$ exists, then $`n(k)\le M+N`$.

*Proof.* Give the vertices of $`K_{M,N}`$ the sets of $`A`$ and $`B`$ as lists. Suppose there is a proper colouring from these lists. Paint red every colour used on the $`A`$ side and blue all others. No set of $`A`$ is all blue, since its vertex uses a red colour. No set of $`B`$ is all red, since its vertex uses a colour not used on the $`A`$ side. This is a contradiction. ∎

## The rules

Rules 1, 2 and 3 are not new. They are cases of the *full substitution* described on a page by Plasma AI [6], in which every colour of an outer pair is replaced by a whole pair and the list sizes add up. For Rule 2 the outer pair has three colours 0, 1, 2, with the sets {0,1}, {2} on one side and {0,2}, {1} on the other. Special cases are older, see [2] and [4]. What is added here is the choice of examples and the resulting numbers. Short proofs are given so that the page can be read on its own.

In each rule the pairs that are combined live on disjoint sets of colours. For families $`F,G`$ write $`F\vee G=\{f\cup g: f\in F, g\in G\}`$.

**Rule 1.** From an $`(a,b_1)`$-pair $`(A_1,B_1)`$ and an $`(a,b_2)`$-pair $`(A_2,B_2)`$, the families $`A_1\cup A_2`$ and $`B_1\vee B_2`$ form an $`(a,b_1+b_2)`$-pair of type $`(M_1+M_2,\ N_1N_2)`$.

*Proof.* If neither $`A_1`$ nor $`A_2`$ has an all-blue set, then $`B_1`$ and $`B_2`$ each have an all-red set, and so does $`B_1\vee B_2`$. ∎

Call this $`\mathrm{OR}`$, and its mirror image $`\mathrm{AND}`$: an $`(a_1,b)`$-pair and an $`(a_2,b)`$-pair give an $`(a_1+a_2,b)`$-pair of type $`(M_1M_2,\ N_1+N_2)`$.

**Rule 2.** From an $`(a_0,b_0)`$-pair $`(A_0,B_0)`$, an $`(a-a_0,\,b)`$-pair $`(A_1,B_1)`$ and an $`(a,\,b-b_0)`$-pair $`(A_2,B_2)`$, the families $`(A_0\vee A_1)\cup A_2`$ and $`(B_0\vee B_2)\cup B_1`$ form an $`(a,b)`$-pair of type $`(M_0M_1+M_2,\ N_0N_2+N_1)`$.

*Proof.* If $`A_2`$ has an all-blue set or $`B_1`$ has an all-red set, we are done. Otherwise $`B_2`$ has an all-red set and $`A_1`$ has an all-blue set. The pair $`(A_0,B_0)`$ gives an all-blue set in $`A_0`$, hence one in $`A_0\vee A_1`$, or an all-red set in $`B_0`$, hence one in $`B_0\vee B_2`$. ∎

**Rule 3.** From an $`(r,r)`$-pair $`(P,Q)`$ and an $`(a,b)`$-pair of type $`(M,N)`$ one gets an $`(ra,rb)`$-pair of type $`(|P|M^r,\ |Q|N^r)`$.

*Proof.* Replace each colour $`i`$ of $`(P,Q)`$ by a separate copy $`(A^i,B^i)`$ of the second pair. For each $`p\in P`$ take all unions of one set from $`A^i`$ for each $`i\in p`$, and likewise for $`Q`$ with the $`B^i`$. Given a painting, call $`i`$ blue if $`A^i`$ has an all-blue set, and red otherwise; in the second case $`B^i`$ has an all-red set. The pair $`(P,Q)`$ then has an all-blue $`p`$ or an all-red $`q`$, and the unions of the chosen sets finish the proof. ∎

**Rule 4** (Hanson, MacGillivray and Toft [1], after Abbott and Hanson [3]). From a $`(k-2,k-2)`$-pair of type $`(M,N)`$ one gets a $`(k,k)`$-pair of type $`(kM+2^{k-1},\ kN+2^{k-1})`$.

*Construction.* Add $`k`$ disjoint pairs $`\{x_i,y_i\}`$ of new colours. Put $`S\cup\{x_i,y_i\}`$ in the new $`A`$ for every old $`S\in A`$ and every $`i`$, and the same for $`B`$. A *transversal* takes one colour from each pair, and is even or odd according to how many $`y_i`$ it has. Add the even transversals to $`A`$. Add to $`B`$ the odd transversals if $`k`$ is even, and the even ones if $`k`$ is odd.

*Proof.* The old pair has an all-blue set in $`A`$ or an all-red set in $`B`$. Take the first case; the second is the same with the colours swapped. If some new pair is all blue we are done. If not, every new pair has a red colour. If some new pair is all red, there are all-red transversals of both parities, so $`B`$ has one. Otherwise every new pair has one blue and one red colour, so the blue ones form a transversal $`T`$ and the red ones its complement $`T'`$. If $`T`$ is even, it is in $`A`$. If $`T`$ is odd, then $`T'`$ has the parity of $`k-1`$: odd for even $`k`$ and even for odd $`k`$, so $`T'`$ is in $`B`$. In the second case the same argument is used with the two families exchanged: if the red transversal $`T'`$ is not in $`B`$, then its complement is in $`A`$. ∎

## The examples

Building blocks, with their types. $`p`$ is a single colour, a $`(1,1)`$-pair of type $`(1,1)`$. The triangle (all pairs from 3 colours, on both sides) is a $`(2,2)`$-pair of type $`(3,3)`$. $`F`$, the seven lines of the Fano plane on both sides, is a $`(3,3)`$-pair of type $`(7,7)`$.

| name | how | list sizes | type |
|---|---|---|---|
| $`d`$ | $`\mathrm{AND}(p,p)`$ | (2,1) | (1,2) |
| $`d'`$ | $`\mathrm{OR}(p,p)`$ | (1,2) | (2,1) |
| $`q`$ | $`\mathrm{OR}(d,d)`$ | (2,2) | (2,4) |
| $`r`$ | mirror image of $`q`$ | (2,2) | (4,2) |
| $`J`$ | Rule 4 on $`q`$ | (4,4) | (16,24) |
| $`J'`$ | mirror image of $`J`$ | (4,4) | (24,16) |
| $`S`$ | Rule 4 on the triangle | (4,4) | (20,20) |
| $`H`$ | Rule 4 on $`F`$ | (5,5) | (51,51) |
| $`F^2`$ | Rule 3, $`F`$ into $`F`$ | (9,9) | (2401,2401) |

- **k = 8.** $`\mathrm{AND}(X,X)`$ with $`X=\mathrm{OR}(J,J)`$ of type (32, 576).
- **k = 11.** Let $`U=\mathrm{AND}(\mathrm{OR}(d,q),F)`$, a (5,3)-pair of type (21, 15), and $`V=\mathrm{OR}(\mathrm{AND}(d',q),F)`$, a (3,5)-pair of type (11, 35). Let $`G=\mathrm{AND}(F,F)`$, a (6,3)-pair of type (49, 14). Take $`\mathrm{AND}`$ of $`\mathrm{OR}(U,U,H)`$, a (5,11)-pair of type (93, 11475), and $`\mathrm{OR}(G,G,\mathrm{AND}(V,V))`$, a (6,11)-pair of type (219, 13720).
- **k = 12.** Rule 3, $`F`$ into $`J`$: $`16\cdot 7^4+24\cdot 7^4`$.
- **k = 13.** Rule 2 with $`(a_0,b_0)=(4,8)`$ and
  - $`\mathrm{OR}(J,J)`$, a (4,8)-pair of type (32, 576);
  - $`\mathrm{OR}(Y,F^2)`$, a (9,13)-pair of type (3937, 93639), where $`Y`$ is the mirror image of $`\mathrm{OR}(J,X)`$, a (9,4)-pair of type (1536, 39), and $`X`$ is the (4,5)-pair of type (23, 64) given by Rule 2 from $`d`$, $`\mathrm{OR}(d,d,d,r)`$ and $`J`$;
  - the mirror image of $`\mathrm{OR}(V',H,H)`$, a (13,5)-pair of type (28611, 137), where $`V'`$ is the mirror image of $`V`$.

  This gives $`32\cdot 3937+28611=154595`$ and $`576\cdot 137+93639=172551`$.
- **k = 14.** Let $`W=\mathrm{OR}\bigl(\mathrm{AND}(d',d',r),\ \mathrm{AND}(\mathrm{OR}(p,p,p),F)\bigr)`$, a (4,5)-pair of type (37, 32), and $`Z=\mathrm{OR}(\mathrm{AND}(W,H),F^2)`$, a (9,14)-pair of type (4288, 199283). Rule 2 with $`(a_0,b_0)=(5,5)`$ on $`H`$, $`Z`$ and the mirror image of $`Z`$ gives $`51\cdot 4288+199283=417971`$ on each side.
- **k = 16.** Rule 3, $`S`$ into $`J`$: $`16\cdot 20^4+24\cdot 20^4`$.
- **k = 17.** Let $`E=\mathrm{AND}(J',J')`$, an (8,4)-pair of type (576, 32). Take $`\mathrm{OR}`$ of
  - $`\mathrm{AND}\bigl(\mathrm{OR}(J,J'),\ \mathrm{OR}(\mathrm{AND}(\mathrm{OR}(d,r),F),H),\ \mathrm{OR}(E,E)\bigr)`$, a (17,8)-pair, and
  - $`\mathrm{AND}\bigl(\mathrm{OR}(E,\ \mathrm{AND}(\mathrm{OR}(\mathrm{AND}(d',r),F),H)),\ F^2\bigr)`$, a (17,9)-pair.

By Lemma 0 this proves the theorem. ∎

## How to check

`python3 check.py` builds all seven examples set by set, checks every set size and both counts, and tests the building blocks other than $`F^2`$ over all paintings of their colours. That the seven large examples are $`(k,k)`$-pairs rests on the proofs of the rules above; it was not tested painting by painting.

The proofs and counts were also re-derived with separately written programs. No human expert has read this page yet. Worked out with the help of an AI assistant.

## References

1. D. Hanson, G. MacGillivray and B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996), 183–192.
2. D. G. Zhu, [Annals of Combinatorics 27 (2023)](https://link.springer.com/article/10.1007/s00026-022-00633-z). Its Lemma 3.5 is Rule 1 with equal blocks.
3. H. L. Abbott and D. Hanson, *On a combinatorial problem of Erdős*, Canad. Math. Bull. 12 (1969), 823–829.
4. H. L. Abbott and L. Moser, *On a combinatorial problem of Erdős and Hajnal*, Canad. Math. Bull. 7 (1964), 177–181. Rule 3 is the two-sided form of their product.
5. Aglave, Amarnath, Shannigrahi and Singh, *Improved bounds for uniform hypergraphs without property B*, [arXiv:1602.00218](https://arxiv.org/abs/1602.00218).
6. Plasma AI, [*Bad four-list assignments from order 26 to 40, and full substitution*](https://github.com/plasma-ai/erdos/blob/main/wiki/research/bipartite_four_list_search/_index.md), October to November 2026.
