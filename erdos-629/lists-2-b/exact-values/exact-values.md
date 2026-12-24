# Lists of size 2 against lists of size b: how close the formula is, equality, and exact values

Nikhil Kadalge

Worked out with the help of an AI assistant.

This note continues [proof.md](../proof.md) and uses its words and its Theorems 1 and 4. A *jam* is a graph $`G`$ with a finite family $`\mathcal R`$ (repetitions allowed) of sets of vertices such that every independent set of $`G`$ is disjoint from some member of $`\mathcal R`$. It has $`M`$ edges and $`N`$ members, and $`n(2,b)`$ is the least $`M+N`$ over jams whose members have size $`b`$. This is the least number of vertices of a bipartite graph that is not $`(2,b)`$-choosable. Put

```math
U(b)=\min_{1\le k\le b}\bigl(2^k+b_1^2+\dots+b_k^2\bigr),\qquad L(b)=\min_{M\ge1}\bigl(M+\lceil2^{b^2/M}\rceil\bigr),
```

with $`b=b_1+\dots+b_k`$ split as equally as possible. By [proof.md](../proof.md), $`L(b)\le n(2,b)\le U(b)`$.

**Theorem A.** For every $`b\ge2`$,

```math
\Bigl(1-\frac1{6\log_2b}\Bigr)U(b)\ \le\ n(2,b)\ \le\ U(b).
```

**Theorem B.** Equality $`M\log_2N=b^2`$ in Theorem 1 holds if and only if, for some $`k,t\ge1`$ with $`b=kt`$, the 2-lists are distinct and are the edges of $`k`$ disjoint copies of $`K_{t,t}`$, and the $`b`$-lists are the $`2^k`$ unions of one side of each copy, each occurring once.

**Theorem C.** $`n(2,b)=U(b)`$ for the following twelve values of $`b`$, and for $`b=10`$, where $`n(2,10)=42`$ ([b10.md](b10.md)).

| $`b`$ | 5 | 11 | 14 | 15 | 21 | 22 | 23 | 26 | 37 | 40 | 43 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $`n(2,b)`$ | 17 | 47 | 66 | 73 | 121 | 130 | 139 | 168 | 293 | 332 | 373 | 714 |

Together with proof.md this gives $`n(2,b)=U(b)`$ for every $`b\le26`$ except 17, 18 and 19, where the question is open. I know of no $`b`$ with $`n(2,b)<U(b)`$. Theorems A (for $`b\ge267`$) and B are proved by hand; Theorem A for $`b\le266`$ and Theorem C use the program described in Section 4; $`b=10`$ needs two more lemmas and has its own note and program.

**Earlier work.** The construction behind $`U(b)`$ uses the examples of Füredi and Kantor [FK, Lemma 1], and D. G. Zhu [Z] also gives the examples with equality in Theorem B. Alon, Cambie and Kang [ACK, Proposition 5] settle the extreme cases $`N=2`$ (least $`M=b^2`$) and $`M=b`$ (least $`N=2^b`$). Füredi and Kantor also use the idea of giving colours of the same type the same neighbours. I found no earlier statement of Theorems A, B or C; I did not read Heinold's work on sum choice numbers of $`K_{3,q}`$, and MathSciNet and Google Scholar were not searched.

## 1. Proof of Theorem A

Let $`f(x)=b^2/x+2^x`$ for $`x>0`$. It is strictly convex, with its minimum at the unique $`x^*`$ with $`b^2=x^{*2}\,2^{x^*}\ln2`$. Write $`A=2^{x^*}`$, $`\varphi(s)=2^s-1-s\ln2`$ and $`\varphi^*=\ln2-1-\ln\ln2=0.0596\ldots`$

*Lower bound.* A jam has $`M\ge1`$, and $`N\ge2^{b^2/M}`$ by Theorem 1. So $`n(2,b)\ge L(b)\ge f(x^*)`$.

*Upper bound for $`U`$.* If $`b=qk+r`$ with $`0\le r<k`$, then $`\sum b_i^2=b^2/k+r(k-r)/k\le b^2/k+k/4`$. So $`U(b)\le f(k)+k/4`$ for $`1\le k\le b`$. With $`s=k-x^*`$, a direct computation gives

```math
f(k)-f(x^*)=A\Bigl(\varphi(s)+\frac{s^2\ln2}{x^*+s}\Bigr).\tag{1}
```

On $`[0,1]`$ the function $`\varphi(-t)`$ increases and $`\varphi(1-t)`$ decreases; they are equal where $`2^{-t}=\ln2`$, with value $`\varphi^*`$. So one of the two integers next to $`x^*`$ has $`\varphi(s)\le\varphi^*`$. Take it as $`k`$. For $`b\ge4`$ we have $`x^*>2`$ and $`2\le k\le x^*+1\le b`$. As $`|s|\le1`$, (1) gives

```math
U(b)-n(2,b)\ \le\ U(b)-f(x^*)\ \le\ \Bigl(\varphi^*+\frac{\ln2}{x^*-1}\Bigr)2^{x^*}+\frac{x^*+1}4 .\tag{2}
```

*The case $`b\ge267`$.* Then $`x^*\ge10`$. Since $`\sum b_i^2\ge b^2/k`$, we have $`U(b)\ge f(x^*)=A(1+x^*\ln2)`$, and $`2\log_2b<x^*+2\log_2x^*`$ from the definition of $`x^*`$. With (2),

```math
\frac{U(b)-n(2,b)}{U(b)}\,\log_2b\ \le\ H(x^*),\qquad H(x)=\Bigl(\varphi^*+\frac{\ln2}{x-1}+\frac{x+1}{4\cdot2^x}\Bigr)\cdot\frac{x/2+\log_2x}{1+x\ln2}.
```

Both factors of $`H`$ are positive and decreasing for $`x\ge6`$: for the second, the derivative has the sign of $`\frac32+\frac1{x\ln2}-\ln x<0`$, up to the positive factor $`1/(1+x\ln 2)^2`$. So $`H(x^*)\le H(10)<0.147<\frac16`$.

*The case $`2\le b\le266`$.* The program checks $`b^{6(U(b)-L(b))}\le2^{U(b)}`$ in exact integers. ∎

As $`b\to\infty`$, $`H(x)\to\varphi^*/(2\ln2)=0.043\ldots`$, so for large $`b`$ the constant $`\frac16`$ may be replaced by $`0.0431`$.

## 2. Proof of Theorem B

*If.* Both numbers are $`k^2t^2`$, and the lists form a jam by Section 2 of proof.md.

*Only if.* Let the lists form a jam with $`M\log_2N=b^2`$, $`b\ge1`$. A repeated 2-list could be dropped, which would contradict Theorem 1 (there would still be at least one 2-list). So $`G`$ is a simple graph with $`M`$ edges; let $`V`$ be the set of colours that occur in some list. Give every colour the weight $`c=b/M`$. Then $`F(w)=N2^{-b^2/M}=1`$, so by Theorem 4 this $`w`$ is a minimum of $`F`$, and all its coordinates are positive. Let $`\pi`$ be the uniform distribution on $`\mathcal R`$, $`\pi_v=\pi(v\in S)`$, $`d_v=c\deg v`$, and let $`e_v`$ be the sum of $`w_xw_y`$ over the edges $`xy`$ with an end in $`N(v)`$.

*Step 1.* As in proof.md, the first derivatives give $`d_v=2\pi_v`$. A colour with $`d_v=0`$ would be in no 2-list and no $`b`$-list, so $`0<d_v\le2`$. The second derivatives show that $`G`$ has no triangle. Hence $`e_v=\sum_{u\sim v}w_ud_u`$ and $`\mathbb E_\pi[w(S\cap N(v))]=e_v/2`$. Painting $`v`$ blue gives, since $`F(w)=1`$,

```math
A_v=\mathbb E_\pi\bigl[\mathbf 1_{v\notin S}4^{w(S\cap N(v))}\bigr]\ \ge\ 2^{e_v}.\tag{3}
```

*Step 2: for every $`v`$, either $`d_v=e_v=1`$, or $`d_v>1`$ and $`e_v<d_v^2`$.* Write $`d=d_v`$, $`e=e_v`$, $`x=1-d/2=\pi(v\notin S)`$. As $`0\le w(S\cap N(v))\le d`$, we have $`A_v\le x4^d`$, and by convexity $`A_v\le x+\frac{4^d-1}{2d}e`$.

- $`d=2`$: $`A_v=0`$, against (3).
- $`1<d<2`$: $`2^e\le(1-\frac d2)4^d<2^{2d-1}\le2^{d^2}`$.
- $`d=1`$: $`A_v\le2`$, so $`e\le1`$. If $`e<1`$, then $`2^e\le\frac{1+3e}2`$. But $`2^e-\frac{1+3e}2`$ is convex in $`e`$, is 0 at $`e=1`$ and has slope $`2\ln2-\frac32<0`$ there, so it is positive for $`e<1`$. So $`e=1`$.
- $`0<d<1`$ is impossible: Step 3 of the proof of Theorem 4 shows $`A_v\le2^{e}`$ in this case, and the inequality is strict. In part (a) there, $`f(d)>0`$ for $`0<d<1`$ by strict concavity. In part (b), $`h(1)=-f(d)\ln2<0`$, so $`h\le h(1)<0`$ whenever $`h'(1)\ge0`$; and when $`h'(1)<0`$, $`h\le\ln x+g`$ with $`-\ln x>\frac d2+\frac{d^2}8\ge g`$.

*Step 3.* As in Step 4 of that proof, $`\sum_vw_ve_v=\sum_vw_vd_v^2`$. By Step 2, $`e_v\le d_v^2`$ for all $`v`$, strictly if $`d_v>1`$. All weights are positive, so $`d_v=e_v=1`$ for every $`v`$. So $`G`$ is regular of degree $`t=1/c=M/b`$.

*Step 4.* Now $`\pi_v=\frac12`$ and $`2\le A_v\le\frac12\cdot4`$. So $`w(S\cap N(v))=1=w(N(v))`$ for every $`S`$ without $`v`$; that is, $`S`$ contains all of $`N(v)`$. For an edge $`uv`$, no $`S`$ avoids both ends, and $`\pi_u+\pi_v=1`$, so every $`S`$ contains exactly one of them. Hence $`G`$ is bipartite, and every $`S`$ meets each component in exactly one of its two sides. If $`x,y`$ lie on different sides of one component and are not adjacent, then $`\{x,y\}`$ is independent and meets every $`S`$, which is impossible in a jam. So every component is complete bipartite, and by regularity it is $`K_{t,t}`$. With $`k`$ components, $`b=kt`$, $`M=kt^2`$ and $`N=2^{b^2/M}=2^k`$. For each choice of one side per component, the union of the other sides is independent, so it is disjoint from some $`S`$, and this $`S`$ is the chosen union. So all $`2^k`$ unions occur, each once. ∎

## 3. Theorem C: the statements that are checked

Theorem 4 says that $`2^{Q(w)}\sum_{S}4^{-w(S)}\ge1`$ for every jam and all weights $`w\ge0`$, where $`Q(w)`$ is the sum of $`w_uw_v`$ over the edges.

**Lemma 1.** Suppose there is a jam with at most $`M`$ edges and at most $`N`$ members, all of size at least $`b`$, and $`M<b(b+1)/2`$. Then there is a *normalised* jam with exactly $`M`$ edges and $`N`$ members: all members have size $`b`$, and every colour lies in at least one edge and one member.

*Proof.* Shrink the members to size $`b`$. Delete a colour that lies in no member, with its edges. If a colour $`v`$ lies in no edge, delete it and all members containing it; this leaves a jam, since for independent $`I`$ some member is disjoint from $`I\cup\{v\}`$. Repeat until neither step applies; $`\mathcal R`$ never becomes empty, since the empty set must be disjoint from a member. Now $`\{v\}`$ is disjoint from some member, so $`v`$ lies in at most $`N_1-1`$ of the $`N_1`$ members, and $`bN_1\le|V|(N_1-1)`$ gives $`|V|\ge b+1`$. Repeat a member to reach $`N`$ members, and add edges to reach $`M`$; there is room, as a complete graph on $`V`$ has at least $`b(b+1)/2`$ edges. ∎

So $`n(2,b)=U(b)`$ follows if there is no normalised jam with $`M+N=U(b)-1`$. (Here $`N\ge2`$, and in each case $`U(b)-3<b(b+1)/2`$.) By Theorem 1 only the pairs with $`N^M\ge2^{b^2}`$ remain. These are 72 pairs for the twelve values of $`b`$; for $`b=11`$ they are $`(M,N)=(31,15),(32,14),(33,13),(34,12),(35,11)`$.

From now on fix a normalised jam. For a colour $`v`$ let $`D_v`$ be its degree and $`r_v`$ the number of members containing it; $`(D_v,r_v)`$ is its *type*. So $`1\le D_v\le M`$ and $`1\le r_v\le N-1`$. For an edge $`uv`$ let $`x_{uv}`$ be the number of members containing both ends.

**Lemma 2.** Let $`C=\{v_1,\dots,v_q\}`$ be a clique, $`a\ge0`$, $`z_i\ge-a`$, and let $`n_P`$ be the number of members $`S`$ with $`S\cap C=P`$. Then

```math
\sum_{P\subseteq C}n_P\,2^{E_P}\ge1,\qquad E_P=a^2M-2ab+a\sum_iD_{v_i}z_i+\sum_{i\lt j}z_iz_j-2\sum_{v_i\in P}z_i .
```

*Proof.* Theorem 4 with weight $`a+z_i`$ at $`v_i`$ and $`a`$ elsewhere. ∎

For $`q=1`$ and $`q=2`$ the numbers $`n_P`$ are given by the types and $`x_{uv}`$, so one choice of $`a,z`$ that violates the inequality excludes a type, or a value of $`x_{uv}`$ for an edge between two types. For $`q=3,4`$ the $`n_P`$ are only known to have sum $`N`$, the right number of members through each $`v_i`$, and pair numbers in given ranges; a triangle or $`K_4`$ of given types is excluded by a non-negative combination of the inequalities that contradicts these linear conditions.

**Lemma 3.** Let $`v`$ have type $`(D,r)`$. Then $`G-v-N(v)`$ with the sets $`S\setminus N(v)`$, $`v\notin S`$, is a jam with $`N-r`$ members of sizes $`b-k_S`$, $`0\le k_S\le\min(D,b)`$. It has exactly $`M'=M-s+t`$ edges, where $`s=\sum_{u\sim v}D_u`$ and $`t`$ is the number of edges inside $`N(v)`$, and $`\sum_Sk_S=\rho`$, where $`\rho=\sum_{u\sim v}(r_u-x_{uv})`$.

*Proof.* If $`I`$ is independent in the smaller graph, then $`I\cup\{v\}`$ is independent in $`G`$ and is disjoint from some $`S`$; then $`v\notin S`$ and $`S\setminus N(v)`$ is disjoint from $`I`$. The deleted edges are those with an end in $`N(v)`$; the sum $`s`$ counts them all, and counts those inside $`N(v)`$ twice. The number $`\rho`$ counts the pairs $`(u,S)`$ with $`u\sim v`$, $`u\in S`$, $`v\notin S`$. ∎

**Lemma 4.** A colour $`v`$ with the data of Lemma 3 cannot occur in any of the following cases.

- (a) $`2^{c^2M'-2cb}\bigl((N-r)+(4^{cD}-1)\rho/D\bigr)<1`$ for some $`c\ge0`$.
- (b) $`N-r=1`$, unless $`D\ge b`$ and $`\rho\ge b`$.
- (c) $`N-r=2`$ and $`M'<(b-i)(b-j)`$ for all $`0\le i,j\le\min(D,b)`$ with $`i+j\le\rho`$.
- (d) $`N-r=3`$ and $`M'<m_3(b-i,b-j,b-l)`$ for all $`0\le i,j,l\le\min(D,b)`$ with $`i+j+l\le\rho`$, with $`m_3`$ from Lemma 6.
- (e) There is no jam with at most $`M'`$ edges and $`N-r`$ members of size at least $`b-D`$.

*Proof.* (a) Theorem 4 for the smaller jam with constant weight $`c`$, and $`4^{ck}\le1+k(4^{cD}-1)/D`$ on $`[0,D]`$ by convexity. (b) A single member must be empty, since a point of it would be an independent set that meets it. (c) The two members are disjoint and completely joined, since otherwise one or two points would form an independent set meeting both. (d) Lemma 6. (e) is clear. ∎

Case (e) is used only at $`b=22`$, $`b=37`$ and $`b=43`$. There the smaller statement has its own certificate, for the pair $`(M',N-r)`$ at $`b-D`$, together with Lemma 1.

**Lemma 5.** Let $`m`$ be the number of neighbours $`u`$ of $`v`$ for which a triangle through the edge $`uv`$, with the given types and $`x_{uv}`$, is not excluded. Then $`t\le\lfloor\frac12\sum\min(m-1,D_u-1)\rfloor`$, summed over these $`u`$. If no $`K_4`$ through the type of $`v`$ is possible, then also $`t\le\lfloor m^2/4\rfloor`$.

*Proof.* Both ends of an edge inside $`N(v)`$ are such neighbours, and $`v`$ is one more neighbour of each. The second part is Mantel's theorem. ∎

**Lemma 6.** A jam with three members of sizes $`a_1,a_2,a_3`$ has at least

```math
m_3=\min\bigl(y_1y_2+y_1y_3+y_2y_3+x_1y_1+x_2y_2+x_3y_3+\min(x_1x_2,x_1x_3,x_2x_3)\bigr)
```

edges, over integers $`x_i,y_i\ge0`$ with $`x_1+y_2+y_3=a_1`$, $`x_2+y_1+y_3=a_2`$, $`x_3+y_1+y_2=a_3`$.

*Proof.* Let $`X_i`$ be the set of colours only in member $`i`$, and $`Y_i`$ the set of those in exactly the other two; no colour is in all three. Two colours that together meet all members are adjacent, which gives the products $`y_iy_j`$ and $`x_iy_i`$. Every triple in $`X_1\times X_2\times X_3`$ contains an edge. If $`e_{ij}`$ is the number of edges between $`X_i`$ and $`X_j`$ and all $`x_i>0`$, counting triples gives $`\frac{e_{12}}{x_1x_2}+\frac{e_{13}}{x_1x_3}+\frac{e_{23}}{x_2x_3}\ge1`$, so $`e_{12}+e_{13}+e_{23}\ge\min(x_1x_2,x_1x_3,x_2x_3)`$. ∎

**The certificate.** Each colour $`v`$ gives a *column*: its type and the multiset of the labels (type of $`u`$, $`x_{uv}`$) of its neighbours $`u`$. Only columns that pass Lemmas 2 to 5 can occur. Over all colours, $`\sum D_v=2M`$ and $`\sum r_v=bN`$. For two different types $`\alpha,\beta`$ and each $`x`$, the labels $`(\beta,x)`$ at colours of type $`\alpha`$ and the labels $`(\alpha,x)`$ at colours of type $`\beta`$ count the same edges. A certificate for $`(M,N)`$ consists of integers $`y_0`$, $`y_1`$ and $`y_{\alpha\beta x}=-y_{\beta\alpha x}`$ such that

```math
y_0D+y_1r+\sum_{\text{labels }(\beta,x)}y_{\alpha\beta x}\le0\quad\text{for every possible column of type }\alpha=(D,r),\qquad 2My_0+bNy_1>0 .
```

Adding the inequalities over all colours of a normalised jam would give $`0<2My_0+bNy_1\le0`$. So a certificate excludes the pair $`(M,N)`$.

## 4. The program

`python3 check.py` (Python 3 and g++ with OpenMP, about two minutes; last line: ALL CHECKS PASSED) checks Theorem A for $`b\le266`$, that the 72 pairs are all the remaining pairs, and one certificate for each, with 9 more for the smaller statements in Lemma 4(e).

- Every excluded type, value $`x_{uv}`$, triangle, $`K_4`$ and column needs a witness in the certificate file; a missing witness is an error. Powers of 2 are bounded by integers rounded in the safe direction (`exact.py`). No floating point is used.
- `dp.cpp` finds the largest left side over all possible columns by dynamic programming in integers. When there are at most 300,000 columns, `check.py` also lists them all in plain Python and compares.

A second program, written separately from the statements above, confirmed all the certificates and their lists of columns without using the witnesses stored in them.

## 5. Status

Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. Everything rests on Theorem 4 of proof.md. The values $`b=17,18,19`$ are the first open ones.

## References

- [ACK] N. Alon, S. Cambie, R. J. Kang, *Asymmetric list sizes in bipartite graphs*, Annals of Combinatorics 25 (2021), arXiv:2004.07457.
- [FK] Z. Füredi, I. Kantor, *List colorings with distinct list sizes, the case of complete bipartite graphs*, arXiv:1111.0234.
- [Z] D. G. Zhu, *Coloring bipartite graphs with semi-small list size*, Annals of Combinatorics 27 (2023), 469–491, arXiv:2008.06040.
