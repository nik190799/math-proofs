# Lists of 2 colours against six lists of b colours

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

Let $`m(N,b)`$ be the least $`M`$ for which the complete bipartite graph $`K_{M,N}`$ is not $`(2,b)`$-choosable: it cannot always be coloured from lists of 2 colours on the side with $`M`$ vertices and lists of $`b`$ colours on the side with $`N`$ vertices.

**Theorem 1.** For every $`b\ge1`$

```math
m(6,b)\;\ge\;\Big\lceil \frac{3b^2}{7}\Big\rceil ,
```

with equality if $`b`$ is not $`2`$ or $`5`$ modulo $`7`$. In the two remaining classes $`m(6,b)\le\lceil 3b^2/7\rceil+1`$.

So the constant $`3/7`$ is exact. The proof is by hand up to one certificate, which a program checks in exact arithmetic in a few seconds.

**Relation to earlier results.** The inequality $`M\log_2N\ge b^2`$ of [proof.md](../proof.md) gives $`0.387\,b^2`$ for $`N=6`$. For four and five long lists the answer is $`\lceil b^2/2\rceil`$, see [five-lists.md](../five-lists/five-lists.md). I know of no earlier statement of the case $`N=6`$. For $`N=7`$ see [seven-lists.md](../seven-lists/seven-lists.md).

**Upper bound.** Let $`2s+t=b`$ with integers $`s,t\ge0`$. Take the disjoint union of the complete tripartite graph with parts $`P_1,P_2,P_3`$ of size $`s`$ and $`K_{t,t}`$ with sides $`R_1,R_2`$, and the six sets $`P_i\cup P_j\cup R_k`$. An independent set meets at most one $`P_i`$ and at most one $`R_k`$, so it misses one of the six sets. By Lemma 3 of [proof.md](../proof.md) this gives $`m(6,b)\le 3s^2+t^2`$, and

```math
3s^2+(b-2s)^2=\frac{3b^2}7+7\Big(s-\frac{2b}7\Big)^2 .
```

Let $`s`$ be the integer nearest to $`2b/7`$ and $`k=7\,|s-2b/7|\in\{0,1,2,3\}`$. The number of edges is $`(3b^2+k^2)/7`$. For $`k\le2`$ this is $`\lceil3b^2/7\rceil`$. The case $`k=3`$ is $`b\equiv2,5`$ modulo $`7`$ and gives one more. (For $`b=2`$ the value is $`2=\lceil12/7\rceil`$ all the same, by two disjoint edges and four different sets. The first case left open is $`b=5`$: 11 or 12.)

## 2. Weighted jams with fewer members

A graph with $`N`$ sets of vertices $`S_1,\dots,S_N`$ (the *members*) is a *jam* if every independent set is disjoint from some $`S_i`$. The *type* of a vertex $`v`$ is $`A_v=\{i:v\in S_i\}`$, and $`[N]=\{1,\dots,N\}`$. So the condition is

```math
\text{no independent set } I \text{ has } \bigcup_{v\in I}A_v=[N]. \tag{J}
```

With weights $`x_v\ge0`$ put $`w(S)=\sum_{v\in S}x_v`$ and $`Q(x)=\sum_{uv\in E}x_ux_v`$. A *weighted jam* has $`w(S_i)=1`$ for all $`i`$. Let $`f(N)`$ be the infimum of $`Q`$ over weighted jams with $`N`$ members. A jam with $`M`$ edges and sets of size $`b`$ gives, with weights $`1/b`$, that $`M\ge f(N)\,b^2`$. So we have to prove $`f(6)\ge\tfrac37`$. Write $`N(v)`$ for the set of neighbours, $`N(I)=\bigcup_{v\in I}N(v)`$ and $`d_v=w(N(v))`$.

**Lemma 1.** From any weighted graph with types satisfying (J) one gets another with the same $`w(S_i)`$, with $`Q`$ not larger, with no more vertices, with positive weights and with distinct types that are nonempty and not $`[N]`$. If a weight is 0, a type is empty or two types coincide, the number of vertices drops.

*Proof.* As for Lemma 1 of [five-lists.md](../five-lists/five-lists.md); that proof does not use the values $`w(S_i)=1`$. ∎

**Lemma 2.** The infimum $`f(N)`$ is attained. If (J) holds, $`x\ge0`$ and $`w(S_i)\ge c\ge0`$ for all $`i`$, then $`Q(x)\ge c^2f(N)`$.

*Proof.* Scale to $`c=1`$ and use Lemma 2 of [five-lists.md](../five-lists/five-lists.md). ∎

**Lemma 3.** Let $`I\neq\emptyset`$ be independent in a graph with (J), let $`U`$ be the union of its types and $`a=N-|U|`$. If $`a=1`$ and $`i\notin U`$, then $`S_i\subseteq N(I)`$. If $`a\ge2`$, then $`G-N(I)`$ with the members $`S_i\setminus N(I)`$, $`i\notin U`$, satisfies (J). Hence, if all $`w(S_i)=1`$ and $`w(N(I))\le1`$, then $`Q(G-N(I))\ge f(a)\,(1-w(N(I)))^2`$.

*Proof.* Let $`I'`$ be independent in $`G-N(I)`$. Then $`I\cup I'`$ is independent, so it misses some $`S_i`$, necessarily with $`i\notin U`$. For $`a=1`$ and $`I'=\{v\}`$ with $`v\in S_i\setminus N(I)`$ this is a contradiction. The remaining members have weight at least $`1-w(N(I))`$; use Lemma 2. ∎

**Lemma 4.** Let $`N=3`$, let (J) hold, $`x\ge0`$ and $`m_i=w(S_i)`$, arbitrary. Then

```math
Q\ \ge\ \tfrac12(m_1m_2+m_1m_3+m_2m_3)-\tfrac14(m_1^2+m_2^2+m_3^2).
```

*Proof.* By Lemma 1 there is at most one vertex for each type: weights $`s_i`$ for $`\{i\}`$ and $`p_{ij}`$ for $`\{i,j\}`$, zero if absent. By (J), two different pairs are adjacent, and $`\{i,j\}`$ is adjacent to $`\{k\}`$. Expanding, the right side equals

```math
p_{12}p_{13}+p_{12}p_{23}+p_{13}p_{23}+p_{12}s_3+p_{13}s_2+p_{23}s_1+R,\qquad R=\tfrac12(s_1s_2+s_1s_3+s_2s_3)-\tfrac14(s_1^2+s_2^2+s_3^2).
```

If some $`s_i=0`$, say $`s_3=0`$, then $`R=-\tfrac14(s_1-s_2)^2\le0`$. Otherwise (J) gives an edge among the singles, say between $`\{1\}`$ and $`\{2\}`$, and $`s_1s_2-R=\tfrac14(s_1+s_2-s_3)^2\ge0`$. ∎

**Lemma 5.** $`f(2)\ge1`$, $`f(3)\ge\tfrac34`$, $`f(4)\ge\tfrac12`$, $`f(5)\ge\tfrac{27}{64}`$.

*Proof.* For $`N=2`$ no vertex is in both members and all pairs between them are edges, so $`Q\ge1`$. For $`N=3`$ take $`m_i=1`$ in Lemma 4. Let $`N=4,5`$. We have $`Q>0`$, since otherwise the vertices of positive weight form an independent set that meets every $`S_i`$. Theorem 4 of [proof.md](../proof.md) with the weights $`x/Q`$ gives $`2^{1/Q}\,N\,4^{-1/Q}\ge1`$, so $`Q\ge1/\log_2N`$; and $`5^{27}\le2^{64}`$. ∎

## 3. A minimiser for six members

Suppose $`q:=f(6)\lt\theta:=\tfrac37`$. Let $`n`$ be the least number of vertices of a weighted jam with $`N=6`$ and $`Q=q`$.

**Lemma 6.** There is a minimiser with $`n`$ vertices, positive weights and distinct types, nonempty and not $`[6]`$, in which any two vertices with disjoint types are adjacent.

*Proof.* By Lemma 1 every minimiser with $`n`$ vertices has all these properties except possibly the last. There are finitely many typed graphs, and for each of them the minimising weights form a compact set. So one of the minimisers with $`n`$ vertices has the largest value of $`\Phi=\sum_vx_v|A_v|^2`$. Suppose that in it $`T,U`$ are not adjacent and have disjoint types. Add a vertex $`c`$ of type $`A_T\cup A_U`$ adjacent exactly to $`N(T)\cup N(U)`$. If $`I`$ is independent and contains $`c`$, then $`(I\setminus\{c\})\cup\{T,U\}`$ is independent in the old graph and has at least the same union of types. So (J) holds, and $`A_T\cup A_U\neq[6]`$. Take $`s=\min(x_T,x_U)`$ away from $`T`$ and from $`U`$ and give weight $`s`$ to $`c`$. The types are disjoint, so no $`w(S_i)`$ changes. There are no edges among $`T,U,c`$, so $`Q`$ changes by exactly

```math
s\,w(N(T)\cup N(U))-s\,d_T-s\,d_U=-s\,w(N(T)\cap N(U))\le0 .
```

So this is again a minimiser. Now $`T`$ or $`U`$ has weight 0 and can be deleted, so there are at most $`n`$ vertices, hence exactly $`n`$. But $`\Phi`$ has grown by $`2s|A_T||A_U|>0`$, a contradiction. ∎

Fix this minimiser. A vertex is now named by its type, and $`T\sim U`$ means that they are adjacent. For $`\lambda\in\mathbb R^6`$ write $`\lambda(A)=\sum_{i\in A}\lambda_i`$.

**Lemma 7.** There is one $`\lambda\ge0`$ with $`\sum_i\lambda_i=2q`$ such that $`d_T=\lambda(T)`$ for all vertices $`T`$, and $`w(N(T)\cap N(U))\le\lambda(T\cap U)`$ for all pairs of distinct non-adjacent vertices $`T,U`$.

*Proof.* For each such pair add a vertex $`c_{TU}`$ of type $`T\cup U`$ and weight 0, adjacent to $`N(T)\cup N(U)`$, and make all new vertices adjacent to each other. An independent set contains at most one new vertex, and replacing it by $`T,U`$ shows (J). By Lemma 2, $`x`$ (extended by 0) minimises $`Q`$ on $`\{x\ge0,\ w(S_i)\ge1\}`$ for the large graph. By the Karush–Kuhn–Tucker conditions there is $`\lambda\ge0`$ with $`w(N(v))\ge\lambda(A_v)`$ for every vertex $`v`$, with equality if $`x_v>0`$. The old vertices have positive weight, so $`d_T=\lambda(T)`$, and $`2q=\sum_Tx_Td_T=\sum_i\lambda_iw(S_i)=\sum_i\lambda_i`$. At $`c_{TU}`$ we get $`d_T+d_U-w(N(T)\cap N(U))\ge\lambda(T\cup U)`$, and $`\lambda(T)+\lambda(U)-\lambda(T\cup U)=\lambda(T\cap U)`$. ∎

**Lemma 8.** (a) Every vertex $`T`$ has $`1\le|T|\le4`$. (b) $`d_T=\lambda(T)\le2q\lt1`$. (c) If $`T\ne U`$ are not adjacent and $`a=6-|T\cup U|`$, then $`w(N(T)\cup N(U))\ge c_a`$, where $`c_1=1`$, $`c_2=\tfrac{353}{1024}`$, $`c_3=\tfrac{249}{1024}`$, $`c_4=\tfrac{75}{1024}`$.

*Proof.* (b) is clear. (a) If $`|T|=5`$, Lemma 3 with $`I=\{T\}`$ gives $`d_T\ge1`$. (c) By (J) and $`|T\cup U|\ge2`$ we have $`1\le a\le4`$. For $`a=1`$ use Lemma 3. For $`a\ge2`$ suppose $`w(N(T)\cup N(U))\lt c_a`$. Let $`\varphi_2=1`$, $`\varphi_3=\tfrac34`$, $`\varphi_4=\tfrac12`$ be the bounds of Lemma 5. Then $`\theta>q>\varphi_a(1-c_a)^2`$ by Lemma 3, but the constants satisfy $`\varphi_a(1-c_a)^2\ge\tfrac37`$. ∎

## 4. The linear system

Let $`\mathcal T`$ be the 56 types of size 1 to 4, and $`x_T=0`$ for types that do not occur. For types and prescribed adjacencies $`e`$ let $`[e]`$ be 1 if the types occur with exactly these adjacencies and 0 otherwise. A *monomial* is one of

```math
1,\ \lambda_i,\ \lambda_i\lambda_j,\ x_T,\ x_T\lambda_i,\ x_T\lambda_i\lambda_j,\ x_Tx_U[e],\ x_Tx_U[e]\lambda_i,\ x_Tx_Ux_V[e].
```

Equal types mean the same vertex: they are not adjacent and have the same neighbours. A pattern is *impossible* if it breaks this rule, if it contains two different non-adjacent types that are disjoint or have union $`[6]`$, or if it has three pairwise non-adjacent types with union $`[6]`$. By (J) and Lemma 6, impossible monomials are 0. A product $`m\cdot x_V`$ is the sum of the monomials over all adjacencies of $`V`$ to the types in $`m`$.

A permutation of the members takes the minimiser and $`\lambda`$ to a minimiser and a $`\lambda`$ with the same properties. For a monomial $`m`$ let $`y(m)`$ be the average of its value over the 720 permutations. Then $`y(m)\ge0`$, $`y(1)=1`$, and $`y(m)`$ depends only on the orbit of $`m`$ and not on the order of its factors. There are 895 orbits of possible monomials. The following statements hold for each of the 720 copies, so they hold for the averages, and they are linear in $`y`$.

- **mass:** $`m\cdot(\sum_{V\ni i}x_V-1)=0`$, for all $`m`$ that can be multiplied by some $`x_V`$.
- **degree:** $`m\cdot(\sum_Vx_V[V\sim U]-\lambda(U))=0`$, for $`U`$ one of the types of $`m`$.
- **sum:** $`m\cdot(2\theta-\sum_i\lambda_i)\ge0`$, for $`m=1,\ \lambda_i,\ x_T,\ x_T\lambda_i,\ x_Tx_U[e]`$.
- **common:** $`x_Tx_U[T\not\sim U]\cdot(\lambda(T\cap U)-w(N(T)\cap N(U)))\ge0`$, for $`T\ne U`$ (Lemma 7).
- **union:** $`x_Tx_U[T\not\sim U]\cdot(w(N(T)\cup N(U))-c_a)\ge0`$, for $`T\ne U`$ (Lemma 8).
- **paint:** $`x_T\cdot(Q(G-N(T))-\varphi_a(1-\lambda(T))^2)\ge0`$, with $`a=6-|T|\in\{2,\dots,5\}`$ and $`\varphi_5=\tfrac{27}{64}`$ (Lemmas 3, 5, 8).
- **paint3:** $`x_T\cdot(Q(G-N(T))-\tfrac12\sum_{i\lt j}m_im_j+\tfrac14\sum_im_i^2)\ge0`$ for $`|T|=3`$, with $`i,j\notin T`$ and $`m_i=w(S_i\setminus N(T))`$ (Lemmas 3, 4).

Here $`x_T\,Q(G-N(T))=\tfrac12\sum_{U,V}x_Tx_Ux_V[T\not\sim U,\,T\not\sim V,\,U\sim V]`$, and $`x_Tm_im_j`$ is the sum of $`x_Tx_Ux_V`$ over $`U\ni i`$, $`V\ni j`$ and all patterns with $`T\not\sim U`$, $`T\not\sim V`$.

**Squares.** Let $`r`$ be a nonnegative monomial and $`v`$ a real vector. Then the average of $`r\,vv^{\mathsf T}`$ is positive semidefinite. This is used for six matrices $`M_1,\dots,M_6`$:

- $`r=1`$ and $`v=(1;\lambda_1,\dots,\lambda_6;x_U)`$, where $`U`$ runs through $`\mathcal T`$ (order 63);
- $`r=x_T`$ for $`T=\{1\},\{1,2\},\{1,2,3\},\{1,2,3,4\}`$ and $`v=(1;\lambda_1,\dots,\lambda_6;x_U[U\sim T],x_U[U\not\sim T])`$ over the possible patterns (orders 88, 103, 108, 105);
- $`r=\lambda_1`$ and $`v=(1;x_U)`$, where $`U`$ runs through $`\mathcal T`$ (order 57).

Each entry is a sum of values $`y(m)`$.

## 5. The certificate

The file [cert6.json](cert6.json) contains rational numbers $`\mu_R`$ for 462 rows $`R`$ of the list above, some of them repeated (344 equalities, 118 inequalities), integer matrices $`B_k`$ and symmetric rational matrices $`Z_k`$ for $`k=1,\dots,6`$. Write $`L_R(y)`$ for the left side of row $`R`$. The program [verify6.py](verify6.py) checks, in integers and fractions only:

1. $`\mu_R\ge0`$ for every inequality, and $`\mu>0`$ for the row $`2\theta-\sum\lambda_i\ge0`$;
2. every $`Z_k`$ is positive definite: exact symmetric elimination has only positive pivots;
3. in the identity of linear forms

```math
\sum_R\mu_RL_R(y)+\sum_k\langle B_k^{\mathsf T}Z_kB_k,\,M_k\rangle=\sum_{o}c_o\,y_o
```

all 895 coefficients $`c_o`$ (one for each orbit) are $`\le0`$.

The program builds each $`L_R`$ and each $`M_k`$ from its description and checks the side conditions, for example $`\varphi_a(1-c_a)^2\ge\theta`$.

*End of the proof.* For the minimiser of Section 3 all rows hold, and $`\langle B_k^{\mathsf T}Z_kB_k,M_k\rangle=\mathrm{tr}(Z_kB_kM_kB_k^{\mathsf T})\ge0`$. As $`q\lt\theta`$, the row $`2\theta-\sum\lambda_i=2(\theta-q)`$ is strictly positive. So the left side of the identity is positive. The right side is $`\le0`$, since $`y\ge0`$. This contradiction proves $`f(6)\ge\tfrac37`$, and Theorem 1 follows because $`M`$ is an integer. ∎

Run `python3 verify6.py cert6.json` (Python 3, standard library only, about 10 seconds). The last line must be `VERIFIED: Q >= 3/7 for N = 6`. With a larger threshold, for example `python3 verify6.py cert6.json 429/1000`, it ends with NOT VERIFIED.

## 6. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. The proof uses Lemma 3 and Theorem 4 of [proof.md](../proof.md) and Lemmas 1 and 2 of [five-lists.md](../five-lists/five-lists.md), but not the computer search there.
