# Lists of size 2 against lists of size b in bipartite graphs: a sharp inequality

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

A bipartite graph with sides $`X`$ and $`Y`$ is $`(2,b)`$-choosable if it has a proper colouring from the lists whenever every vertex of $`X`$ has a list of 2 colours and every vertex of $`Y`$ a list of $`b`$ colours [ACK].

**Theorem 1.** If the complete bipartite graph with $`M`$ vertices on the side with lists of size 2 and $`N`$ vertices on the side with lists of size $`b`$ is not $`(2,b)`$-choosable, then

```math
M\,\log_2 N \;\ge\; b^2 .
```

The constant 1 cannot be improved: for all $`k,t\ge 1`$ the graph with $`M=kt^2`$, $`N=2^k`$ is not $`(2,kt)`$-choosable, and there $`M\log_2 N=b^2`$.

Equivalently: let $`G`$ be a graph with $`M\ge1`$ edges and $`\mathcal F`$ a family of $`N`$ sets of $`b`$ vertices each. If $`N<2^{b^2/M}`$, then some independent set of $`G`$ meets every member of $`\mathcal F`$.

**Relation to earlier work.** Zhu [Z] writes $`\xi_m(2)`$ for the infimum of $`M\ln N/b^2`$ over all complete bipartite graphs that are not $`(2,b)`$-choosable, proves $`\tfrac12\ln 3\le\xi_m(2)\le\ln 2`$ (Theorem 1.8; Corollary 1.9 is the statement above with $`3^{b^2/2M}`$ in place of $`2^{b^2/M}`$), and conjectures $`\xi_m(2)=\ln 2`$ (Conjecture 4.12). Theorem 1 proves this conjecture. The examples showing sharpness are those of Füredi and Kantor [FK, Lemma 1]. I know of no earlier proof of the conjecture.

**Corollary 2.** Let $`n(2,b)`$ be the least number of vertices of a bipartite graph that is not $`(2,b)`$-choosable. For every $`b\ge1`$

```math
\min_{M\ge1}\Big(M+\big\lceil 2^{b^2/M}\big\rceil\Big)\;\le\; n(2,b)\;\le\;\min_{1\le k\le b}\Big(2^k+b_1^2+\dots+b_k^2\Big),
```

where $`b=b_1+\dots+b_k`$ with the $`b_i`$ as equal as possible. Hence $`n(2,b)=\big(\tfrac12+o(1)\big)\,b^2/\log_2 b`$. The two sides agree, and so give $`n(2,b)`$ exactly, for the following $`b\le 60`$:

| $`b`$ | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 12 | 13 | 16 | 20 | 24 | 25 | 36 | 41 | 42 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $`n(2,b)`$ | 3 | 6 | 9 | 12 | 20 | 25 | 30 | 35 | 52 | 59 | 80 | 112 | 148 | 157 | 280 | 345 | 358 |

This is the mixed form, with lists of 2 on one side, of the numbers $`n(k)`$ of Erdős, Rubin and Taylor [ERT] (Erdős problem 629), where all lists have size $`k`$; $`n(2)=n(2,2)=6`$.

## 2. Jams

Let $`G`$ be a finite simple graph on a set $`V`$ of colours and $`\mathcal R`$ a finite family (repetitions allowed) of subsets of $`V`$. Call $`(G,\mathcal R)`$ a *jam* if every independent set $`I`$ of $`G`$ is disjoint from some $`S\in\mathcal R`$.

**Lemma 3.** If a bipartite graph with lists of size 2 on $`X`$ and of size $`b`$ on $`Y`$ has no proper colouring from its lists, then the distinct 2-lists, as edges of a graph $`G`$ on the colours, and the $`b`$-lists, as $`\mathcal R`$, form a jam. Conversely the lists given by a jam cannot be used to colour the complete bipartite graph whose two sides are the edges and the members of $`\mathcal R`$.

*Proof.* If an independent set $`I`$ meets every $`b`$-list, colour each vertex of $`Y`$ with a colour of its list in $`I`$, and each vertex of $`X`$ with a colour of its list outside $`I`$, which exists since $`I`$ contains no edge. This is a proper colouring. Conversely, in a proper colouring of the complete bipartite graph let $`I`$ be the set of colours used on $`Y`$. No 2-list lies inside $`I`$, because its vertex has a colour not used on $`Y`$; and $`I`$ meets every $`b`$-list. So $`(G,\mathcal R)`$ is not a jam. ∎

For weights $`w:V\to[0,\infty)`$ put $`w(S)=\sum_{v\in S}w_v`$ and $`Q(w)=\sum_{uv\in E(G)}w_uw_v`$.

**Theorem 4.** For every jam $`(G,\mathcal R)`$ and all weights $`w\ge0`$,

```math
F(w):=2^{Q(w)}\sum_{S\in\mathcal R}4^{-w(S)}\;\ge\;1 .
```

**Theorem 1 follows.** By Lemma 3 the lists give a jam with $`M'\le M`$ edges and $`N`$ sets of size $`b`$. Here $`M'\ge1`$, since otherwise the set of all colours is independent and meets every list. Take $`w_v=b/M'`$ for all $`v`$: then $`N\,2^{b^2/M'}4^{-b^2/M'}\ge1`$, so $`N\ge2^{b^2/M'}\ge2^{b^2/M}`$. For the sharpness take $`k`$ disjoint copies of $`K_{t,t}`$ as $`G`$, and as $`\mathcal R`$ the $`2^k`$ sets that consist of one side of each copy. An independent set misses one side of each copy, so this is a jam. ∎

## 3. Proof of Theorem 4

Suppose the theorem fails and take a counterexample with the fewest colours. If $`V=\emptyset`$ then $`\emptyset\in\mathcal R`$ and $`F=1\cdot|\mathcal R|\ge1`$. So $`V\ne\emptyset`$, and $`F(w^0)<1`$ for some $`w^0\ge0`$.

**Step 0: an interior minimum.** Fix $`B\ge3`$ with $`w^0\in[0,B]^V`$ and let $`w`$ minimise $`F`$ on $`[0,B]^V`$; so $`F(w)<1`$. Write $`d_v=\sum_{u\sim v}w_u`$, let $`\pi`$ be the probability distribution on $`\mathcal R`$ with $`\pi(S)`$ proportional to $`4^{-w(S)}`$, and $`\pi_v=\pi(v\in S)`$. Then

```math
\frac{\partial}{\partial w_v}\log_2F=d_v-2\pi_v .
```

Let $`J=\{v:w_v=B\}`$. For $`v\in J`$ the derivative is $`\le0`$, so $`d_v\le2`$; hence no two vertices of $`J`$ are adjacent. Suppose $`J\neq\emptyset`$. Let $`N(J)`$ be the set of neighbours of $`J`$, $`G'=G-J-N(J)`$ and $`\mathcal R'=\{S\setminus N(J):S\in\mathcal R,\ S\cap J=\emptyset\}`$ (a family, with repetitions kept). This is a jam: if $`I'`$ is independent in $`G'`$ then $`I'\cup J`$ is independent in $`G`$, so it is disjoint from some $`S\in\mathcal R`$, and $`S\setminus N(J)\in\mathcal R'`$ is disjoint from $`I'`$. By minimality its function $`F'`$ is $`\ge1`$. Every vertex of $`N(J)`$ has a neighbour in $`J`$, so $`Q(w)\ge Q'(w)+B\,w(N(J))`$. Also $`w(S)\le w(S\setminus N(J))+w(N(J))`$. Therefore $`F(w)\ge2^{(B-2)w(N(J))}F'(w)\ge1`$, a contradiction. So $`J=\emptyset`$.

Let $`P=\{v:w_v>0\}`$. Every $`v\in P`$ is an interior point of its interval, so

```math
d_v=2\pi_v\le2\qquad(v\in P).\tag{1}
```

If $`P=\emptyset`$ then $`F(w)=|\mathcal R|\ge1`$ (a jam has $`\mathcal R\neq\emptyset`$). So $`P\ne\emptyset`$.

**Step 1: no triangles.** The set $`P`$ contains no triangle of $`G`$. To see this, let $`z`$ be a real vector supported on $`P`$. The function $`s\mapsto\ln F(w+sz)`$ has a local minimum at $`s=0`$, and its second derivative there is $`2\ln2\cdot Q(z)+(2\ln2)^2\mathrm{Var}_\pi(z(S))\ge0`$. For adjacent $`u,v\in P`$ take $`z_u=1`$, $`z_v=-1`$ and $`z=0`$ elsewhere. Then $`Q(z)=-1`$, so $`\mathrm{Var}_\pi(z(S))\ge1/(2\ln2)>0.72`$. As $`z(S)\in\{-1,0,1\}`$, the variance is at most $`\pi(\text{exactly one of }u,v\text{ lies in }S)`$, which is therefore more than $`0.72`$. In a triangle these three probabilities would add up to more than $`2.16`$; but for every $`S`$ at most two of the three events occur.

**Step 2: painting one colour blue.** Let $`v\in P`$, let $`N(v)`$ be its set of neighbours, and let $`e_v`$ be the sum of $`w_xw_y`$ over all edges $`xy`$ with at least one end in $`N(v)`$. As in Step 0, $`\big(G-v-N(v),\ \{S\setminus N(v):S\in\mathcal R,\ v\notin S\}\big)`$ is a jam. Its function is $`\ge1`$ by minimality. The edges of $`G`$ that are lost are exactly those with an end in $`N(v)`$, so this says

```math
1\;\le\;F(w)\,2^{-e_v}A_v,\qquad A_v:=\mathbb E_\pi\Big[\mathbf 1_{v\notin S}\,4^{w(S\cap N(v))}\Big].\tag{2}
```

So it is enough to find one $`v\in P`$ with $`A_v\le2^{e_v}`$: then $`F(w)\ge1`$, a contradiction. We use three facts. First, $`0\le w(S\cap N(v))\le d_v`$. Second, $`\pi(v\notin S)=1-d_v/2`$ by (1). Third, by Step 1 no edge with positive weight product lies inside $`N(v)`$, so $`e_v=\sum_{u\sim v}w_ud_u`$, and by (1)

```math
\mathbb E_\pi\big[w(S\cap N(v))\big]=\sum_{u\sim v}w_u\pi_u=\tfrac12e_v .\tag{3}
```

(Only $`u\in P`$ contribute to these sums.)

**Step 3: a colour of small degree.** Suppose some $`v\in P`$ has $`d_v\le1`$. Write $`d=d_v`$, $`e=e_v`$, $`x=1-d/2`$. If $`d=0`$, then $`A_v=\pi(v\notin S)=1\le2^{e}`$. Let $`0<d\le1`$. By convexity $`4^s\le1+(4^d-1)s/d`$ on $`[0,d]`$, so

```math
A_v\le x+\frac{4^d-1}{d}\,T,\qquad T=\mathbb E_\pi\big[\mathbf 1_{v\notin S}\,w(S\cap N(v))\big]\le\min\big(\tfrac e2,\,xd\big).
```

(a) $`e\ge d(2-d)`$. Then $`A_v\le x4^d`$. The function $`f(d)=1-d^2-\log_2(2-d)`$ has $`f(0)=f(1)=0`$ and $`f''(d)=-2+\frac1{(2-d)^2\ln2}<0`$ on $`[0,1]`$, so $`f\ge0`$ there. This says $`x4^d\le2^{d(2-d)}`$, and $`2^{d(2-d)}\le2^e`$.

(b) $`e=\theta d(2-d)`$ with $`0\le\theta<1`$. As $`\frac e{2d}=\theta x`$, we get $`A_v\le x\big(1+\theta(4^d-1)\big)`$. Put $`m=4^d-1`$, $`p=d(2-d)\ln2`$ and

```math
h(\theta)=\ln x+\ln(1+\theta m)-\theta p ;
```

we need $`h(\theta)\le0`$ on $`[0,1]`$. The function $`h`$ is concave, $`h(0)=\ln x<0`$ and $`h(1)\le0`$ by (a). If $`h'(1)\ge0`$, then $`h`$ is increasing on $`[0,1]`$ and $`h\le h(1)\le0`$.

First, $`h'(1)=1-4^{-d}-d(2-d)\ln2\ge0`$ for $`d\in[0.8,1]`$. Indeed its derivative in $`d`$ is $`2\ln2\,\big(4^{-d}-(1-d)\big)`$; the bracket is convex in $`d`$ with minimum where $`4^{-d}\ln4=1`$, that is at $`d<0.24`$, and it is positive at $`d=0.8`$, so the derivative is positive on $`[0.8,1]`$; and at $`d=0.8`$ the value of $`h'(1)`$ exceeds $`0.004`$.

Now let $`h'(1)<0`$; so $`d<0.8`$. Put $`r=m/p`$. Then $`r\ge1`$, because $`4^d-1\ge d\ln4\ge p`$; and $`h'(1)=m/4^d-p<0`$ gives $`r<4^d`$. The maximum of $`\ln x+\ln(1+\theta m)-\theta p`$ over all real $`\theta>-1/m`$ is $`\ln x+\ln r-1+\frac1r`$. Since $`\ln r+\frac1r`$ is increasing for $`r\ge1`$, with $`z=d\ln4`$ we get

```math
h\le\ln x+g,\qquad g=z-1+e^{-z}.
```

On the other side $`-\ln x=-\ln(1-\tfrac d2)\ge\frac d2+\frac{d^2}8`$. If $`d\le0.4`$, then $`g\le\frac{z^2}2\le0.961\,d^2\le\frac d2`$. If $`0.4\le d\le0.8`$, then, as $`g`$ is convex in $`d`$, vanishes at $`d=0`$ and is less than $`0.44`$ at $`d=0.8`$, we have $`g\le0.55\,d\le\frac d2+\frac{d^2}8`$. So $`h\le0`$ in both cases.

Hence $`A_v\le2^{e_v}`$.

**Step 4: no colour of small degree.** Suppose every $`v\in P`$ has $`d_v>1`$. By (3) and symmetry,

```math
\sum_{v\in P}w_ve_v=\sum_{v\in P}w_v\sum_{u\sim v}w_ud_u=\sum_{u\in P}w_ud_u^2 ,
```

so some $`v\in P`$ has $`e_v\ge d_v^2`$. Let $`d=d_v\in(1,2]`$. If $`d=2`$, then $`\pi(v\notin S)=0`$ and $`A_v=0`$. Otherwise $`A_v\le(1-\tfrac d2)4^d`$, and $`(1-\tfrac d2)4^d\le2^{d^2}`$ because, with $`y=d-1\in(0,1)`$, this says $`\log_2(1-y)\le y^2`$. So $`A_v\le2^{e_v}`$.

In every case (2) gives $`F(w)\ge1`$, a contradiction. ∎

## 4. Proof of Corollary 2

*Lower bound.* Add the missing edges to a graph that is not $`(2,b)`$-choosable; it becomes a complete bipartite graph that is not $`(2,b)`$-choosable. By Theorem 1 its sides satisfy $`N\ge2^{b^2/M}`$. (Here $`M\ge1`$: with no lists of size 2 a colouring always exists.)

*Upper bound.* Take disjoint graphs $`K_{b_1,b_1},\dots,K_{b_k,b_k}`$ and the $`2^k`$ sets consisting of one side of each; these have $`b`$ elements and form a jam, as in Section 2. Use Lemma 3.

*Asymptotics.* With $`s=b^2/M`$ the lower bound is at least $`\min_{s>0}\big(b^2/s+2^s\big)`$. Let $`\varepsilon>0`$. If $`s\le(2+\varepsilon)\log_2b`$, the first term is at least $`b^2/((2+\varepsilon)\log_2b)`$; otherwise the second is at least $`b^{2+\varepsilon}`$. For the upper bound take, for large $`b`$, $`k=\lfloor2\log_2b-2\log_2\log_2b\rfloor`$: then $`2^k\le b^2/(\log_2b)^2`$ and $`\sum b_i^2\le b^2/k+k`$.

*Table.* Both sides are finite computations with integers: $`M+\lceil2^{b^2/M}\rceil`$ needs to be examined only for $`M`$ below the upper bound, and $`N\ge2^{b^2/M}`$ means $`N^M\ge2^{b^2}`$. The script `check.py` does this (Python 3, no packages, a few seconds). ∎

**Theorem 5.** For $`k\ge2`$ let $`t`$ be the integer nearest to $`\tau=\sqrt{2^k\ln2}`$. Then $`n(2,kt)=2^k+kt^2`$.

*Proof.* Let $`b=kt`$. The upper bound is Corollary 2. For the lower bound it is enough, since $`M+N`$ is an integer, to show for all real $`y>0`$ (where $`M=k^2t^2/y`$) that

```math
D:=\Big(2^y+\frac{k^2t^2}y\Big)-\big(2^k+kt^2\big)>-1 .
```

Write $`c=\frac{\ln2}2`$ and note $`2^k=\tau^2/\ln2`$ and $`|t-\tau|\le\frac12`$; also $`\tau\ge\sqrt{4\ln2}>1.66`$.

Case $`y=k+s`$, $`s\ge0`$. Here $`2^y-2^k\ge\frac{\tau^2}{\ln2}\big(s\ln2+\tfrac12(s\ln2)^2\big)=\tau^2s+c\tau^2s^2`$ and $`\frac{k^2t^2}y-kt^2=-t^2\frac{ks}{k+s}\ge-t^2s`$. As $`t^2-\tau^2\le\tau+\frac14`$, we get $`D\ge c\tau^2s^2-(\tau+\tfrac14)s\ge-\frac{(1+1/(4\tau))^2}{4c}=-\frac{(1+1/(4\tau))^2}{2\ln2}>-1`$, because $`(1+0.151)^2<1.33<2\ln2`$.

Case $`y=k-q`$, $`0<q<k`$. From $`\tanh a\le a`$ with $`a=\frac{q\ln2}2`$ we get $`1-2^{-q}\le\frac{q\ln2}{1+cq}`$, so $`2^k-2^y\le\frac{\tau^2q}{1+cq}`$. Also $`\frac{k^2t^2}y-kt^2=t^2\frac{kq}{k-q}\ge t^2q\ge(\tau-\tfrac12)^2q`$. So $`D\ge(\tau-\tfrac12)^2q-\frac{\tau^2q}{1+cq}`$, and $`D>-1`$ follows from

```math
c(\tau-\tfrac12)^2q^2-\big(\tau-\tfrac14-c\big)q+1>0 .
```

The discriminant is negative, because $`\tau-\frac14-c<\tau-0.59`$ and $`2\sqrt c\,(\tau-\frac12)>1.17(\tau-\frac12)`$, and $`1.17(\tau-\tfrac12)-(\tau-0.59)=0.17\tau+0.005>0`$. ∎

## 5. Status

The proofs of Theorems 1, 4 and 5 are by hand. The proofs use the computer only for the table; `check.py` also tests Theorem 5 for $`k\le8`$ and Theorem 4 numerically on random examples. Not peer reviewed; no human expert has read the proof yet.

**Lean.** Theorem 1 with its sharpness, and Theorem 4, are proved in Lean 4 (version 4.36.0, with Mathlib) in [lean/TwoLists.lean](lean/TwoLists.lean), without `sorry` and with the three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `weighted_jam` is Theorem 4;
- `two_lists_bound` is the inequality of Theorem 1, for lists $`A_1,\dots,A_M`$ of 2 natural numbers and $`B_1,\dots,B_N`$ of $`b`$ natural numbers for which there is no choice of $`f_i\in A_i`$, $`g_j\in B_j`$ with all $`f_i\ne g_j`$;
- `two_lists_sharp` gives such lists with $`M=kt^2`$, $`N=2^k`$, $`b=kt`$.

[lean/Check.lean](lean/Check.lean) states the three theorems again and prints the axioms. The Lean proof differs from Section 3 in small steps: the box is $`[0,2]^V`$, and Step 1 compares $`F`$ at two points in place of a second derivative. Corollary 2, the table and Theorem 5 are not formalised.

## References

- [ACK] N. Alon, S. Cambie, R. J. Kang, *Asymmetric list sizes in bipartite graphs*, Annals of Combinatorics 25 (2021), arXiv:2004.07457.
- [ERT] P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Congressus Numerantium 26 (1980), 125–157.
- [FK] Z. Füredi, I. Kantor, *List colorings with distinct list sizes, the case of complete bipartite graphs*, arXiv:1111.0234.
- [Z] D. G. Zhu, *Coloring bipartite graphs with semi-small list size*, Annals of Combinatorics 27 (2023), 469–491, arXiv:2008.06040.
