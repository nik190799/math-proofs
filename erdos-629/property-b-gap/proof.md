# How far the choice number problem sits above Property B

Let $`n(k)`$ be the least number of vertices of a bipartite graph that is not $`k`$-choosable ([Erdős problem 629](https://www.erdosproblems.com/629)), and let $`m(k)`$ be the least number of sets in a $`k`$-uniform family without property B, that is, a family in which every blue/red painting of the points makes some set one-coloured. Erdős, Rubin and Taylor [1] proved $`m(k)\le n(k)\le 2m(k)`$.

**Theorem.** For every $`k\ge 6`$,

```math
n(k)\ >\ m(k)+0.12\,\frac{2^k}{\sqrt{k\ln k}} .
```

As $`k\to\infty`$ the constant 0.12 can be replaced by any constant below $`1/\sqrt{8e}=0.2144\ldots`$

The best earlier bound I know of is $`n(k)>m(k)+(2^k/e-1)/k`$, by Plasma AI [2] (not peer reviewed). The new bound is larger by a factor of order $`\sqrt{k/\ln k}`$. The theorem as stated passes the earlier bound from $`k=33`$ on, and the table below does so from $`k=16`$ on. For $`k\le15`$ the method of the table gives less than the earlier bound. The new bound is still of lower order than $`m(k)`$ itself. It does not determine $`n(k)`$, and it does not change the known lower bounds for $`n(k)`$ alone (see [3]).

| $`k`$ | $`n(k)-m(k)`$ is more than | earlier bound |
|---|---|---|
| 16 | 1,522 | 1,506 |
| 18 | 5,648 | 5,357 |
| 20 | 21,163 | 19,287 |
| 24 | 301,826 | 257,166 |
| 30 | 16,841,390 | 13,166,918 |

## Set-up

Let $`A,B`$ be finite families of $`k`$-sets of colours. Call $`(A,B)`$ a **good pair** if every blue/red painting of the colours has an all-blue set in $`A`$ or an all-red set in $`B`$. Then $`n(k)`$ is the least value of $`|A|+|B|`$ over good pairs: a non-$`k`$-choosable bipartite graph may be completed to $`K_{a,b}`$; from a proper colouring paint red the colours used on the first side and blue all others; and from a painting without either kind of set, colour the first side with red colours and the second with blue ones.

**Lemma 1** (Plasma AI [2]). Let $`(A,B)`$ be a good pair and $`r=|A|+|B|-m(k)`$. If $`S\subseteq A`$ is a subfamily in which any two sets meet, then $`|S|\le r`$. The same holds for $`B`$. In particular every colour lies in at most $`r`$ sets of $`A`$ and at most $`r`$ sets of $`B`$.

*Proof.* If $`|S|>r`$, then $`(A\setminus S)\cup B`$ has fewer than $`m(k)`$ sets, so some painting makes none of them one-coloured. One-coloured sets of $`S`$ all have the same colour, since any two sets of $`S`$ meet. Swapping blue and red if necessary, that colour is red. Now no set of $`A`$ is all blue and no set of $`B`$ is all red, a contradiction. For $`B`$ exchange the roles of the colours. ∎

**Lemma 2** (a two-sided form of Pluhár's criterion [4]). If $`(A,B)`$ is a good pair, then for every linear order of the colours there are $`X\in A`$ and $`Y\in B`$ with $`X\cap Y=\{v\}`$, where $`v`$ is the last colour of $`X`$ and the first colour of $`Y`$. (The converse also holds, but is not used.)

*Proof.* Go through the colours in order and paint $`v`$ red if $`v`$ is the last colour of a set of $`A`$ whose other colours are all blue; otherwise paint it blue. No set of $`A`$ ends all blue. As the pair is good, some $`Y\in B`$ is all red. Let $`v`$ be its first colour. It was painted red because it is the last colour of some $`X\in A`$. A further common colour $`w`$ would come before $`v`$ as a member of $`X`$ and after $`v`$ as a member of $`Y`$, which is impossible. ∎

## The local criterion

**Theorem 1.** Let $`k\ge2`$ and let every colour lie in at most $`d`$ sets of $`A`$ and at most $`d`$ sets of $`B`$. For $`0<p<1`$ put

```math
q=\Bigl(\frac{1-p}{2}\Bigr)^{k},\qquad I=\int_{(1-p)/2}^{(1+p)/2}\bigl(x(1-x)\bigr)^{k-1}dx\ \le\ p\,4^{1-k}.
```

If there are $`\alpha,\beta\in(0,1)`$ with

```math
(1)\quad q\le\alpha(1-\alpha)^{2kd}(1-\beta)^{2k^2d^2},\qquad (2)\quad I\le\beta(1-\alpha)^{2(2k-1)d}(1-\beta)^{2k(2k-1)d^2},
```

then $`(A,B)`$ is not a good pair.

*Proof.* Give the colours independent uniform positions in $`[0,1]`$, as in the work of Cherkashin and Kozik [5]. With probability 1 they are distinct and give a linear order. Let $`L=[0,\frac{1-p}2)`$ and $`R=(\frac{1+p}2,1]`$. If $`(A,B)`$ is a good pair, take $`X,Y,v`$ from Lemma 2. If $`v`$ lies in $`L`$, so does all of $`X`$; if $`v`$ lies in $`R`$, so does all of $`Y`$. So one of these events happens:

- $`L_X`$, for some $`X\in A`$: all of $`X`$ lies in $`L`$. Its probability is $`q`$.
- $`R_Y`$, for some $`Y\in B`$: all of $`Y`$ lies in $`R`$. Its probability is $`q`$.
- $`C_{X,Y}`$, for some $`X\in A`$, $`Y\in B`$ with $`X\cap Y=\{v\}`$: $`v`$ lies between $`L`$ and $`R`$, the other $`k-1`$ colours of $`X`$ come before $`v`$ and the other $`k-1`$ colours of $`Y`$ after it. Its probability is $`I`$.

Each event depends only on the positions of the colours in its own sets. A given colour $`u`$ is involved in at most $`2d`$ events of the first two kinds. It is involved in at most $`2kd^2`$ events of the third kind: if $`u\in X`$ there are at most $`d`$ choices for $`X`$ and then at most $`kd`$ sets $`Y`$ meeting $`X`$, and the case $`u\in Y`$ is the same. Events of the first two kinds involve $`k`$ colours and events of the third kind $`2k-1`$. So an event of the first two kinds shares a colour with at most $`2kd`$ events of the first two kinds and at most $`2k^2d^2`$ of the third; an event of the third kind shares a colour with at most $`2(2k-1)d`$ and at most $`2k(2k-1)d^2`$. By (1), (2) and the asymmetric Lovász local lemma, with weight $`\alpha`$ for the first two kinds and $`\beta`$ for the third, with positive probability none of the events happens. This is a contradiction. ∎

## Proof of the theorem

Let $`c=0.12`$, $`k\ge6`$ and $`d=c\,2^k/\sqrt{k\ln k}`$. Suppose a good pair has $`r=|A|+|B|-m(k)\le d`$. By Lemma 1 the hypothesis of Theorem 1 on $`d`$ holds. Choose

```math
pk=\tfrac12\ln\frac{k}{\ln k}+\ln\frac{c}{0.045},\qquad \alpha=2q,\qquad \beta=\frac1{4k^2d^2}.
```

Here $`\ln(c/0.045)<0.981`$, and $`0<p<1`$. From $`q\le2^{-k}e^{-pk}`$ we get $`kdq\le0.045`$. The number $`kd`$ increases with $`k`$ and is more than 14 at $`k=6`$. So $`q<0.0033`$ and $`\beta<0.0013`$. Using $`(1-x)^n\ge e^{-nx/(1-x)}`$,

```math
(1-2q)^{2kd}\ge e^{-0.182},\quad (1-2q)^{4kd}\ge e^{-0.364},\quad (1-\beta)^{2k^2d^2}\ge e^{-0.505},\quad (1-\beta)^{4k^2d^2}\ge e^{-1.011}.
```

*Condition (1)* asks that $`(1-2q)^{2kd}(1-\beta)^{2k^2d^2}\ge\frac12`$, and $`e^{-0.687}>0.503`$.

*Condition (2)* follows from $`p\,4^{1-k}\cdot4k^2d^2\cdot e^{1.375}\le1`$. Since $`4k^2d^2=4c^2k\,4^k/\ln k`$, the left side is

```math
16e^{1.375}c^2\,\frac{pk}{\ln k}\ \le\ 63.29\,c^2\Bigl(\frac12+\frac{0.981}{\ln k}\Bigr),
```

where $`\ln\ln k>0`$ was dropped. The right side decreases in $`k`$ and is less than $`0.956`$ at $`k=6`$. So Theorem 1 applies and $`(A,B)`$ is not a good pair, a contradiction. Hence $`r>d`$ for every good pair.

*Large $`k`$.* Replace $`0.045`$ by a small $`\varepsilon>0`$. Then $`pk/\ln k\to\frac12`$, the factors $`(1-2q)^{4kd}`$ are at least $`e^{-8\varepsilon-o(1)}`$, and the factors with $`\beta`$ tend to at least $`e^{-1/2}`$ and $`e^{-1}`$. Condition (1) holds for small $`\varepsilon`$ and large $`k`$, since $`e^{-1/2}>\frac12`$. Condition (2) becomes $`8e^{1+8\varepsilon}c^2<1`$ in the limit, so every $`c<1/\sqrt{8e}`$ is allowed. ∎

The table uses Theorem 1 directly, with $`p,\alpha,\beta`$ chosen by computer for each $`k`$ and with $`I`$ replaced by its upper bound $`p\,4^{1-k}`$.

## How to check

`python3 check.py` (Python 3, no other packages, a few seconds; last line: ALL CHECKS PASSED) tests the inequalities above, finds the parameters for the table, and tests Lemma 2 and its converse on small random pairs. The theorem itself is proved by hand and does not rest on the program. The entries of the table rest on floating-point logarithms with a safety margin.

No human expert has read this page yet. I found no earlier statement of the theorem, but MathSciNet and Google Scholar were not searched. Worked out with the help of an AI assistant.

## References

1. P. Erdős, A. L. Rubin and H. Taylor, *Choosability in graphs*, Congressus Numerantium 26 (1980), 125–157.
2. Plasma AI, [*The property-B excess of a non-k-choosable bipartite graph*](https://github.com/plasma-ai/erdos/blob/main/wiki/theory/combinatorics/L276_bipartite_choosability_property_b_excess/_index.md), November 2026.
3. Plasma AI, [*L277, a recolouring bound for bipartite choosability*](https://github.com/plasma-ai/erdos/blob/main/wiki/theory/combinatorics/L277_bipartite_choosability_recoloring_bound/_index.md), November 2026: $`\liminf n(k)/(2^k\sqrt{k/\ln k})\ge\sqrt2`$.
4. A. Pluhár, *Greedy colorings of uniform hypergraphs*, Random Structures & Algorithms 35 (2009), 216–221.
5. D. Cherkashin and J. Kozik, [*A note on random greedy coloring of uniform hypergraphs*](https://arxiv.org/abs/1310.1368), Random Structures & Algorithms 47 (2015), 407–413.
