# Four long even cycles of the same length and one odd cycle

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Result

For integers $n\ge 2$ and $l\ge 1$ let $R(n,l)=R(C_{2n},C_{2n},C_{2n},C_{2n},C_{2l+1})$ be the least $N$ such that every colouring of the edges of the complete graph $K_N$ with the colours 1, 2, 3, 4 and o contains a cycle $C_{2n}$ of one of the colours 1, 2, 3, 4, or a cycle $C_{2l+1}$ of colour o. The colours 1, 2, 3, 4 are the *even colours*, and o is the *odd colour*.

**Theorem 1.** For every $\varepsilon>0$ there are numbers $C$ and $n_0$, which depend only on $\varepsilon$, such that for all integers $n\ge n_0$ and $C\le l\le n$

$$12n-11\ \le\ R(n,l)\ \le\ (12+\varepsilon)n .$$

The lower bound holds for all $n\ge 2$ and $l\ge 1$.

In other words: if $l=l(n)\le n$ and $l(n)\to\infty$, then $R(n,l(n))=12n+o(n)$.

**What we do not claim.**

- *C depends on ε.* We do not have one number $C$ that serves for all $\varepsilon$. So for a fixed $l$, even a large one, we do not claim $R(n,l)=12n+o(n)$.
- $C$ and $n_0$ are not explicit, because the proof uses the regularity lemma and a compactness argument.
- This is the leading term only.
- Nothing is claimed for $l>n$. For $l$ much larger than $n$ the formula is false: take a set $D$ of $2l$ points and sets $Y_1,\dots,Y_4$ of $n-1$ points. Edges inside $D$ get colour o, and edges inside $Y_i$ and from $Y_i$ to $D\cup Y_1\cup\dots\cup Y_{i-1}$ get colour $i$. There is no forbidden cycle, and there are $4n+2l-4$ points, which is more than $(12+\varepsilon)n$ if $2l>(8+\varepsilon)n+4$.
- Even cycles of different lengths are not covered.

**Known theorems that we use.** "Read" means that we have read the statement in the source; "not read" means that we rely on an abstract or on how others quote it.

| used as | statement | source | |
|---|---|---|---|
| (K1) | the regularity lemma for five colours | E. Szemerédi 1978, in the usual form for several colours | not read |
| (K2) | $R(C_{2n},C_{2n},C_{2n},C_{2n})\le(6+o(1))n$ | Theorem 1 of [proof-cycles-four-any-lengths.md](proof-cycles-four-any-lengths.md), called [F]; also claimed by C. Qiao, Z. Lu and Q. Ying, [The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles), 2026 | [F] is our own page, with a computer part and not refereed; the other one read in part |
| (K3) | the $k$-colour Ramsey number of the even cycle $C_m$ is at most $(k-\frac12+o(1))m$; for $k=5$, $m=2n$ this is $(9+o(1))n$ | C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128 | only a summary of the abstract read; the smaller bound $(8.3354+o(1))n$ of our page [proof-cycles-five-colours.md](proof-cycles-five-colours.md) would also do |
| (K4) | Lemma 10 of [F] on at most three colours, see (4) | [F]; for three colours also A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007 | [F] our own page; the paper not read |
| (K5) | Theorem 2 of [proof-cycles-three-even-one-odd.md](proof-cycles-three-even-one-odd.md), called [T], see (5) | [T] | our own page, with a computer part and not refereed |

The passage from connected matchings to cycles is a method of T. Łuczak. For even and odd colours together it is Lemma 3 of A. Figaj and T. Łuczak, The Ramsey number for a triple of large cycles, arXiv 0709.0048 (read). We write out the version that we need. The doubling of a colouring by an odd colour is well known; it is described in Section 12 of D. G. Ferguson, The Ramsey number of mixed-parity cycles III, arXiv 1508.07176 (read). We have not found the value of Theorem 1 or a conjecture for it in a search of the literature, preprints and public repositories (last on 29 December 2026). The two copies in Section 2 show that the upper bound of Theorem 1 contains (K2), $R(C_{2n},C_{2n},C_{2n},C_{2n})\le(6+o(1))n$, which is used in the proof and is not new here.

**Plan.** Section 2 is the lower bound. Sections 3 and 4 reduce the upper bound to a finite-dimensional weight problem, Theorem 2. Section 5 gives the properties of a smallest counterexample to Theorem 2, Section 6 the search and the reason for each rule, Section 7 the computation, and Section 8 the checking.

## 2. The lower bound

A set of points *covers* a graph if it meets all edges. A set that covers a cycle $C_{2n}$ has at least $n$ points, because every point lies on two of the $2n$ edges.

Take disjoint sets $X_1,\dots,X_6$ of $n-1$ points each. Here $X_1\to X_4\cup X_6$ means all edges between $X_1$ and $X_4\cup X_6$.

| colour | edges between the sets | edges inside |
|---|---|---|
| 1 | $X_1\to X_4\cup X_6$ ; $X_5\to X_2\cup X_3$ | $X_1$, $X_5$ |
| 2 | $X_6\to X_3$ ; $X_5\to X_1$ ; $X_2\to X_4$ | $X_6$ |
| 3 | $X_2\to X_1\cup X_6$ ; $X_4\to X_3\cup X_5$ | $X_2$, $X_4$ |
| 4 | $X_3\to X_1\cup X_2$ ; $X_6\to X_4\cup X_5$ | $X_3$ |

Each of the 15 pairs of different sets occurs exactly once: 14, 16, 25, 35 in colour 1; 36, 15, 24 in colour 2; 12, 26, 34, 45 in colour 3; 13, 23, 46, 56 in colour 4. Each of the six sets occurs exactly once in the last column, in a row where it stands before an arrow. In each row the parts between the semicolons belong to disjoint sets of points. So every component of every colour is covered by one set $X_j$, which has only $n-1$ points, and there is no $C_{2n}$ in any of the four colours. This is a colouring on $6(n-1)$ points.

Take two disjoint copies of it, and give colour o to all edges between the copies. The components of the even colours are the same as before. Colour o is bipartite, so it contains no odd cycle. So $R(n,l)\ge 12(n-1)+1=12n-11$. ∎

## 3. Types

**Ordinary types.** Let a finite number of colours be given. An *ordinary type* $x$ gives every colour $i$ a *label* and a *value* $x_i$, which is 0, 1/2 or 1. A value 1 is a *hub* of the type, 1/2 a *half*, 0 a *zero*. Two types $x,y$ are *compatible through* $i$ if they have the same label in $i$ and $x_i+y_i\ge 1$. Labels of different colours have nothing to do with each other. A finite set of ordinary types is *legal* if any two different types of it are compatible through some colour, and every type of it has a value $\ge 1/2$ (so it is compatible with itself). If the types have weights $w_x\ge 0$, the *load* of a label of colour $i$ is the sum of $w_x x_i$ over the types with this label. Let $F_s$ be the supremum of $\sum w_x$ over all legal sets for $s$ colours and all weights such that every load is at most 1.

We have a simple bound: $F_s\le 2s$. Every ordered pair $(x,y)$ of types, also $(x,x)$, is compatible through some colour $i$, and there $1\le x_i+y_i$. So $(\sum w_x)^2$ is at most the sum over all colours $i$ and all labels $K$ of colour $i$ of $\sum w_xw_y(x_i+y_i)$ over the pairs $x,y$ with label $K$. This is $2\,\mathrm{load}(K)$ times the weight of the types with label $K$. For one colour these terms add up to at most $2\sum w_x$. ∎

**Lemma 0.** If the $s$-colour Ramsey number of $C_{2n}$ is at most $(\beta+o(1))n$, then $F_s\le\beta$.

*Proof.* Let $P$ be a legal set with weights $w$, loads at most 1 and $T=\sum w_x$. Take $\lfloor(n-\frac12)w_x\rfloor$ points of every type $x$. Any two points, also of the same type, have types that are compatible through some colour; give the edge such a colour. All points of a cycle $C_{2n}$ of colour $i$ have the same label $K$ in $i$. The values at the two ends of each of its edges add up to at least 1, and each point lies on two of its edges, so the values $x_i$ of its points add up to at least $n$. But this sum is at most $(n-\frac12)\,\mathrm{load}(K)\lt n$. So there is no such cycle, and $T(n-\frac12)-\lvert P\rvert\lt(\beta+o(1))n$. Let $n\to\infty$. ∎

So (K4), (K2), (K3) give

(1) $F_1\le 2,\quad F_2\le 3,\quad F_3\le 4,\quad F_4\le 6,\quad F_5\le 9$.

**Types with a word.** From now on there are the four even colours, with capacity 1 each, and the odd colour o with capacity $\theta$, where $0\lt\theta\le1$. A *type* $x$ has a *word*, which is 0, 1 or ∗, and a label and a value in every even colour. If the word is ∗, it also has a label and a value $x_o$ (0, 1/2 or 1) in the colour o. A type with the word ∗ is a *star type*, the others are *point types*. The words 0 and 1 are *separated*; no other two words are separated.

Two types are *compatible* if they are compatible through an even colour, or if both are star types and they are compatible through o. A finite set $P$ of types is *legal* if any two different types of $P$ whose words are not separated are compatible, and every type of $P$ has a value $\ge1/2$. In the loads of colour o only the star types count. *The loads fit* if they are at most 1 in the even colours and at most $\theta$ in o.

**The value.** Let $\Psi(\theta)$ be the supremum of

$$T=\sum_{\text{point types}}w_x+\tfrac12\sum_{\text{star types}}w_x$$

over all legal sets $P$ in which *no two words are separated*, with weights such that the loads fit. We write $T=\Pi+W/2$, where $\Pi$ is the weight of the point types and $W$ that of the star types. The word 0 or 1 of a point type then plays no role. Put $g_x=1$ for a point type and $g_x=1/2$ for a star type, so $T=\sum g_xw_x$.

Such a set becomes a legal set of ordinary types for five colours if every point type gets the value 0 at a new label of colour o, the same for all. So

(2) $\sum w_x\le F_5\le 9$ if no two words are separated.

So $\Psi$ is finite, and it does not decrease if $\theta$ grows.

**Lemma 1 (averages).** Let $P$ be a legal set of types with words, with weights such that the loads fit. Then $\sum w_x\le 2\Psi(\theta)$.

*Proof.* For $u=0,1$ let $P_u$ be the set of the types of $P$ with the word $u$ or ∗. No two words in $P_u$ are separated, $P_u$ is legal, and its loads are not larger than those of $P$. So $T(P_u)\le\Psi(\theta)$. A point type lies in exactly one of $P_0,P_1$ and has the factor 1 there. A star type lies in both and has the factor 1/2 in each. So $T(P_0)+T(P_1)=\sum w_x$. ∎

**Theorem 2 (the finite statement).** $\Psi(1)\le 6$. That is: for every legal set of point types and star types without separated words, and all weights with loads at most 1 in all five colours, $T=\Pi+W/2\le 6$.

## 4. From colourings to types

**Lemma 2 (reduction).** Let $\varepsilon>0$. For the numbers $n$ in an infinite set of positive integers let $l(n)$ be integers with $1\le l(n)\le n$ and $l(n)\to\infty$. Then for all large $n$ of this set $R(n,l(n))\le(2\Psi(1)+\varepsilon)n+1$.

*Proof.* Write $\Psi=\Psi(1)$; $\Psi>0$. Suppose that for infinitely many $n$ there is a colouring of $K_N$, $N=\lceil(2\Psi+\varepsilon)n\rceil$, without the five cycles. Fix constants in this order: a small $t>0$, then a number $p$ with $5/(t^2p)\le1/4$, then a small $\zeta>0$ with $2\zeta p^2\le1/4$ and $\zeta\le1/400$. Then $n$ is large. Put $\delta=1/8$.

*Step 1, clusters.* The regularity lemma for five colours, used with at least $p$ clusters, gives disjoint sets of points $V_1,\dots,V_m$ (clusters) of the same even size $q$ with $mq\ge(1-\zeta)N$, where $p\le m\le M(\zeta,p)$, such that at most $\zeta m^2$ pairs are not *good*. A pair is good if it is $\zeta$-regular in all colours. (For the even size use the lemma with $\zeta/2$ and leave out one point of every cluster, if necessary.) Give every good pair *one* colour in which its density is at least $1/5$. For every colour $i$ let $\Gamma_i$ be the graph on the clusters whose edges are the good pairs with the colour $i$.

*Step 2, long paths in a pair.* Let $X,Y$ be disjoint sets of $r$ points, and let $(X,Y)$ be $\rho$-regular with density at least $\delta$ in the colour $i$, where $20\rho\le\delta$ and $r$ is large. Let $x\in X$ have at least $5\rho r$ neighbours in $Y$, and $y\in Y$ at least $5\rho r$ neighbours in $X$. Delete some points other than $x$ and $y$, a number that does not depend on $r$. Then for every odd $h$ with $3\le h\le2(1-7\rho/\delta)r$ there is a path of colour $i$ from $x$ to $y$ with $h$ edges.

To see this, reserve a set $Q$ of $\lceil\rho r\rceil$ neighbours of $y$ other than $x$. Build a path from $x$ step by step in the remaining points outside $Q$ and without $y$. As long as the path has fewer than $h-2$ edges, it has at most $(1-7\rho/\delta)r$ points in each of $X$ and $Y$, so at least $(5\rho/\delta)r$ points are left in each of them. All but $\rho r$ points of a side have at least $(\delta-\rho)(5\rho/\delta)r\ge4.75\rho r$ neighbours among the points left on the other side. So the path can always go on to a point which again has at least $4\rho r$ neighbours left. Stop at a point $u$ of $X$ after $h-3$ edges (for $h=3$ this is $u=x$). The set of its neighbours that are left and the set $Q$ have at least $\rho r$ points each. By regularity there is an edge $vv'$ between them, and $u,v,v',y$ closes the path.

*Step 3, connected matchings give cycles.* Let $K$ be a component of $\Gamma_i$ with at least one edge, and let $\nu(K)$ be the least sum of a fractional cover of $K$: numbers $\ge0$ at the clusters that add up to at least 1 at both ends of every edge. There is such a cover with values 0, 1/2, 1, and there is a fractional matching with the same sum $\nu(K)$ and values 0, 1/2, 1 at the edges (at every cluster the values add up to at most 1). *Reason:* let $K'$ be the bipartite graph with two copies $v',v''$ of every cluster $v$ and the edges $u'v''$ and $u''v'$ for every edge $uv$ of $K$. By König's theorem it has a cover and a matching of the same size $\tau$. Averaging over the two copies gives a fractional cover and a fractional matching of $K$, both with the sum $\tau/2$ and with the values named. The sum of a fractional matching is never larger than that of a fractional cover, so both are optimal.

Cut every cluster into two halves of $r=q/2$ points. Then the fractional matching becomes an ordinary matching of $2\nu(K)$ pairs of halves: an edge with the value 1 gives two pairs, and an edge with the value 1/2 gives one pair. A cluster has at most two edges with the value 1/2, and it gives a different half to each of them. The pairs of halves are $2\zeta$-regular with density at least $1/5-\zeta\ge\delta$. Two halves are called neighbours if their clusters are neighbours in $K$. This graph of halves is connected. It is bipartite if and only if $K$ is.

Take a closed walk in the graph of halves that runs through a spanning tree there and back, and at suitable places through every matching pair there and back. Its length is even. If $K$ is not bipartite, we also take a second walk: the first one, and in addition at one place once around a closed walk of odd length. Its length is odd. The lengths of both walks are at most a number that depends on $m$ only. In every matching pair choose one passage. If we cut the walk at these passages, we get pieces, each a walk that begins and ends in halves of matching pairs. Realise the pieces by different points: choose the points one after the other, each a neighbour of the one before, and each with at least $(\delta-2\zeta)r\ge(\delta/2)r$ neighbours in the half that follows and, at a cut, in its partner. At every step fewer than $4\zeta r$ points are excluded because they have too few neighbours, and a bounded number because they are used. As $4\zeta\lt\delta/2$, this is possible if $r$ is large. Then replace the chosen passage of every matching pair by a path of odd length as in Step 2 with $\rho=2\zeta$, which avoids the points chosen before. This is allowed, because $20\rho=40\zeta\le1/10\lt\delta$ and $5\rho r=10\zeta r\le(\delta/2)r$. The matching pairs are disjoint, so these paths do not meet.

Each path can have every odd length from 3 to $(1-14\zeta/\delta)q-2$, and the passage that it replaces has length 1. So the length of the cycle has the same parity as the length of the walk, and it takes all values of this parity between two limits. So there is a number $L$, which depends on $\zeta$ and $p$ only and not on $n$, such that for large $n$ colour $i$ contains cycles of all even lengths from $L$ to $2\nu(K)(1-15\zeta/\delta)q$, and also cycles of all odd lengths between these limits if $K$ is not bipartite.

*The bounds for the components.* An even colour $i$ has no $C_{2n}$, and $2n\ge L$ for large $n$. Colour o has no $C_{2l+1}$, and $2l+1\ge L$ for large $n$, because $l(n)\to\infty$ and $L$ is fixed. (Here the condition on $l$ is used, and here $C$ depends on $\varepsilon$.) So

(3) $\nu(K)\le\dfrac{n}{(1-15\zeta/\delta)q}$ for every component $K$ of $\Gamma_1,\dots,\Gamma_4$, and $\nu(K)\le\dfrac{l+1/2}{(1-15\zeta/\delta)q}$ for every component $K$ of $\Gamma_o$ *that is not bipartite*.

We get no bound for the bipartite components of $\Gamma_o$, and we do not need one: they will be described by the words.

*Step 4, a sample.* Take a random set $U$ of $p$ clusters. The expected number of pairs in $U$ that are not good is at most $\zeta m^2\cdot p(p-1)/(m(m-1))\le2\zeta p^2\le1/4$. Fix a cover with values 0, 1/2, 1 and the sum $\nu(K)$ for every component $K$ of $\Gamma_1,\dots,\Gamma_4$ and for every component of $\Gamma_o$ that is not bipartite. (A component without an edge gets the value 0.) The sum of the values over the clusters of $K$ in $U$ has the mean $p\nu(K)/m$, and its variance is at most $p/m$ times the sum of the squares of the values in $K$. For one colour the variances of all $K$ add up to at most $p$. There are five colours, so by Chebyshev's inequality the probability that some $K$ of some colour has a sum greater than $p\nu(K)/m+tp$ in $U$ is at most $5/(t^2p)\le1/4$. So there is a $U$ in which all pairs are good and all these sums are at most $p\nu(K)/m+tp$.

*Step 5, the types.* Take a 2-colouring with 0 and 1 of every bipartite component of $\Gamma_o$ (a component with one cluster gets 0). A cluster $A$ of $U$ gets the following type.

- In every even colour $i$ the label is the component of $\Gamma_i$ that contains $A$, and the value is the value of the cover at $A$.
- If the component of $\Gamma_o$ that contains $A$ is bipartite, the word is the number 0 or 1 of $A$ in the 2-colouring. Then $A$ is a point type.
- If this component is not bipartite, the word is ∗, the label in o is the component, and the value is the value of its cover at $A$.

Two different clusters of $U$ whose words are not separated have compatible types. They form a good pair with exactly one colour $i$. If $i$ is even, they have the same label in $i$, and the values add up to at least 1. If $i=o$, they lie in the same component of $\Gamma_o$. If this component were bipartite, they would have different numbers in its 2-colouring, and their words would be separated. So it is not bipartite, both are star types with the same label in o, and the values in o add up to at least 1.

This holds also if the two clusters have the same type. So two clusters whose types have only zeros have separated words, and at most two clusters have such types. Leave them out. The other clusters give a legal set of types with words, if every type gets the number of its clusters as weight. The sum of the weights is at least $p-2$. By (3) and $mq\ge(1-\zeta)N$ the loads in an even colour are at most

$$\frac{pn}{(1-15\zeta/\delta)(1-\zeta)N}+tp\ \le\ (1+\beta)\frac{pn}N,$$

and those in o as well, because $l+\frac12\le n+\frac12$. Here $\beta\to0$ if $t,\zeta\to0$ and $n\to\infty$, because $N/n$ is bounded. Divide the weights by $(1+\beta)pn/N$. By Lemma 1, $p-2\le(1+\beta)(pn/N)\cdot2\Psi$, and so

$$1-\frac2p\ \le\ (1+\beta)\frac{2\Psi}{2\Psi+\varepsilon}.$$

This is false if $t$, $1/p$ and $\zeta$ are small enough and $n$ is large. ∎

**Theorem 2 implies the upper bound of Theorem 1.** Suppose that the upper bound is false for some $\varepsilon$. Then for every $j=1,2,\dots$ the numbers $C=n_0=j$ are not good enough, so there are $n\ge j$ and $l$ with $j\le l\le n$ and $R(n,l)>(12+\varepsilon)n$. Choose a subsequence with strictly growing $n$. There $l\to\infty$, and by Lemma 2 with $\varepsilon/2$ and Theorem 2, $R(n,l)\le(12+\varepsilon/2)n+1$, a contradiction for large $n$. ∎

So it remains to prove Theorem 2.

## 5. A minimal counterexample

In this section all five capacities are 1, and "set" means a legal set of types without separated words, with weights such that the loads fit. Suppose that Theorem 2 is false. Among all sets with $T>6$ choose one such that

(number of types, number of star types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. The hubs and halves of all types in all colours are counted. We call it a *minimal* set $P$ with weights $w$. All its weights are positive. For a label of a colour let $H$, $Q$, $I$ be the total weights (not halved) of the types that have there a hub, a half, a zero. So $2H+Q\le2$.

The four even capacities are equal. So a permutation of the even colours, together with any renaming of labels, takes minimal sets to minimal sets. The colour o stays fixed.

**Lemma 3.** If a label has a hub, then $H+Q+I>2$, and so $I>H$.

*Proof.* Change all values at this label to 1/2. All types with this label are now compatible through this colour. So the set stays legal (types that become equal are joined and their weights are added), $T$ stays the same, and there are fewer types, or as many types and star types and fewer hubs. By minimality the loads do not fit any more. Only this label has changed, so $(H+Q+I)/2>1$. Subtract $2H+Q\le2$. ∎

**Lemma 4.** A point type of $P$ without a hub has at most one zero in the even colours.

*Proof.* Let $x$ be such a type with $z$ zeros. It is compatible with every type of $P$, also with itself, and only through even colours. The types compatible with $x$ through $i$ have a weight of at most $H+Q\le2$ if $x_i$ is a half, and at most $H\le1$ if it is a zero. So $6\lt T\le\sum w_x\le8-z$. ∎

**Lemma 5 (witnesses).** Let $x$ be in $P$.

(a) Let $i$ be a colour in which $x$ has a value $x_i>0$. If $x_i=1/2$, suppose that $x$ has another positive value. Then $P$ contains a type $y\ne x$ with the same label in $i$, with $y_i=1-x_i$, such that $x$ and $y$ are compatible through no colour other than $i$.

(b) Let $x$ be a star type with $x_o=0$. Then $P$ contains a star type $y\ne x$ with the same label in o, with $y_o=1$, such that $x$ and $y$ are compatible through no even colour.

*Proof.* (a) Lower $x_i$ by 1/2. No load grows, $T$ stays the same, and $x$ still has a value $\ge1/2$. If the new type is in $P$ already, join the two. All types were compatible with the type that was there, so the set is legal and has fewer types, a contradiction. Otherwise the numbers of types and star types are the same, and there are fewer hubs, or as many hubs and fewer halves. By minimality the new set is not legal. So some $y\ne x$ in $P$ was compatible with $x$, and it is not any more. It was compatible with $x$ through $i$ only, and $x_i+y_i=1$.

(b) Replace $x$ by the point type $x'$ that has the same labels and values in the even colours and, where words are used, the word of the other point types, and give it the weight $w_x/2$. The value $T$ stays the same, because $x$ had the factor 1/2 and $x'$ has the factor 1. The loads in the even colours do not grow, and the load in o does not change, because $x_o=0$. As $x$ has a value $\ge1/2$, it has one in an even colour, and so has $x'$. If $x'$ is in $P$ already, add the weight $w_x/2$ to it; then the set is legal and has fewer types, a contradiction. Otherwise the number of types is the same, and there are fewer star types. By minimality the new set is not legal. So some $y\ne x$ in $P$ is not compatible with $x'$, but it was compatible with $x$, and so through o only. Then $y$ is a star type with the same label in o and $y_o\ge1-x_o=1$. ∎

**Lemma 6.** Two labels in use of the same colour (even or odd) have loads with a sum greater than 1.

*Proof.* Otherwise make them one label. Pairs stay compatible, all loads fit, and there are fewer labels (or fewer types, if two types become equal). The numbers of star types, hubs and halves do not grow. ∎

**Lemma 7.** (a) Let $D$ be a set of $d\le4$ of the five colours, possibly empty. A point type counts as a zero in o. The types of $P$ that are zeros in all colours of $D$ have a total weight (not halved) of at most $F_{5-d}$, so by (1) of at most

(4) 9, 6, 4, 3, 2 for $d=0,1,2,3,4$.

(b) Let $D$ be a set of $d$ even colours, $1\le d\le3$. The types of $P$ that are zeros in all colours of $D$ satisfy

(5) (weight of the point types) + ½ (weight of the star types) $\le5-d$.

*Proof.* (a) Give the point types the value 0 at some label of o, the same for all. This does not make two types incompatible. Two of the types in question are compatible through a colour outside $D$, and each of them has a value $\ge1/2$ outside $D$. So they form a legal set of ordinary types if we restrict them to the colours outside $D$. (Types that become equal are joined.)

(b) Restrict the types in question in the same way to the $4-d$ even colours outside $D$ and, for star types, the colour o. They form a legal set of types without separated words for these colours. Add $d-1$ further even colours in which all types are zeros at one label. Now there are three even colours, and the loads fit the capacities 0 ($d-1$ times) and 1 ($4-d$ times), with 1 for o. Theorem 2 of [T] says that the value is at most $k_1+k_2+2k_3$ for even capacities $k_1\le k_2\le k_3$ and an odd capacity $\le k_3$. Here this is $(4-d)+1$. (Capacity 0 is allowed there.) ∎

**Lemma 8 (exchange).** There are no real numbers $m_x$ ($x$ in $P$), not all 0, with $\sum g_xm_x=0$, such that for every label of every colour $i$ the sum of $m_xx_i$ over the types with this label is at most 0.

*Proof.* Otherwise replace the weights $w_x$ by $w_x+zm_x$ with $z>0$. The value stays $T$, and no load grows. Some $m_x$ is negative, because all $g_x$ are positive. Take the first $z$ at which a weight becomes 0, and leave out the types with weight 0. The rest is legal and has fewer types, a contradiction. ∎

*The special case for two types.* $P$ has no two different types $x$ and $y$ such that in every colour $i$ with $y_i>0$ the type $x$ has the same label and $g_xy_i\le g_yx_i$. (Take $m_x=-g_y$ and $m_y=g_x$.) We say then that $x$ and $y$ *exclude* each other.

## 6. The search

**Classes.** The *profile* of a type is the list of its four values in the even colours, with h for 1/2, followed by p for a point type and by the value in o for a star type: for example 1h00p or hh001. Two profiles are in the same *class* if they differ by a permutation of the even colours. A class is named by its member with the values in the order 1, h, 0. There are 14 classes of point types with a positive value. By Lemma 4 the classes h000p and hh00p do not occur, so there are 12 classes of point types:

hhh0p, hhhhp, 1000p, 1100p, 1h00p, 1hh0p, 1hhhp, 11h0p, 11hhp, 1110p, 111hp, 1111p.

There are 44 classes of star types.

**The order of the roots.** We take a list of classes that contains all 12 point classes, and besides them some star classes. For every class $R$ in the list we show

- (a) no minimal $P$ has a type with the profile $R$ and no type of a class that stands before $R$ in the list.

*Why this is enough (the end step).* Suppose that there is a minimal $P$ with a type of a class in the list. Let $R$ be the first such class. Permute the even colours so that this type has the profile $R$. The new set is minimal, and it has no type of a class before $R$, because classes do not change under permutations. This contradicts (a). So $P$ has no type of a class in the list. As all 12 point classes are in the list, all types of $P$ are star types. Then $T=\frac12\sum w_x\le\frac12\cdot2\cdot5=5$ by $F_5\le10$, a contradiction to $T>6$. ∎

The star classes in the list are not needed for this step. They only make the later trees smaller. (Another possible end: if all 44 star classes are in the list, $P$ has only point types and $T\le F_4\le6$. It is not used here.)

**Nodes.** Each of the statements (a) is shown by a tree. At a node of the tree there is a list $\Phi$ of types that are assumed to be in $P$, the root type first. The labels of the types in $\Phi$ have names. A *pattern* is of the kind "point" or "star" and gives every even colour, and for the kind "star" also the colour o, a value and a label. The label is either a name or the sign ∗ for "some label without a name". Every type of $P$ has exactly one pattern. The node has a list $A$ of patterns, and the following holds:

(6) if $P$ is minimal, contains $\Phi$ and satisfies the assumptions of the root and of the branches above, then every type of $P$ has a pattern in $A$.

A node is *closed* if no such $P$ exists.

At the root all labels of the root type have names (in o only if it is a star type). $A$ contains all patterns of both kinds with a positive value that are compatible with the root type through a named label, except those of classes before the root in the list and, by Lemma 4, the point patterns without a hub and with two or more zeros.

**Rule B (branch).** Take a pattern $y$ in $A$ that is not a type of $\Phi$. In the first branch $P$ contains a type of the pattern $y$. This type joins $\Phi$, its labels without a name get names, and the patterns in $A$ are refined: in every colour with a new name, a pattern with the label ∗ is replaced by two patterns, one with the new name and one with ∗, where ∗ now means a label that still has no name. Only those patterns are kept that are compatible with the new type through a named label. When this branch is closed, $y$ is deleted from $A$, and with it all images of $y$ under permutations of the even colours that take every type of $\Phi$ to itself (with a one-to-one renaming of the names).

*Proof.* The refinement covers all cases, and every type of $P$ is compatible with the new type, all of whose labels have names. So (6) holds in the branch. If the branch is closed, no $P$ as in (6) has a type of the pattern $y$. Now let $\sigma$ be a permutation as described, and suppose that some $P$ as in (6) has a type of the pattern $\sigma(y)$. Then $\sigma^{-1}(P)$ is minimal, contains $\Phi$ and has a type of the pattern $y$. It also satisfies the assumptions of the node. These are: no type of a class before the root, which does not change under $\sigma$; and for each branch closed before at this node or at a node above it, with the list $\Phi'\subseteq\Phi$, no type with a pattern in the set of images deleted there. As $\sigma$ also takes every type of $\Phi'$ to itself, it maps this set to itself. So $\sigma^{-1}(P)$ contradicts the closed branch. ∎

**Rule E (exchange).** Let $x_1,\dots,x_f$ be the types of $\Phi$, and let $m_1,\dots,m_f$ be integers with $M=\sum g_{x_j}m_j\ne0$. A pattern $t$ in $A$ that is not a type of $\Phi$ is deleted if the numbers $m_1,\dots,m_f$ for $x_1,\dots,x_f$ and $-M/g_t$ for $t$ give sums that are at most 0 at all named labels and also at the labels of $t$ without a name.

*Proof.* A type of $P$ with the pattern $t$ would be different from all types in $\Phi$, and Lemma 8 forbids these numbers. A label of $t$ without a name does not occur in $\Phi$, so nothing else is added there. ∎

**Rule W (witness).** By Lemma 5 the following entries of a type of $P$ need a witness in $P$: every positive value, except a half of a type whose other values are all 0, and the value 0 of a star type in o. A pattern $z$ can be a witness for the pattern $y$ in the colour $i$ if $z$ has a label and a value in $i$, the label is the same (a name or ∗), the value is $1-y_i$, there is no other colour in which $y$ and $z$ have the same named label and values with a sum of at least 1, and $y$ and $z$ do not exclude each other as far as the named labels show. If no pattern in $A$ can be a witness, $y$ is deleted. This is repeated as long as possible.

*Proof.* The witness of Lemma 5 is a type of $P$ and has a pattern in $A$ by (6). It has all these properties, the last one by the special case of Lemma 8. ∎

**Inequalities.** The unknowns are the total weights $w_j\ge0$ (not halved) of the types with the pattern $j$, for $j$ in $A$. The colour $i$ may be even or o, if nothing else is said.

| row | inequality | reason |
|---|---|---|
| L | the load of a named label is at most 1 | definition |
| T | $H+Q+I\ge2$ for a named label at which a type of $\Phi$ has a hub | Lemma 3 |
| Q | $H-I\le0$ for a named label | Lemma 3 if there is a hub, else $H=0$ |
| U | $H-I\le0$ for the sum over all labels of one colour without a name | the same, added up |
| R | the loads of two different named labels of one colour add up to at least 1 | Lemma 6 |
| M | for a set $D$ of at most four colours: the patterns that are zeros in all colours of $D$ (point patterns count as zeros in o) have a total weight of at most (4) | Lemma 7(a) |
| G | for a set $D$ of one, two or three even colours: inequality (5) | Lemma 7(b) |
| Z | $0\le2-z$, if $\Phi$ has a point type without a hub and with $z\ge1$ zeros | Lemma 4 |

Write them with the sign $\le$, multiply some of them by integers $>0$ and add. The result is $\sum_jb_jw_j\le r$ with numbers $b_j$ and $r$. Let $g_j$ be 1 for a point pattern and 1/2 for a star pattern, so $T=\sum g_jw_j$.

**Rule P (certificate).** A node is closed if we know such a sum with one of these two properties.

- For some $b>0$ we have $b_j\ge b\,g_j$ for all $j$ in $A$, and $r\le6b$. *Proof:* $bT\le\sum b_jw_j\le r\le6b$, in contradiction to $T>6$.
- All $b_j$ are $\ge0$, and $r\lt0$. *Proof:* $\sum b_jw_j\ge0$. ∎

**Rule X.** A node is closed if a type of $\Phi$ has been deleted from $A$. *Proof:* by (6) every type of $P$ has a pattern in $A$, and a type of $\Phi$ has only names as labels, so its pattern is the type itself. ∎

**Rule C (clause).** Take a sum of inequalities as above that are valid at a node, and let $b>0$ be such that $2b$ is an integer and $r\le6b$. Then $P$ contains a type whose pattern $j$ has $b_j\lt b\,g_j$. (Otherwise Rule P gives a contradiction.) Such a statement is a *clause*, and the patterns with $b_j\lt b\,g_j$ are its *members*. It is a statement about $P$, so it stays true at all nodes below. There the members are worked out anew: a name that was given after the clause was made counts as ∗ in $b_j$.

**Rule N (use of a clause).** If a type of $\Phi$ is a member, the clause says nothing more. If $A$ has no member, the node is closed; the remaining lines of the node, up to its `P` or `X`, are then not needed as reasons and need not hold. Otherwise a pattern $y$ in $A$ that is not a member is deleted, if there is no member $z$ in $A$ such that $y$ and $z$ could be compatible (in some colour they have the same label, a name or ∗, and values with a sum of at least 1) and do not exclude each other as far as the named labels show. *Proof:* $P$ contains a type of the pattern of some member $z$. A type with the pattern $y$ is a different type of $P$, so both conditions hold. ∎

So if a file with only these steps closes the root, statement (a) holds for this root.

## 7. The computation

The order of the roots is the order of this table (down the columns, then the next column). It contains all 12 point classes and 14 star classes. The number of nodes is the number in our files; another computer may give slightly different trees.

| root | nodes | root | nodes |
|---|---|---|---|
| hhh0p | 3,121 | 1hh0p | 7,532,040 |
| hhhhp | 9,024 | 10000 | 26,094 |
| 1000p | 307,106 | h0001 | 14,322 |
| 00001 | 1 | hhh0h | 7,675 |
| 0000h | 1 | hhhhh | 14,665 |
| h0000 | 1 | 1hh01 | 1,812,644 |
| h000h | 1 | 1h00h | 155,926 |
| hh000 | 1 | 1hhhp | 8,099 |
| hhh00 | 13,292 | 11h0p | 3,715,855 |
| hhhh0 | 49,134 | 11hhp | 3,101 |
| hh00h | 33,069 | 1110p | 1,608 |
| 1100p | 34,927,348 | 111hp | 8 |
| 1h00p | 59,543,534 | 1111p | 1 |

Together these are 108,177,671 nodes. Both checking programs accepted the file of every root, with no other classes excluded than those of the roots before it. As all 12 point classes are in the table, the end step of Section 6 applies. This proves Theorem 2, and with Section 4 the upper bound of Theorem 1. ∎

## 8. Checking

**How to run it.** You need a C++17 compiler with 128-bit integers (g++ on a processor with FMA), Python 3 and a Unix shell.

    JOBS=16 sh make-four-even-one-odd.sh OUTPUT-FOLDER

The script [make-four-even-one-odd.sh](make-four-even-one-odd.sh) makes the certificates of all 26 roots, checks each of them with two checking programs, and prints `PROVED` only if both programs accept everything. *This needs about 420 processor hours.* It can be stopped and started again with the same folder. With names of roots after the folder it makes and checks only these roots, which is a test that needs little time for the small ones:

    sh make-four-even-one-odd.sh OUTPUT-FOLDER 1111p 111hp 1110p 11hhp

| file in `code/` | purpose |
|---|---|
| [cycles_four_even_one_odd_search.cpp](code/cycles_four_even_one_odd_search.cpp) | finds the certificates; a root is written in pieces, one file for each branch at the first two levels of the tree |
| [cycles_four_even_one_odd_join.py](code/cycles_four_even_one_odd_join.py) | puts the pieces of a root together and gives the clauses their final numbers |
| [cycles_four_even_one_odd_check.cpp](code/cycles_four_even_one_odd_check.cpp) | first checking program |
| [cycles_four_even_one_odd_check2.cpp](code/cycles_four_even_one_odd_check2.cpp) | second checking program, written separately from the text of Section 6 |
| [cycles_four_even_one_odd_collect.py](code/cycles_four_even_one_odd_collect.py) | tests that nothing is missing: all roots, all parts, only earlier classes excluded, all 12 point classes, the last step $5\le6$ |

The proof does not depend on the search program. It solves linear programs in floating point, so another processor or compiler may give other trees. This does no harm if the checking programs accept them. The checking programs only see the joined file, so an error in the joining cannot make a false proof either.

**What the checking programs do.** They work with integers only. They build the lists $A$, the refinements, the images under permutations and the inequalities from the rules of Section 6, and read from the files only the steps. A large file can be checked in $M$ parts. Part $K$ follows the branches of one fixed depth whose running number is $K$ modulo $M$, and takes the others as closed; everything above that depth is repeated in every part. If all $M$ parts are accepted, the whole file is.

**Format of the files.** There is one file for each root, in plain text. A pattern is written as five pairs of a label and a value, for the colours 1, 2, 3, 4, o: a letter is a named label (a is the first name in its colour, b the second one, and so on), `*` is a label without a name, and 0, h, 1 are the values. A point pattern has `t0` in the place of o. Colours, labels and clauses are counted from 0; o has the number 4.

- `H 5 1 1 1 1 1 1 6 root PROFILE KIND excluded...` is the first line: five colours, one set of capacities, the five capacities, the claim, the root, a letter that is not used, and the classes that are assumed not to occur.
- `B y` opens the branch for the pattern y. Its lines follow, up to its `P` or `X`. After it y and its images are deleted. If y is not in $A$ any more, the lines up to the end of this branch are skipped, because there is nothing to show.
- `E m1 .. mf` is Rule E with these numbers for the types of $\Phi$.
- `W` is Rule W, repeated until nothing changes.
- `C rows` states a clause, with the least $b\ge1/2$ that is allowed. The clauses of a file are numbered in their order. A clause made in a branch may not be used after the branch is closed; its number is not given again.
- `c` states a clause with the rows of the last `P` line before it in the file, where `P` lines inside skipped branches count too. Clauses in skipped branches are numbered like all others. They have to be valid at the present node.
- `N i j ..` uses the clauses i, j, ... in this order.
- `P rows` closes the node by Rule P. `X` closes it by Rule X, or because a clause has no member.
- `END` is the last line.

A row like `L0,1:3` means: inequality L, colour 0, label 1, multiplier 3. The other forms are `Tc,l`, `Qc,l`, `Uc`, `Rc,l,l'`, `Mz`, `Gz` and `Zz`, where z is the sum of $2^c$ over the colours c in the set. `Zz` is allowed if some point type of $\Phi$ without a hub has value 0 in exactly the even colours of the set z.

**What has been checked, and what has not.**

- By computer: the statement (a) of Section 6 for all 26 roots, by two checking programs. The second one was written from the text of this page alone.
- By hand only: Section 2, the reduction in Sections 3 and 4, the lemmas of Section 5, and the reasons for the rules and the end step in Section 6.
- An error in the rules of Section 6 would not be found by any checking program.
- The bounds (K1) to (K5) are quoted. The bounds $F_4\le6$, $F_5\le9$ and (5) are really used in the files. With the trivial $F_5\le10$ in place of 9, at least the files of 1000p and hhhh0 are refused as they stand. The proofs of $F_4\le6$ in [F] and of (5) in [T] have computer parts of their own.
- No human expert has read this proof. It is not peer reviewed, and it is not formalised in Lean.
