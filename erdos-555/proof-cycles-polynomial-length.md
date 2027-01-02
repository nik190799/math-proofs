# Long even cycles in k colours: the right constant as soon as n is a fixed power of k

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

Graphs are finite and simple, and $\ln$ is the natural logarithm. $C_{2n}$ is the cycle with $2n$ edges. $R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph on $N$ points with $k$ colours contains a $C_{2n}$ with all edges of one colour.

**Decks.** A *deck* with $k$ colours is a finite, non-empty set of cards. Every card $x$ has a weight $w_x\gt0$, and in each of the $k$ colours it has exactly one *label* and one *value*, which is $0$, $\frac12$ or $1$. Labels of different colours are different. Two cards *meet* if in some colour they have the same label and values with sum at least 1. We ask two things.

- Loads: for every label the sum of weight times value over the cards with this label, called the load, is at most 1.
- Meetings: any two different cards meet, and every card meets itself. The second statement means that every card has a value $\frac12$ or $1$ somewhere.

Different cards may have the same labels and values. The *weight* of the deck is the sum of the weights of its cards. Let $M(k)$ be the largest weight of a deck with $k$ colours; precisely, the least upper bound of these weights. It does not depend on $n$. By Lemma 1 below $2k-2\le M(k)\le2k$.

**Theorem 1.** Let $k\ge2$ be an integer and $0\lt\varepsilon\lt1$. For every integer

$$n\ge2\cdot10^{59}\left(\frac k\varepsilon\right)^{40}$$

we have

$$|R_k(C_{2n})-M(k)n|\le\varepsilon n .$$

More precisely:

(a) $R_k(C_{2n})\le(M(k)+\varepsilon)n$ for all $n\ge2.6\cdot10^{51}k^{38}\varepsilon^{-18}\left(\ln\frac{5k}\varepsilon\right)^{10}$.

(b) $R_k(C_{2n})\gt(M(k)-\varepsilon)n$ for all $n\ge800k^3\varepsilon^{-3}\ln(6k^2)$. There is even a colouring of a complete graph on at least $(M(k)-\varepsilon)n$ points with $k$ colours that has no one-coloured cycle of length $2n$ or more.

In words: once $n$ is larger than a fixed power of $k/\varepsilon$, the Ramsey number is $n$ times the solution of a finite weighing problem, up to the error $\varepsilon n$. Nothing in the proof uses the regularity lemma, and this is why the bound on $n$ is only a power.

**Corollary 1 (explicit error).** Let $k\ge2$ and $n\ge3$, and put

$$\Delta=145k^{19/9}n^{17/18}(\ln n)^{5/9} .$$

If $\Delta\lt n$, then $|R_k(C_{2n})-M(k)n|\le\Delta$. So for every fixed $k$ there is a constant $A_k$ with $|R_k(C_{2n})-M(k)n|\le A_kn^{17/18}(\ln n)^{5/9}$ for all $n\ge3$.

With the values of $M(k)$ in the table below this gives, for fixed $k$ and $n\to\infty$,

$$R_k(C_{2n})=(2k-2)n+O\left(n^{17/18}(\ln n)^{5/9}\right)\qquad\text{for }3\le k\le24 ,$$

where the constant in $O$ may depend on $k$. How safe this is depends on $k$, because the sources for $M(k)$ are very different:

- for $k=3$ and $k=4$ the value $M(k)=2k-2$ is a known result or proved on our own pages. For $k=3$ much more is known: $R_3(C_{2n})=4n$ for all large $n$ (F. S. Benevides and J. Skokan, J. Combin. Theory Ser. B 99, 2009);
- for $5\le k\le19$ the value rests only on a text of Qiao, Lu and Ying that is not peer reviewed (Section 2). For $k=5$ that text also states exact values for large $n$;
- for $20\le k\le24$ it rests on our pages for these numbers of colours, and these depend on the same text.

For $k=2$ the exact value is $3n-1$ for $n\ge3$ (Faudree and Schelp, Rosta).

**Corollary 2 (many colours).** If $k\to\infty$ and $n\ge k^{39}$, then

$$R_k(C_{2n})=\left(2k-\frac74+o(1)\right)n .$$

The exponent 39 can be replaced by any fixed number greater than 38. The lower half, $R_k(C_{2n})\ge(2k-\frac74-o(1))n$, holds already for $n\ge k^{3+\delta}$ with any fixed $\delta\gt0$. For the upper half we have, for every $k\ge24$, every $0\lt\varepsilon\lt1$ and $n$ as in (a),

$$R_k(C_{2n})\le\left(2k-\frac74+\frac{7.5}k+\varepsilon\right)n .$$

**Corollary 3 (more than the expected value, with explicit numbers).** For all $k\ge4.3\cdot10^{29}$ and all $n\ge k^4$

$$R_k(C_{2n})\gt\left(2k-2+\frac1{2025}\right)n .$$

**Corollary 4 (paths).** Let $P_r$ be the path with $r$ points, and let $R_k(P_r)$ be defined in the same way. If $\lceil\frac r2\rceil\ge2\cdot10^{59}(k/\varepsilon)^{40}$, then $|R_k(P_r)-\frac12M(k)r|\le\varepsilon r$.

The corollaries are proved in Section 9. Corollaries 2 and 3 use bounds for $M(k)$ from other pages of this folder. Theorem 1 and Corollaries 1 and 4 do not.

**What is known about M(k).** By Theorem 1, or by the simpler fact (Q3) in Section 3, $M(k)n\le R_k(C_{2n})+o(n)$ for fixed $k$. So every asymptotic upper bound for $R_k(C_{2n})$ bounds $M(k)$.

| $k$ | value or bound of $M(k)$ | source |
|---|---|---|
| 2 | $3$ | $R_2(C_{2n})=3n-1$ for $n\ge3$ (Faudree and Schelp 1974, Rosta 1973); also by hand on [the page for four colours](proof-cycles-four-colours.md), Theorem 3 and the lines after it |
| 3 | $4$ | $R_3(C_{2n})=4n+o(n)$ (Figaj and Łuczak 2007); also Theorem 3 of [the page for four colours](proof-cycles-four-colours.md), which uses a computer check |
| 4 | $6$ | Theorem 3 of [the page for four colours](proof-cycles-four-colours.md), which uses a computer check; the value was claimed earlier by Qiao, Lu and Ying |
| 5 to 19 | $2k-2$ | only the text of Qiao, Lu and Ying, which is not peer reviewed and which we have not checked |
| 20 to 24 | $2k-2$ | our pages for [20](proof-cycles-twenty-colours.md), [21 and 22](proof-cycles-twenty-one-colours.md), [23 and 24](proof-cycles-twenty-three-colours.md) colours; they quote results from the same text and depend on it |
| every $k\ge5$ | between $2k-2$ and $2k-1.52$ | Lemma 1 below and Theorem 3 of [this page](proof-cycles-five-or-more-colours-3.md), which does not depend on the text of Qiao, Lu and Ying |
| every $k\ge24$ | at most $2k-\frac74+\frac{7.5}k$ | the same Theorem 3 |
| $k\to\infty$ | $2k-\frac74+o(1)$ | the line above, and Theorem B of [Many colours](proof-cycles-many-colours.md) with its [second part](proof-cycles-many-colours-2.md) |
| every $k\ge4.3\cdot10^{29}$ | at least $2k-2+\frac1{2024}$ | the Theorem of [Many colours: an explicit bound](proof-cycles-many-colours-explicit.md) |

The lower bound $M(k)\ge3$ for $k=2$ comes from the deck with a card of weight 2 that has the value $\frac12$ in the first colour and the value $0$ at a label $L$ of the second colour, and a card of weight 1 that has the value $1$ at $L$ and the value $0$ at another label of the first colour. The pages named in this table have not been read by a human expert either.

**What is not covered.**

- Shorter cycles. For $n$ below $k^{38}$ the upper half (a) says nothing, and nothing on this page decides whether the number $2k-\frac74$ is still right there. For $n$ between $(2+\delta)\log k/\log\log k$ and $k^{38}$ the page [proof-cycles-middle.md](proof-cycles-middle.md) gives only the leading factor, $R_k(C_{2n})=(2+o(1))kn$. For $n\le(\frac43-\delta)\log k/\log\log k$ that page shows that $R_k(C_{2n})$ is at least about $4kn$. So a formula with the constant $M(k)$ cannot hold for all $n$.
- Exact values of $R_k(C_{2n})$.
- The value of $M(k)$. Theorem 1 says nothing about it, and apart from Lemma 1 this page does not either.
- We did not try to find the smallest exponents. The numbers are large: if $n=k^{39}$, then (a) says something for some $\varepsilon\lt1$ only when $k$ is above about $6\cdot10^{73}$.

## 2. Earlier work, and what is different here

**The finite model.** C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths) (github.com/Conrules/four-vertex-paths-in-partitionable-graphs, folder 21-long-cycles-paths), posted on 22 December 2026 and not peer reviewed, state for every fixed $k\ge2$ that $R_k(C_{2n})/n$ and $2R_k(P_r)/r$ converge to one number, the solution of a finite weighing problem. It is the number $M(k)$ in another notation. They also state $M(k)=2k-2$ for $5\le k\le19$, a bound below $2k-\frac74$ for every $k\ge20$, and exact five-colour values for long cycles. So for fixed $k$ the limit in Theorem 1, and the upper bound $2k-\frac74$ for $k\ge20$, are in their text, and it is earlier than our pages. What Theorem 1 adds is the explicit range of $n$, which is a power of $k/\varepsilon$, and hence statements in which $k$ grows with $n$. Our proof does not use their text.

**Connected matchings.** The usual way from a colouring to a finite problem goes back to T. Łuczak (1999): the regularity lemma turns long cycles into large matchings in one component of a colour. It was used for three colours by A. Figaj and T. Łuczak (The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007). S. Letzter (An improvement on Łuczak's connected matchings method, Bull. Lond. Math. Soc. 54, 2022) strengthens it, so that connected matchings in complete graphs are enough; Qiao, Lu and Ying use this form. C. Knierim and P. Su (Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26) proved $R_k(C_{2n})\le(2k-1)n+o(n)$ for $k\ge4$. These results give an error $o(n)$ for fixed $k$. Since they use the regularity lemma, they give no bound on $n$ that is a power of $k/\varepsilon$. Section 4 on this page takes the place of the random choice of clusters, and Sections 5 to 7 take the place of the regularity lemma.

**Polynomial length.** E. Davies, M. Jenssen and B. Roberts (Multicolour Ramsey numbers of paths and even cycles, European J. Combin. 63, 2017, arXiv 1606.00762, Theorem 1) proved without the regularity lemma that $R_k(P_r)\le(k-\frac14+\frac1{2k})r$ for $k\ge4$ and $r\ge64k$. Their range is much larger than ours, down to a multiple of $k$, but the constant is weaker: it exceeds the value $\frac12M(k)$ in Corollary 4 by more than $\frac12$ for large $k$. Our page [proof-cycles-long.md](proof-cycles-long.md) has $R_k(C_{2n})\le(2+\varepsilon)kn$ for $n\ge C(\varepsilon)\log k$, which gives only the leading factor.

**The lower bound** $R_k(C_{2n})\ge2(k-1)(n-1)+2$ for all $k,n\ge2$ is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi (New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22, 2006).

**Is Theorem 1 known?** We found no earlier bound with the right constant, $M(k)+o(1)$ or $2k-\frac74+o(1)$, for $n$ of polynomial size in $k$. Our search was limited, and we may have missed something.

## 3. What is used

**Lemma 1.** $2k-2\le M(k)\le2k$ for every $k\ge2$.

*Proof.* Take $2(k-1)$ cards $A_i$, $B_i$ with $1\le i\le k-1$, all of weight 1. In colour $i\le k-1$ there are two labels, $a_i$ and $b_i$. The card $A_i$ has the value 1 at $a_i$ and $B_i$ has the value 1 at $b_i$. For $j\gt i$ the cards $A_j$, $B_j$ have the value 0 at $a_i$, $b_i$, in this order. For $j\lt i$ the cards $A_j$, $B_j$ have the value 0 at $b_i$, $a_i$, in this order. In colour $k$ both $A_i$ and $B_i$ have the value $\frac12$ at a label $c_i$. All loads are 1. The cards $A_i$, $B_i$ meet at $c_i$. Let $i\lt j$. Then $A_i$ meets $A_j$ at $a_i$ and $B_j$ at $b_j$, and $B_i$ meets $B_j$ at $b_i$ and $A_j$ at $a_j$. So this is a deck of weight $2k-2$.

For the upper bound take a deck of weight $W$. At a label let $H$, $Q$, $I$ be the weights of the cards that have there the value 1, $\frac12$, 0. So $H+\frac Q2\le1$. The ordered pairs $(x,y)$, also with $x=y$, that meet at this label have the total weight $\sum w_xw_y=H^2+2HQ+2HI+Q^2=2(H+Q+I)-D$ with

$$D=H(2-H)+Q(2-2H-Q)+2I(1-H)\ge0 .$$

All ordered pairs meet somewhere, and the sum of $H+Q+I$ over all labels is $kW$. So $W^2\le2kW$. ∎

**Mixing graphs.** Let $H$ be a graph on a set $W$ of $h$ points. For $X,Y\subseteq W$ let $E(X,Y)$ be the number of ordered pairs $(u,v)$ such that $uv$ is an edge and exactly one of the statements $u\in X$, $v\in Y$ is true. Let $0\lt\rho\lt1$. $H$ is *mixing* (with the constant $\rho$) if $E(X,Y)\ge\rho z(2h-z)$ for all $X,Y\subseteq W$, where $z=|X|+|Y|$. A bipartite graph $H$ is *bimixing* (with the constant $\rho$) if for all $X\subseteq W$ at least $\rho|X|(h-|X|)$ edges join $X$ to $W\setminus X$.

**(Q1)** This is Lemma 1 of the page [proof-cycles-one-even.md](proof-cycles-one-even.md): Let $G$ be a graph on $N$ points and $0\lt\rho\lt1$. One can delete at most $2.5\rho N^2$ edges and split the set of points into parts, so that no remaining edge joins two parts, and the remaining graph on each part is mixing, or bipartite and bimixing, with the constant $\rho$.

For $0\lt\rho\le\frac1{250}$ put

$$\Lambda=\ln\frac1\rho,\qquad s=\left\lfloor\frac{5\Lambda}\rho\right\rfloor,\qquad p=\text{the even one of }s,\ s+1,\qquad g(h)=(p-1)\left\lceil\frac4{\rho^2}\ln(h^2p)\right\rceil .$$

So $\Lambda\gt5.52$ and $p\le\frac{5\Lambda}\rho+1$. For a graph with $h$ points and a set $X$ of points let $\Gamma(X)$ be the set of all points with at least $\frac{\rho^2}4h$ neighbours in $X$, and let $N(a)$ be the set of neighbours of $a$.

**(Q2)** This is the statement quoted in Section 2 of the page [proof-cycles-one-even.md](proof-cycles-one-even.md) from [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md) (proof of Lemma 2, parts (i) and (ii)) for mixing graphs, and Lemma 2 of the first page for bimixing graphs: Let $H$ be mixing, or bipartite and bimixing, with the constant $\rho\le\frac1{250}$, and with $h$ points and $g(h)\le h$. For every point $a$ there are sets $X_1\subseteq N(a)$ and $X_{i+1}=\Gamma(X_i)$ for $i\ge1$ such that for every $j\ge s$ the following holds. If $H$ is mixing, then $X_j$ is the set of all points. If $H$ is bimixing and $j$ is even, then $X_j$ is the full side that contains $a$.

We use it for $j=p$.

**(Q3)** This is Lemma 1 of the page [Many colours](proof-cycles-many-colours.md): Let a deck with $k$ colours, $c$ cards and total weight $W$ be given. For every $n\ge2$ there is a colouring of a complete graph on at least $Wn-c$ points with $k$ colours that has no one-coloured cycle of length $2n$ or more. For every $r\ge3$ there is one on at least $\frac W2(r-1)-c$ points without a one-coloured path on $r$ points.

**Standard facts.**

- *Tails.* Let $Y$ be a sum of independent random variables with values in $[0,1]$ and let $\mu$ be its mean. Then $P(Y\le\frac\mu2)\le e^{-\mu/8}$, and $P(Y\gt(1+\lambda)\mu_1)\le e^{-\lambda^2\mu_1/3}$ for $0\lt\lambda\le1$ and $\mu_1\ge\mu$. The first bound also holds for the number of points that a random set of fixed size has in a given set (W. Hoeffding 1963). In the first bound $\mu$ may be replaced by any smaller positive number on both sides.
- *Linear programs.* Duality; a linear program with variables $\ge0$ that has an optimum has one at a vertex.
- *Flows.* If all capacities are integers, a linear function on the flows of a finite network takes its maximum at an integral flow, if it has a maximum.
- *Covers.* A *fractional cover* of a graph gives every point $x$ a number $y_x\ge0$ with $y_x+y_z\ge1$ for every edge $xz$. Among the covers with the least sum there is one with values in $\lbrace0,\frac12,1\rbrace$.

**Plan of the proof of (a).** Suppose that there is a colouring without a one-coloured $C_{2n}$ on slightly more than $M(k)n$ points.

1. Delete few edges, so that every colour splits into mixing and bimixing parts (Q1).
2. Delete few more edges, so that what is left of each part has a fractional cover with sum at most about $n$ (Lemma 5, Section 7). If this were not possible, then the part would have a fractional matching of total weight more than $n$, spread thinly over the edges. From it we get few disjoint paths with together more than $2n$ edges (Lemma 4, Section 6), and we can join them and close them to a cycle with exactly $2n$ edges (Lemma 3, Section 5).
3. Now every point gives a card: its labels are the components, or groups of small components, and its values are the values of the covers. Two points whose edge was kept meet. The loads are at most about $n$. If all pairs met, this would be a deck after dividing by $n$.
4. A few pairs do not meet. A random sample of about $k^3/\varepsilon$ points, up to logarithms, contains almost no such pair, and it already sees the bound $M(k)$ (Lemma 2, Section 4).

## 4. The sampling lemma

Let $V$ be a set of $N$ points. Every point has in each of $k$ colours a label and a value in $\lbrace0,\frac12,1\rbrace$, as a card has. Let $\mathcal L$ be a finite set of labels that contains all labels used, and $D=|\mathcal L|$. For a label $l$ and a point $x$ let $x(l)$ be the value of $x$ at $l$ if $x$ has the label $l$, and $0$ otherwise.

**Lemma 2.** Let $0\lt q\le\frac1{10}$, $D\ge12$, $t=\frac{40}q\ln\frac1q$ and $m=\lceil Dt\rceil$. Let $B\gt0$ with $\sum_{x\in V}x(l)\le B$ for every label $l$. Suppose that at most $\tau N^2$ unordered pairs of different points of $V$ do not meet, where $\tau\le\frac q{5m}$, and that $N\ge\frac{20m}q$. Then

$$N\le\frac{M(k)B}{1-q} .$$

*Proof.* Draw points $x_1,\dots,x_m$ of $V$ independently and uniformly. Call a pair $i\lt j$ of indices *bad* if $x_i=x_j$ or if $x_i$ and $x_j$ do not meet. A given pair is bad with probability at most $\frac1N+2\tau$. So the mean number of bad pairs is at most $\frac{m^2}{2N}+\tau m^2$, and with probability at least $\frac12$ it is at most $\frac{m^2}N+2\tau m^2$. Suppose that this is the case. Delete one index of every bad pair. The points of the remaining indices are different and any two of them meet. So at most one of them has only the value 0. Delete its index, if there is one. The number of deleted indices is at most

$$\frac{m^2}N+2\tau m^2+1\le\frac{qm}{20}+\frac{2qm}5+1\le0.451qm\le\frac q2(m-D) .\qquad(1)$$

Here $1\le0.001qm$, because $qm\ge40\cdot12\cdot\ln10\gt1100$, and $m-D\ge(1-\frac1t)m$ with $t\ge400\ln10\gt900$. Let $S'$ be the set of the remaining indices. It is not empty, and the points $x_i$, $i\in S'$, have all properties of the cards of a deck, except that they have no weights yet.

*A linear program.* Look for numbers $y_l\ge0$, $l\in\mathcal L$, with $\sum_ly_lx_i(l)\ge1$ for all $i\in S'$ and with the least sum. Such numbers exist, because each of these points has a value $\ge\frac12$. By duality the least sum is the largest value of $\sum_{i\in S'}w_i$ for weights $w_i\ge0$ with $\sum_iw_ix_i(l)\le1$ for all $l$. The points with $w_i\gt0$ form a deck. So the least sum is at most $M(k)$. It is taken at a vertex $y$ of the polyhedron. A vertex is the only solution of $D$ of the equations that hold in it. So there are a set $S\subseteq S'$ of indices and a set $Z\subseteq\mathcal L$ of labels with $|S|+|Z|=D$ such that $y$ is the only solution of

$$\sum_ly_lx_i(l)=1\ (i\in S),\qquad y_l=0\ (l\in Z) .\qquad(2)$$

*Exceptional events.* We say that a point $x$ *violates* $y$ if $\sum_ly_lx(l)\lt1$. Consider any pair $(S,Z)$ with $S\subseteq\lbrace1,\dots,m\rbrace$, $Z\subseteq\mathcal L$ and $|S|+|Z|=D$. Let $\mathcal E(S,Z)$ be the event that (2) has exactly one solution $y$, that this solution is $\ge0$, that at least $qN$ points of $V$ violate $y$, and that at most $\frac q2(m-D)$ of the indices $i\notin S$ have a point $x_i$ that violates $y$. Fix the points $x_i$ with $i\in S$. Then $y$ is fixed, and the other points are still independent and uniform. There are at least $m-D$ of them, and each violates $y$ with probability at least $q$. So $P(\mathcal E(S,Z))\le e^{-q(m-D)/8}$.

The number of pairs $(S,Z)$ is $\binom{m+D}D\le\left(\frac{e(m+D)}D\right)^D$. We have $\frac{m+D}D\le t+\frac{13}{12}$ and $m-D\ge D(t-1)$. Let $\ell=\ln\frac1q$, so $\ell\ge\ln10$ and $t=\frac{40}q\ell$. Then

$$1+\ln\left(t+\frac{13}{12}\right)-\frac{q(t-1)}8\le1+\left(\ln40+\ln\ell+\ell+0.002\right)-5\ell+0.0125\le4.71+\ln\ell-4\ell\lt-3.6 ,$$

because $\ln40\lt3.69$ and $\ln\ell-4\ell$ decreases for $\ell\ge\ln10$, where it is less than $-8.37$. So with probability at least $1-e^{-3.6D}\gt\frac34$ none of the events $\mathcal E(S,Z)$ occurs.

*End.* So there is a sample for which (1) holds and no $\mathcal E(S,Z)$ occurs. Let $y$ be the vertex above and $(S,Z)$ a pair that belongs to it. If $x_i$ violates $y$, then $i\notin S'$, so $i$ was deleted. By (1) there are at most $\frac q2(m-D)$ such indices. As $\mathcal E(S,Z)$ does not occur, fewer than $qN$ points of $V$ violate $y$. Hence

$$(1-q)N\le\sum_{x\in V}\sum_ly_lx(l)=\sum_ly_l\sum_{x\in V}x(l)\le B\sum_ly_l\le BM(k) .$$

This is the claim. ∎

*Remark.* The set of deleted indices depends on the whole sample. This does no harm, because the events $\mathcal E(S,Z)$ are defined without it, and only the number of deleted indices enters. That a few constraints determine a vertex, and that therefore a small sample is enough, is a well-known idea in random sampling for linear programs.

## 5. Reservoirs

In this section $0\lt\rho\le\frac1{250}$, $\Lambda$ and $p$ are as in Section 3, and $\sigma=\log_2\frac1\rho+2$. As $\frac1{\ln2}\lt1.4428$ and $0.367\Lambda\gt2$, we have $\sigma\le1.81\Lambda$. Let $H$ be a graph on a set $W$ of $h$ points that is mixing, or bipartite and bimixing, with the constant $\rho$.

**The double cover.** If $H$ is bimixing, let $F=H$ and $f=h$. If $H$ is mixing, let $F$ be the graph with the points $(u,0)$ and $(u,1)$, $u\in W$, and with the edges from $(u,0)$ to $(v,1)$ and from $(v,0)$ to $(u,1)$ for every edge $uv$ of $H$, and let $f=2h$. In both cases $F$ is a bipartite graph with $f$ points. Let $\pi$ be the projection from $F$ to $W$ (the identity if $F=H$). It maps edges to edges, and on each side of $F$ it is injective. Every set $Z$ of points of $F$ satisfies

$$\text{at least }\rho|Z|(f-|Z|)\text{ edges of }F\text{ join }Z\text{ to the other points.}\qquad(3)$$

For bimixing $H$ this is the definition. For mixing $H$ let $X$ and $Y$ be the sets of all $u$ with $(u,0)\in Z$ and of all $v$ with $(v,1)\in Z$. The edges of $F$ correspond to the ordered pairs $(u,v)$ for which $uv$ is an edge of $H$, and such an edge leaves $Z$ if and only if exactly one of $u\in X$, $v\in Y$ is true. So their number is $E(X,Y)$, and (3) is the definition again.

With $|Z|=1$, (3) says that all degrees in $F$ are at least $\rho(f-1)$.

**Lemma 3.** Let $J\ge1$, $r$ and $r_0$ be integers with

$$r\ge\frac{72J}{\rho^2},\qquad r\ge\frac{16}{\rho^2}\ln(16h^2),\qquad r_0\ge\frac{32}{\rho^2}\ln(4h^2p),\qquad r_0\ge\frac{8p}{\rho^2},\qquad\sigma r+r_0\le h,\qquad g(h)\le h .$$

Then there are disjoint sets $R$ and $R_0$ of points of $H$ with $|R|\le\sigma r$ and $|R_0|=r_0$ that have the following two properties.

(i) Let $a_1,b_1,\dots,a_J,b_J$ be points outside $R$ with $a_i\ne b_i$ for all $i$. Then there are paths $T_1,\dots,T_J$ in $H$ such that $T_i$ joins $a_i$ to $b_i$, all inner points of the paths lie in $R$, and no point is an inner point of two of them.

(ii) Let $a\ne b$ be points outside $R_0$, on the same side if $H$ is bipartite. Then they are joined by a path in $H$ with exactly $p$ edges and with all inner points in $R_0$.

In (i) the points $a_1,\dots,b_J$ need not be different, and nothing is said about the lengths.

*Proof. Growing sets.* Let $a$ be a point of $F$. Let $Z_1$ consist of $a$ and its neighbours in $F$. Given $Z_i$ with $z_i=|Z_i|\lt\frac34f$, let $Z_{i+1}$ consist of $Z_i$ and all points outside $Z_i$ with at least $\frac\rho2z_i$ neighbours in $Z_i$. We say that these points *enter at step* $i$. Stop at the first $Z_I$ with at least $\frac34f$ points. We have $z_1\ge1+\rho(f-1)\ge\rho f$.

Let $i\lt I$. By (3) at least $\rho z_i(f-z_i)$ edges leave $Z_i$. The points outside $Z_i$ that do not enter receive at most $\frac\rho2z_i(f-z_i)$ of them. So the entering points receive at least $\frac\rho2z_i(f-z_i)$, and each of them receives at most $z_i$. Hence

$$z_{i+1}-z_i\ge\frac\rho2(f-z_i)\gt\frac{\rho f}8 .\qquad(4)$$

So the process stops. Step $i$ has the *scale* $j$ if $2^j\rho f\le z_i\lt2^{j+1}\rho f$. By (4) at most $8\cdot2^j+1\le9\cdot2^j$ steps have the scale $j$. As $z_i\lt f$, the scales are integers from 0 to $\lfloor\log_2\frac1\rho\rfloor$, so there are at most $\log_2\frac1\rho+1$ of them.

*The random choice.* Choose disjoint sets at random: for each scale $j$ a set $R_j'$ of $r$ points of $H$, one more set $R'$ of $r$ points, and a set $R_0$ of $r_0$ points. This is possible since $\sigma r+r_0\le h$. Let $R$ be the union of $R'$ and all $R_j'$. So $|R|\le\sigma r$. Each of the sets, taken alone, is a uniform random set of its size. We claim that with positive probability the following three statements hold.

(α) If $a$ is a point of $F$ and a point $x$ enters at a step $i$ of scale $j$ in the process of $a$, then at least $\frac14\rho^22^jr$ points of $R_j'$ are projections of neighbours of $x$ in $Z_i$.

(β) If $a$, $b$ are points of $F$ and $Z^a$, $Z^b$ are the last sets of their processes, then at least $\frac r8$ points of $R'$ are projections of points of $Z^a\cap Z^b$.

(γ) If $a$ is a point of $H$, $1\le i\le p-1$ and $v\in X_{i+1}$, where $X_1,X_2,\dots$ are the sets of (Q2) for $a$, then $v$ has at least $p$ neighbours in $X_i\cap R_0$.

For (α): $x$ has at least $\frac\rho2z_i\ge\frac12\rho^22^jf$ neighbours in $Z_i$. They lie on one side of $F$, so their projections are different. The mean number of these projections in $R_j'$ is at least $\frac12\rho^22^jf\cdot\frac rh\ge\frac12\rho^22^jr$. So (α) fails for given $a$ and $x$ with probability at most $e^{-\rho^2r/16}\le\frac1{16h^2}$. There are at most $f^2\le4h^2$ pairs $(a,x)$. So (α) fails with probability at most $\frac14$.

For (β): $|Z^a\cap Z^b|\ge\frac f2$, so $Z^a\cap Z^b$ has at least $\frac f4\ge\frac h4$ points on one of the sides of $F$. The mean number of their projections in $R'$ is at least $\frac r4$. So (β) fails for given $a$, $b$ with probability at most $e^{-r/32}$. This is at most $\frac1{16h^2}$, because $r\ge\frac{16}{\rho^2}\ln(16h^2)$ and $\rho\le\frac1{250}$. There are at most $4h^2$ pairs, so (β) fails with probability at most $\frac14$.

For (γ): $v$ has at least $\frac{\rho^2}4h$ neighbours in $X_i$. The mean number of those in $R_0$ is at least $\frac{\rho^2}4r_0$. So with probability at least $1-e^{-\rho^2r_0/32}\ge1-\frac1{4h^2p}$ there are at least $\frac{\rho^2}8r_0\ge p$ of them. There are fewer than $h^2p$ triples $(a,v,i)$. So (γ) fails with probability at most $\frac14$.

So all three hold for some choice. We fix it.

*Proof of (i).* We construct the paths one after the other. Let $a$, $b$ be the points to be joined now. If $H$ is mixing, we work in $F$ with $(a,0)$ and $(b,0)$, and otherwise with $a$ and $b$ themselves. A point of $R$ is *used* if it is an inner point of an earlier path or was already taken for the present path. By (β) at least $\frac r8$ points of $R'$ are projections of points of $Z^a\cap Z^b$. We take $x\in Z^a\cap Z^b$ over an unused one of them. From $x$ we go down to $a$. As long as we are at a point that entered at a step $i$ of scale $j$ in the process of $a$, we go to a neighbour in $Z_i$ that lies over an unused point of $R_j'$. Such a neighbour exists by (α), as long as fewer than $\frac14\rho^22^jr$ points of $R_j'$ are used. In this way the number of the step at which the present point entered gets smaller each time, until the point lies in $Z_1$. It lies over a point of $R$, so it is not $a$, and hence it is a neighbour of $a$. In the same way we go from $x$ down to $b$. The projections of the points between $a$ and $b$ are different points of $R$. So the projection of the whole walk is a path in $H$ from $a$ to $b$.

One descent uses at most one point of $R_j'$ for each step of scale $j$. So one path uses at most $18\cdot2^j$ points of $R_j'$ and one point of $R'$. All $J$ paths together need at most $18\cdot2^jJ\le\frac14\rho^22^jr$ points of $R_j'$ and $J\le\frac r8$ points of $R'$. So there is always an unused point.

*Proof of (ii).* By (Q2) and since $p\ge s$ is even, $b\in X_p$ for the sets $X_i$ of $a$. Put $x_p=b$. For $i=p-1,\dots,1$ let $x_i$ be a neighbour of $x_{i+1}$ in $X_i\cap R_0$ that is different from $x_{i+2},\dots,x_{p-1}$. These are at most $p-2$ points, so $x_i$ exists by (γ). As $x_1\in X_1\subseteq N(a)$, and $a$, $b$ are not in $R_0$, this gives the path $a,x_1,\dots,x_{p-1},b$. ∎

## 6. Few disjoint paths with many edges

A *fractional matching* $w$ of a graph gives every edge $e$ a number $w_e\ge0$ such that the sum at every point is at most 1. Its *total weight* is $\sum_ew_e$.

**Lemma 4.** Let $G$ be a graph with at most $h$ points, $w$ a fractional matching of $G$ of total weight $v$ with $w_e\le c$ for every edge $e$, and $L\ge2$ an integer. Put $E=\sqrt{2cLhv}$. Then $G$ contains at most $\left\lceil\frac{2v}L+E\right\rceil$ pairwise disjoint paths that have together at least $2v-\frac{2v}L-E$ edges.

*Proof.* Let $d(x)\le1$ be the sum of $w$ at the point $x$. So $\sum_xd(x)=2v$. Put every point into one of the layers $1,\dots,L$, independently and uniformly. An edge between layer $i$ and layer $i+1$ is directed from $i$ to $i+1$ and gets the flow $Lw_e$. Other edges, and edges with $w_e=0$, are not used. Let $\mathrm{out}(x)$ and $\mathrm{in}(x)$ be the sums of the flow on the edges that start and end in $x$.

An edge is directed with probability $\frac{2(L-1)}{L^2}$. So the whole flow has the mean $2v\frac{L-1}L$.

Let $x$ be in a layer $i\lt L$. Given this, $\mathrm{out}(x)$ has the mean $d(x)$ and a variance of at most $\sum_{e\ni x}\frac1L(Lw_e)^2\le Lcd(x)$. The mean of $\max(0,\mathrm{out}(x)-d(x))$ is half the mean of $|\mathrm{out}(x)-d(x)|$, hence at most $\frac12\sqrt{Lcd(x)}$. In layer $L$ we have $\mathrm{out}(x)=0$. The same holds for $\mathrm{in}(x)$. So the sum of all these excesses, of both kinds and over all $x$, has a mean of at most

$$\sum_x\sqrt{Lcd(x)}\le\sqrt{Lch\cdot2v}=E .$$

Multiply the flow on an edge from $x$ to $y$ by $\min\left(1,\frac{d(x)}{\mathrm{out}(x)}\right)$ and by $\min\left(1,\frac{d(y)}{\mathrm{in}(y)}\right)$. The whole flow then loses at most the sum of all excesses. Afterwards outflow and inflow at $x$ are at most $d(x)$. So for some choice of the layers we have a flow $\varphi$ on the directed edges with outflow and inflow at most $d(x)$ at every $x$, and with the sum

$$\Phi=\sum_e\varphi(e)\ge2v-\frac{2v}L-E .$$

Now let a source send to every $x$ what is missing if the outflow is larger than the inflow, and let a sink receive from $x$ what is left in the other case. Through $x$ then runs the larger one of inflow and outflow, and this is at most $d(x)\le1$. The source sends the sum of these numbers minus $\Phi$, so at most $2v-\Phi\le\frac{2v}L+E$.

So there is a flow in which at most 1 runs through every point, the source sends at most $K=\left\lceil\frac{2v}L+E\right\rceil$, and the sum over the directed edges of $G$ is at least $2v-\frac{2v}L-E$. (To write the two bounds as capacities of edges, split every point into two that are joined by an edge, and put an edge of capacity $K$ before the source.) All capacities are integers, so there is an integral flow with these properties. The directed edges go from one layer to the next, so there is no directed cycle. Hence the integral flow consists of at most $K$ paths from the source to the sink, and no two of them have a point of $G$ in common. Without the source and the sink they are the paths that we want. (Some of them may be single points. They have no edges, and we can leave them out.) ∎

## 7. A part without a cycle of length 2n

**Lemma 5.** Let $0\lt\rho\le\frac1{250}$ and $0\lt\kappa\le\frac1{10}$, and let $\Lambda$, $p$, $g$, $\sigma$ be as above. Let $H$ be a graph with $h\gt2n$ points that is mixing, or bipartite and bimixing, with the constant $\rho$, and that contains no $C_{2n}$. Suppose that

$$g(h)\le h,\qquad(5)$$

$$1.02\left(\frac{16\sigma}{\rho^2}\ln(16h^2)+\sigma+\frac{32}{\rho^2}\ln(4h^2p)+\frac{8p}{\rho^2}+1\right)\le\frac{\kappa n}{16},\qquad(6)$$

$$\kappa\rho^2n\ge104250\Lambda .\qquad(7)$$

Then one can delete at most $2.52\cdot10^{12}\frac{\Lambda^3h}{\kappa^4\rho^6}$ edges of $H$ such that the remaining graph has a fractional cover with sum at most $(1+\kappa)n$.

*Proof.* Put

$$c=\frac{\kappa^3\rho^6n}{6\cdot10^{11}\Lambda^3h},$$

and let $v_0$ be the largest total weight of a fractional matching $w$ of $H$ with $w_e\le c$ for all edges. By duality $v_0$ is the least value of $\sum_xy_x+c\sum_ez_e$ for numbers $y_x,z_e\ge0$ with $y_x+y_{x'}+z_e\ge1$ for every edge $e=xx'$.

*First case.* Let $v_0\le(1+\frac\kappa2)n$. Take numbers $y_x$, $z_e$ with this least value. Delete all edges with $z_e\ge\frac\kappa4$. There are at most

$$\frac{4v_0}{c\kappa}\le\frac{4\cdot1.05n}{c\kappa}=2.52\cdot10^{12}\frac{\Lambda^3h}{\kappa^4\rho^6}$$

of them. For every other edge $y_x+y_{x'}\ge1-\frac\kappa4$. So the numbers $y_x/(1-\frac\kappa4)$ are a cover of the remaining graph. Its sum is at most $(1+\frac\kappa2)n/(1-\frac\kappa4)\le(1+\kappa)n$, because $(1+\kappa)(1-\frac\kappa4)-(1+\frac\kappa2)=\frac{\kappa(1-\kappa)}4\ge0$.

*Second case.* Let $v_0\gt(1+\frac\kappa2)n$. We construct a $C_{2n}$, which is a contradiction. Put

$$J_1=\frac{\kappa\rho^2n}{2085\Lambda},\qquad J=\lfloor J_1\rfloor,$$

so $J_1\ge50$ by (7). Let $r$ and $r_0$ be the least integers that satisfy the first four conditions of Lemma 3. Then

$$\sigma r+r_0\le\frac{72\sigma J}{\rho^2}+\left(\frac{16\sigma}{\rho^2}\ln(16h^2)+\sigma+\frac{32}{\rho^2}\ln(4h^2p)+\frac{8p}{\rho^2}+1\right)\le\frac{72\cdot1.81}{2085}\kappa n+\frac{\kappa n}{16\cdot1.02}\lt\frac{\kappa n}8 ,$$

since $0.06251+0.06128\lt0.125$. This is less than $h$. So Lemma 3 gives sets $R$ and $R_0$.

*The paths.* Take a fractional matching with $w_e\le c$ and total weight $v_0$, and give up all edges that meet $R\cup R_0$. As the sum at a point is at most 1, this costs at most $\frac{\kappa n}8$. So the graph $G$ that $H$ induces outside $R\cup R_0$ has a fractional matching with $w_e\le c$ of total weight more than $(1+\frac{3\kappa}8)n$. Multiply it by a number less than 1 such that the total weight is exactly $v=(1+\frac{3\kappa}8)n$. So $n\le v\le1.0375n$. We apply Lemma 4 to it, with $h$ and with $L=\left\lceil\frac{7000\Lambda}{\kappa\rho^2}\right\rceil\le\frac{7001\Lambda}{\kappa\rho^2}$. We have

$$\frac{2v}L\le\frac{2.075}{7000}\cdot\frac{\kappa\rho^2n}\Lambda\lt2.965\cdot10^{-4}\frac{\kappa\rho^2n}\Lambda,$$

$$E^2=2cLhv\le\frac{2\cdot7001\cdot1.0375}{6\cdot10^{11}}\left(\frac{\kappa\rho^2n}\Lambda\right)^2,\qquad\text{so}\qquad E\lt1.557\cdot10^{-4}\frac{\kappa\rho^2n}\Lambda .$$

Since $2085\cdot(2.965+1.557)\cdot10^{-4}\lt0.943$, we have $\frac{2v}L+E\le0.943J_1$. So the number of paths is at most $0.943J_1+1\le J_1-1\lt J$, because $0.057J_1\gt2$. The number of their edges is at least $2v-J_1\ge2n+\frac{3\kappa n}4-\frac{\kappa n}{2085}\gt2n$. So we have at most $J$ disjoint paths outside $R\cup R_0$, with together more than $2n$ edges. We leave out paths without edges.

*The cycle.* By Lemma 3 (i) we can join the end of each of these paths to the beginning of the next one, through $R$. Together this is one path $P$ with more than $2n$ edges. It has no point in $R_0$. By (7) we have $p\le\frac{6\Lambda}\rho\lt n$. Take a part of $P$ that is a path with exactly $2n-p$ edges, and let $a\ne b$ be its ends. As $2n-p$ is even, $a$ and $b$ are on the same side if $H$ is bipartite. By Lemma 3 (ii) they are joined by a path with exactly $p$ edges whose inner points lie in $R_0$. Both paths together are a $C_{2n}$ in $H$. ∎

*Remark.* Some deletion is needed in general. Take many disjoint complete graphs on $t\ge2$ points each, and $b$ more points that are joined to everything, with $t\lt2n$ and $b(t+1)\lt2n$. A cycle that is not inside one of the complete graphs goes back to one of the $b$ points after at most $t$ other points. So it has at most $b(t+1)\lt2n$ points, and there is no $C_{2n}$. But every fractional cover has at least the sum $\frac t2$ on each of the complete graphs, together much more than $n$ if there are many. The lemma deletes the edges inside the small complete graphs. (This remark is not used.)

## 8. Proof of Theorem 1

**8.1. The numbers.** Let $k\ge2$ and $0\lt\varepsilon\lt1$. Put

$$q=\kappa=\frac\varepsilon{5k},\qquad D=3k^2,\qquad m=\left\lceil D\cdot\frac{40}q\ln\frac1q\right\rceil,\qquad\rho=\frac q{25km},\qquad\Lambda=\ln\frac1\rho,\qquad n_0=1.01\cdot10^{12}\frac{\Lambda^3}{k\kappa^4\rho^7} .$$

Each number depends only on the earlier ones. We have $q\le\frac1{10}$ and $D\ge12$. Moreover $\frac1\rho=\frac{25km}q\ge3000k^3q^{-2}\ln\frac1q\ge3000\cdot8\cdot100\cdot2.3\gt5\cdot10^6$. So $\rho\lt\frac1{250}$, $\Lambda\gt15.4$ and $k\rho\le1$. Hence for $n\ge n_0$

$$n\ge10^{12}\frac{\Lambda^3}{\kappa^4\rho^6} .\qquad(8)$$

**8.2. The conditions of Lemma 5.** Let $n\ge n_0$ and $2n\lt h\le3kn$. We show that (5), (6), (7) hold. By (8), $n$ is at least $k$, $p$ and $\frac1\rho$; recall $p\le\frac{5\Lambda}\rho+1\le\frac{6\Lambda}\rho$. We use $\ln x\le\sqrt x$ for $x\ge1$.

- (7) follows at once from (8).
- (5): We have $\ln(h^2p)\le3\ln h\le3\sqrt h$. So $g(h)\le p\left(\frac{12}{\rho^2}\sqrt h+1\right)\le\frac{6\Lambda}\rho\cdot\frac{13}{\rho^2}\sqrt h=\frac{78\Lambda}{\rho^3}\sqrt h$. This is at most $h$, because $h\ge\frac{6084\Lambda^2}{\rho^6}$ by (8).
- (6): We have $16h^2\le144k^2n^2\le144n^4$ and $4h^2p\le36n^5$, so $\ln(16h^2)\le5\ln n$ and $\ln(4h^2p)\le6\ln n$. With $\sigma\le1.81\Lambda$, $p\le\frac{6\Lambda}\rho$ and $\sigma+1\le2\Lambda\le\frac\Lambda{\rho^3}$ the bracket in (6) is at most

$$\frac1{\rho^2}\left(144.8\Lambda\ln n+192\ln n+\frac{48\Lambda}\rho+\frac\Lambda\rho\right)\le\frac\Lambda{\rho^2}\left(158\ln n+\frac{49}\rho\right) ,$$

because $192\le12.5\Lambda$. So (6) holds if $n\ge\frac{16.32\Lambda}{\kappa\rho^2}\left(158\ln n+\frac{49}\rho\right)$. As $16.32\cdot158\lt2600$ and $16.32\cdot49\lt800$, and as $\ln n\le\sqrt n$, it is enough that $\sqrt n\ge\frac{5200\Lambda}{\kappa\rho^2}$ and $n\ge\frac{1600\Lambda}{\kappa\rho^3}$. Both follow from (8).

**8.3. The upper bound above the threshold.** We show that $R_k(C_{2n})\le(M(k)+\varepsilon)n$ for all $n\ge n_0$. Put

$$N=\left\lfloor\left(M(k)+0.9\varepsilon\right)n\right\rfloor+1 .$$

As $0.1\varepsilon n\ge1$, we have $N\le(M(k)+\varepsilon)n$. Suppose that there is a colouring of the complete graph on a set $V$ of $N$ points without a one-coloured $C_{2n}$. By Lemma 1, $M(k)\ge2k-2\ge k$ and $M(k)\le2k$, so $kn\le N\le(2k+0.9)n+1\le3kn$.

*Parts.* Apply (Q1) with $\rho$ to the graph of each colour. In each colour at most $2.5\rho N^2$ edges are deleted. By 8.2 we can apply Lemma 5 to every part with more than $2n$ points. In one colour it deletes at most

$$2.52\cdot10^{12}\frac{\Lambda^3N}{\kappa^4\rho^6}\le2.5\rho N^2$$

further edges, all parts together, because $N\ge kn_0\ge1.008\cdot10^{12}\frac{\Lambda^3}{\kappa^4\rho^7}$. Call the edges that are not deleted *kept*. At most $5k\rho N^2=\frac q{5m}N^2$ edges are not kept. Put $B=(1+\kappa)n$. In every part the kept edges have a fractional cover with sum at most $B$: for a part with more than $2n$ points this is Lemma 5, and for a smaller part give every point the number $\frac12$.

*Labels and values.* Let $K$ be a component of the graph of the kept edges of one colour (it may be a single point). It lies in one part. Choose a fractional cover of $K$ with the least sum $\nu(K)$ and with values in $\lbrace0,\frac12,1\rbrace$. Then $\nu(K)\le B$ and $\nu(K)\le\frac12|K|$. In each colour form groups of components: start with one group for each component, and as long as there are two groups in each of which the sum of the numbers $\nu(K)$ is at most $\frac B2$, unite two such groups. Then the sum is at most $B$ in every group. At the end at most one group has a sum of at most $\frac B2$. The sum over all groups is at most $\frac N2$, so fewer than $\frac NB$ groups have a sum of more than $\frac B2$. As $\frac NB\lt\frac{(2k+0.9\varepsilon)n+1}n\le2k+1$, there are at most $2k+1$ groups.

Give every point in each colour its group as label and its number in the cover as value. This gives at most $k(2k+1)\le3k^2=D$ labels. Add labels without points until there are $D$. The sum of the values at a label is at most $B$. If the edge between two points is kept, then they meet: in its colour they lie in one component, so they have the same label, and their values have a sum of at least 1. So at most $\tau N^2$ pairs do not meet, where $\tau=\frac q{5m}$.

*End.* We have $\frac{20m}q=\frac4{5k\rho}\le n\le N$. So Lemma 2 applies. By Lemma 1 and since $\kappa=q$,

$$N\le\frac{1+q}{1-q}M(k)n\le\left(1+\frac94q\right)M(k)n\le M(k)n+\frac94\cdot\frac\varepsilon{5k}\cdot2kn=(M(k)+0.9\varepsilon)n .$$

The second step is $(1+\frac94q)(1-q)-(1+q)=\frac q4(1-9q)\ge0$. But $N\gt(M(k)+0.9\varepsilon)n$. This is a contradiction. ∎

**8.4. The size of the threshold.** Let $Y=\ln\frac{5k}\varepsilon=\ln\frac1q$, so $Y\ge\ln10$. We have $m\le600k^3\varepsilon^{-1}Y+1$, so

$$\frac1\rho=\frac{125k^2m}\varepsilon\le75000\frac{k^5}{\varepsilon^2}Y+\frac{125k^2}\varepsilon\le75007\frac{k^5}{\varepsilon^2}Y ,$$

because $125\varepsilon\lt125\lt7\cdot8\cdot\ln10\le7k^3Y$. Next, $\ln75007\lt11.226$ and $5\ln k+2\ln\frac1\varepsilon\le5\ln\frac k\varepsilon=5Y-5\ln5\lt5Y-8.047$. So $\Lambda\le3.179+5Y+\ln Y\le6.75Y$. The last step holds at $Y=\ln10$, where $3.179+\ln Y\lt4.014$ and $1.75Y\gt4.029$, and so for all larger $Y$. Therefore

$$n_0\le1.01\cdot10^{12}\cdot6.75^3\cdot5^4\cdot75007^7\cdot\frac{k^{38}}{\varepsilon^{18}}Y^{10}\lt2.6\cdot10^{51}\frac{k^{38}}{\varepsilon^{18}}\left(\ln\frac{5k}\varepsilon\right)^{10} .$$

With 8.3 this proves (a).

Let $u=\frac k\varepsilon\gt2$. As $\ln5\lt2.33\ln2$, we have $\ln(5u)\le3.33\ln u$. The largest value of $(\ln u)^{10}u^{-2}$ is $(5/e)^{10}\lt444$, at $u=e^5$. Moreover $k^{38}\varepsilon^{-18}\le u^{38}$. So

$$2.6\cdot10^{51}\frac{k^{38}}{\varepsilon^{18}}\left(\ln\frac{5k}\varepsilon\right)^{10}\le2.6\cdot10^{51}\cdot3.33^{10}\cdot444u^{40}\lt2\cdot10^{59}u^{40} .\qquad(9)$$

So (a) holds for all $n$ in the first display of Theorem 1.

**8.5. Decks with few cards.**

**Lemma 6.** Let a deck with $k\ge2$ colours and weight $W\le2k$ be given, and let $0\lt\eta\le1$. Then there is a deck with $k$ colours, at most $m=\lceil24k^3\eta^{-2}\ln(6k^2)\rceil$ cards and weight at least $W-\eta$.

*Proof.* Let two labels of the same colour have loads with sum at most 1. Replace them by one new label: every card that had one of them gets the new one, with the same value. Cards that met still meet, and the new load is the sum of the two loads. As long as there are two labels of one colour with loads at most $\frac12$, we do this. At the end, in every colour all labels but at most one have a load greater than $\frac12$. The sum of the loads in one colour is at most $W\le2k$. So there are at most $4k+1$ labels in each colour, and at most $4k^2+k\lt6k^2$ in all.

Draw $m$ cards independently, the card $x$ with probability $w_x/W$. For a label $l$ let $Y_l$ be the sum of the values at $l$ of the drawn cards that have the label $l$. It is a sum of $m$ independent numbers in $[0,1]$, and its mean is the load of $l$ times $\frac mW$, so at most $\frac mW$. Let $\lambda=\frac\eta{2k}$. Then

$$P\left(Y_l\gt(1+\lambda)\frac mW\right)\le e^{-\lambda^2m/(3W)}\le e^{-\eta^2m/(24k^3)}\le\frac1{6k^2} .$$

So for some draw $Y_l\le(1+\lambda)\frac mW$ for all labels $l$. Take the $m$ drawn cards (a card that was drawn several times is taken several times), each with the weight $\frac W{(1+\lambda)m}$. Any two of them meet, and every load is at most 1. The weight of this deck is $\frac W{1+\lambda}\ge W-\lambda W\ge W-\eta$. ∎

**8.6. The lower bound.** Let $n\ge800k^3\varepsilon^{-3}\ln(6k^2)$. Take a deck of weight $W\ge M(k)-\frac\varepsilon4$ and apply Lemma 6 with $\eta=\frac\varepsilon4$. We get a deck of weight at least $M(k)-\frac\varepsilon2$ with at most

$$384k^3\varepsilon^{-2}\ln(6k^2)+1\le400k^3\varepsilon^{-2}\ln(6k^2)\le\frac{\varepsilon n}2\qquad(10)$$

cards. By (Q3) there is a colouring of a complete graph on at least $(M(k)-\frac\varepsilon2)n-\frac{\varepsilon n}2=(M(k)-\varepsilon)n$ points with $k$ colours and without a one-coloured cycle of length $2n$ or more. So $R_k(C_{2n})\gt(M(k)-\varepsilon)n$. This proves (b).

The range in (b) contains the other two: $800k^3\varepsilon^{-3}\ln(6k^2)\le4800k^5\varepsilon^{-3}$, and this is smaller than the bound in (a) and smaller than $2\cdot10^{59}(k/\varepsilon)^{40}$. So Theorem 1 is proved. ∎

## 9. Proofs of the corollaries

**Corollary 1.** Let $\varepsilon=\frac\Delta n=145k^{19/9}n^{-1/18}(\ln n)^{5/9}$, so $0\lt\varepsilon\lt1$. As $n\ge3$ and $145k^{19/9}\ge5k$, we have $\frac{5k}\varepsilon\le n^{1/18}$, so $\ln\frac{5k}\varepsilon\le\frac1{18}\ln n$. On the other hand

$$n\varepsilon^{18}=145^{18}k^{38}(\ln n)^{10}\ge145^{18}\cdot18^{10}\cdot k^{38}\left(\ln\frac{5k}\varepsilon\right)^{10},$$

and $145^{18}\cdot18^{10}\gt2.6\cdot10^{51}$. So $n$ lies in the range of (a), and hence in that of (b), and Theorem 1 gives $|R_k(C_{2n})-M(k)n|\le\varepsilon n=\Delta$. For fixed $k$ we have $\Delta\lt n$ for all large $n$, and for the other $n$ one only has to choose $A_k$ large enough. ∎

**Corollary 2.** We use two theorems.

- Theorem 3 of [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md): $M(k)\le2k-2+\frac14+\frac{7.5}k$ for every $k\ge24$. The number $M(k)$ is defined there by sets of types with weights. A type is the list of labels and values of a card, and cards with the same list can be replaced by one card with the sum of their weights. So it is the same number.
- Theorem B of [proof-cycles-many-colours.md](proof-cycles-many-colours.md), proved there and on its [second part](proof-cycles-many-colours-2.md): for every rational number $d$ with $0\lt d\lt\frac14$ there is $k_0$ such that for every $k\ge k_0$ there is a deck with $k$ colours and weight $2k-2+d$.

Together they give $M(k)=2k-\frac74+o(1)$ for $k\to\infty$. Let $\delta\gt0$ and $0\lt\varepsilon\lt1$ be fixed. If $n\ge k^{38+\delta}$, then for all large $k$ the number $n$ lies in the ranges of (a) and (b), because $k^\delta$ grows faster than every power of $\ln k$. So $|R_k(C_{2n})-M(k)n|\le\varepsilon n$ for all large $k$ and all these $n$. As $\varepsilon$ is arbitrary, the first statement follows, and in it the exponent 39 may be replaced by $38+\delta$. For the lower half, (b) with $n\ge k^{3+\delta}$ is used in the same way. The last statement of the corollary is (a) together with the first of the two theorems. ∎

**Corollary 3.** The Theorem of [proof-cycles-many-colours-explicit.md](proof-cycles-many-colours-explicit.md) says: for every $k\ge421092986271999999868440949588$ there is a deck with $k$ colours and weight $2k-2+\frac1{2024}$. This number is less than $4.3\cdot10^{29}$. Let $\zeta=\frac1{2024}-\frac1{2025}=\frac1{2024\cdot2025}$, and apply Lemma 6 with $\eta=\frac\zeta2$; by Lemma 1 every deck has a weight of at most $2k$. This gives a deck of weight at least $2k-2+\frac1{2025}+\frac\zeta2$ with at most $96k^3\zeta^{-2}\ln(6k^2)+1$ cards. By (Q3) it is enough that this number of cards is at most $\frac{\zeta n}2$. This holds if $n\ge200\zeta^{-3}k^3\ln(6k^2)$. For $k=4.3\cdot10^{29}$ we have $200\zeta^{-3}\ln(6k^2)\lt2\cdot10^{24}\lt k$, and $\frac{\ln(6k^2)}k$ decreases when $k$ grows. So $n\ge k^4$ is enough for all $k\ge4.3\cdot10^{29}$. ∎

**Corollary 4.** Let $n=\lceil\frac r2\rceil$. The path $P_r$ is contained in $C_{2n}$, so by Theorem 1

$$R_k(P_r)\le R_k(C_{2n})\le(M(k)+\varepsilon)\frac{r+1}2\le\frac12M(k)r+\varepsilon r ,$$

because $\frac12(M(k)+\varepsilon)\le k+\frac12\le\frac12\varepsilon r$. For the lower bound take the deck of 8.6. It has a weight of at least $M(k)-\frac\varepsilon2$ and, by (10), at most $\frac12\varepsilon n\le\frac14\varepsilon(r+1)$ cards. The second part of (Q3) gives a colouring without a one-coloured $P_r$ on at least

$$\frac12\left(M(k)-\frac\varepsilon2\right)(r-1)-\frac14\varepsilon(r+1)=\frac12M(k)r-\frac12M(k)-\frac12\varepsilon r\ge\frac12M(k)r-\varepsilon r$$

points, because $\frac12M(k)\le k\le\frac12\varepsilon r$. ∎

## 10. What the program checks

The proofs of Theorem 1 and of Corollaries 1, 2 and 4 do not depend on any program. Corollary 3 quotes a theorem whose proof uses a program, and so do some of the values of $M(k)$ in the table of Section 1. The program [code/cycles_polynomial_length.py](code/cycles_polynomial_length.py) needs only the standard library of Python, uses fixed seeds and takes less than a minute. Run `python3 code/cycles_polynomial_length.py`. It prints one line for each test and ends with `ALL TESTS PASSED`, or with `FAILED` and exit status 1. For each item it also tries false versions, and the item fails if a false version is not caught.

1. All numerical conditions of Sections 4 to 8 for 792 triples of $k$ (up to $10^{600}$), $\varepsilon$ (from nearly 1 down to $10^{-400}$) and $n$ (from $n_0$ up to $10^{400}n_0$), with interval arithmetic of 50 digits, and the single numbers in the text. A finite list of cases is not a proof for all $k$ and $\varepsilon$; that is done by hand above. False versions are, for example, $\rho^6$ for $\rho^7$ in $n_0$, a three times larger cap $c$, and the length $n=k^{37}\varepsilon^{-18}$ without a constant and a logarithm.
2. Lemma 1: the deck for $2\le k\le12$, and the identity with $D$ on random decks. (Q3): colourings made from five small decks, with a search for the longest one-coloured cycle.
3. Lemma 2: the union bound in exact integers in two cases, the statement that the least sum is reached at one of the $\binom{m+D}D$ solutions of (2), and the duality argument on damaged decks.
4. Section 5: the identity behind (3) for the double cover, and the growth (4) and the number of steps of each scale, for small graphs with the best possible $\rho$, found by going through all sets $Z$.
5. Lemma 3: joins through a reservoir as in (i), and long paths that are closed to cycles of a prescribed length as in (ii). The graphs have 120 to 240 points.
6. Lemma 4: all layerings of small graphs, the exact means, the corrected flow, and the number and the edges of the disjoint paths.
7. Lemma 5, first case: exact solutions of the linear programs, the number of deleted edges and the cover. Also an example for the remark after the lemma.
8. Section 8.3: covers, groups, labels and values for random colourings with up to 20 points.
9. Lemma 6: the exact probabilities for the deck of Lemma 1 in four cases.

The sizes in items 2 to 9 are far below the lengths in Theorem 1. These tests can find mistakes in the steps, but they do not test the theorem as a whole. The bounds for $M(k)$ that are quoted from other pages are not checked here. Each of those pages has its own program.

This text has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
