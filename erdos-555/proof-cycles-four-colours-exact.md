# Long even cycles in four colours: the exact value for large n

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

Graphs are finite and simple. $C_{2n}$ is the cycle with $2n$ edges. $R_4(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph $K_N$ with four colours contains a $C_{2n}$ with all edges of one colour.

**Theorem 1.** There is a number $n_0$ such that for all $n\ge n_0$

- $R_4(C_{2n})=6n-1$ if $n\equiv 1$ modulo 3,
- $R_4(C_{2n})=6n-2$ if $n\equiv 2$ modulo 3,
- $R_4(C_{2n})=6n-3$ if $n\equiv 0$ modulo 3.

The number $n_0$ is not explicit, because the proof uses the regularity lemma. Nothing is claimed for small $n$. (Added later: the page [proof-cycles-four-colours-explicit.md](proof-cycles-four-colours-explicit.md) proves the same formula for all $n\ge10^{248}$.)

The proof has one new computer part, a finite search tree with certificates in integers. The quoted bound (1) has a computer check of its own. It gives Theorem 2 below. Everything else is by hand, or is quoted and named.

**Cards and decks.** A *card* $x$ gives every colour $c\in\lbrace 1,2,3,4\rbrace$ a *label* and a *value* $x_c\in\lbrace 0,\frac12,1\rbrace$. Labels of different colours have nothing to do with each other. We call the value 1 a *hub*, the value 1/2 a *half* and the value 0 a *zero* of the card. Two cards $x,y$ *meet* in the colour $c$ if they have the same label in $c$ and $x_c+y_c\ge 1$. A finite set $P$ of cards is *legal* if any two different cards of $P$ meet in some colour, and every card of $P$ has a value $\ge\frac12$. Let $w$ give every card of $P$ a weight $w_x\gt 0$. The *load* of a label $K$ of colour $c$ is the sum of $w_x x_c$ over the cards $x$ with this label. If $P$ is legal and all loads are at most 1, we call $(P,w)$ a *deck*. Its weight is $\sum_x w_x$. (Cards are called types on the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md), called [F] here.) By Theorem 3 of [F]

(1) every deck for four colours has weight at most 6.

*The plane.* The nine cards are the points of the affine plane of order 3. The four colours are the four directions, that is, the four classes of parallel lines. The label of a point in a colour is its line of this direction. All values are 1/2 and all weights are 2/3.

*Paired stars.* The six cards are $A_i^e$ with $i\in\lbrace 1,2,3\rbrace$ and $e\in\lbrace 0,1\rbrace$, and all weights are 1. The colour $i\le 3$ has two labels $K(i,0)$ and $K(i,1)$. The card $A_i^e$ is a hub at $K(i,e)$. Colour 4 has three labels $P_1,P_2,P_3$, and $A_i^0$, $A_i^1$ have the label $P_i$, with the values 1/2 and 1/2, or 1 and 0, or 0 and 1. For each two numbers $i\ne j$ with $i,j\le 3$ one sign $s_{ij}\in\lbrace 0,1\rbrace$ is chosen, with $s_{ij}+s_{ji}=1$. For $j\neq i$ the card $A_j^g$ has in colour $i$ the value 0 and the label $K(i,e)$ with $g\equiv e+s_{ij}$ modulo 2.

So in the paired stars $K(i,e)$ has the hub $A_i^e$ and two zeros, one from each other pair. The cards $A_i^e$ and $A_j^g$ with $i\ne j$ meet in colour $i$ if $g\equiv e+s_{ij}$, and in colour $j$ if $e\equiv g+s_{ji}$. As $s_{ij}+s_{ji}=1$, exactly one of the two holds. In both kinds of decks two different cards meet in exactly one colour. We write $c(x,y)$ for it. All loads are equal to 1.

**Theorem 2.** Every deck for four colours of weight 6 is the plane or one of the paired stars, up to the names of the colours and labels.

Up to the names there are six kinds of paired stars: 1, 1, 2, 2 kinds with 0, 1, 2, 3 pairs of the form 1 and 0. The proof of Theorem 2 is on the second page, [The list of the optimal decks](proof-cycles-four-colours-exact-2.md).

**Theorem 3 (stability).** For every $\delta\in(0,1]$ there are $\varepsilon\gt 0$ and $n_1$ with the following property. Let $n\ge n_1$ and $(6-\varepsilon)n\le N\le 6n$, and let the edges of $K_N$ be coloured with four colours without a $C_{2n}$ of one colour. Then there is a deck $(S,w)$ of the list in Theorem 2, and there are disjoint sets $V_x$ of points, $x\in S$, such that

- at most $\delta n$ points lie in no set $V_x$, and $w_x n-\delta n\le|V_x|\le w_x n+\delta n$ for all $x\in S$,
- all but at most $\delta n^2$ of the pairs of points from two different sets $V_x,V_y$ have the colour $c(x,y)$.

By Theorem 1 no such colouring with $N\gt 6n$ exists for large $n$. Near each of the two structures we find the largest number of points exactly. (The bounds of Theorem 4 are reached by the colourings of Section 2, and for the plane and $n\equiv 0$ by this one: take nine sets as in Section 2 with $(2n-3)/3$ points, add one point to one of them, and add $`v_1,\dots,v_4`$. Every block then has at most $2n-1$ points, and there are $6n-4$ points.)

**Theorem 4.** There are $\delta_0\gt 0$ and $n_2$ such that for $n\ge n_2$ a colouring as in Theorem 3, with $N\ge 6n-4$ and with the conclusion of Theorem 3 for $\delta=\delta_0$, has

- at most $6n-4$ points if $S$ is one of the paired stars,
- at most $6n-2$, $6n-3$, $6n-4$ points for $n\equiv 1,2,0$ modulo 3, if $S$ is the plane.

So for large $n$ not divisible by 3, every colouring with $R_4(C_{2n})-1$ points is close to the plane.

**What was known, and what is not ours.**

- *The lower bounds of Theorem 1 are not new.* They are public in the following places (a bound $b$ means $R_4(C_{2n})\ge b$). The bound $6n-4$ for all $n$ is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22, 2006. The bound $6n-3$ for all $n$, and $6n-1$ if 3 divides $n-1$, are in the repository [Ivaj1/erdos-555-even-cycles](https://github.com/Ivaj1/erdos-555-even-cycles) (22 December 2026, Theorems A and B, for general numbers of colours). Both are also in [jartox11/erdos-mining](https://github.com/jartox11/erdos-mining), folder problems/555 (22 December 2026), and in [rolottr/erdos-555-denniston-even-cycles](https://github.com/rolottr/erdos-555-denniston-even-cycles) (25 December 2026, Theorem 1, with weights on an affine plane). The bound $6n-2$ if 3 divides $2n-1$ is the classical blow-up of the affine plane of order 3; it is usually credited to J. Bierbrauer and A. Gyárfás (we have not read their paper), and jartox11 names it as known. We repeat short proofs in Section 2, because the page should be complete.
- *The leading term is not new here.* C. Qiao, Z. Lu and Q. Ying, [The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles), 6 December 2026, state $R_4(C_{2n})=(6+o(1))n$. This was before our page [F].
- *Five colours.* The same authors, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), 22 December 2026, state the exact value for five colours and large $n$: $8n-4$ for even $n$ and $8n-2$ for odd $n$. They also use a list of the optimal models (paired stars and the affine plane of order 4) and stability. The plan of our proof is the same for four colours. In the parts that we have read, four colours are not among the cases with an exact value. We have not checked their proofs.
- *Three colours.* $R_3(C_{2n})=4n$ for large $n$ (F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles, J. Combin. Theory Ser. B 99, 2009).
- *What is new here, as far as we found,* is the matching upper bound for four colours, that is, Theorem 1 with equality, together with Theorems 2, 3 and 4. Our search was limited: some repositories, preprint lists and a survey, last on 2 January 2027. We did not reach all older papers. So we cannot exclude that the result is known.

**Which proof of (1) is used.** We use (1), that is, Theorem 3 of [F], as it stands there. Its proof is partly by computer. The theorem of Qiao, Lu and Ying would do as well: (1) follows from $R_4(C_{2n})\le(6+o(1))n$ by the following remark. So Theorem 1 needs only one of the two proofs to be right.

**Remark (from decks to colourings).** Let $(P,w)$ be a deck with $s$ colours. Replace every card $x$ by a set of $\lfloor w_x(n-1)\rfloor$ points. Give the edges between two sets a colour in which the two cards meet, and the edges inside the set of $x$ a colour $c$ with $x_c\ge\frac12$. Then there is no $C_{2n}$ of one colour. Indeed, a connected component of a colour $c$ belongs to one label. Give every point the value $x_c$ of its card. The values at the two ends of an edge of the component have a sum $\ge 1$, and the sum of all values is at most $n-1$. In a $C_{2n}$ the sum over its $2n$ edges would be at least $2n$ and would count every value twice, so the values would have a sum of at least $n$. So $R_s(C_{2n})\gt\sum_x\lfloor w_x(n-1)\rfloor$, and a deck of weight $T$ gives $R_s(C_{2n})\ge(T-o(1))n$. In the same way the bounds 3 and 4 for the weights of decks with two and three colours, which are used on the second page, follow from the known theorems $R_2(C_{2n})=3n-1$ (Faudree and Schelp, Rosta) and $R_3(C_{2n})=(4+o(1))n$ (Figaj and Łuczak).

**Plan.** The proof has three pages, and the sections are numbered through the first and the third one. Section 2 gives the lower bounds. Section 3 shows that a deck of almost weight 6 is almost a deck of the list. Section 4 passes from a colouring to one structure on almost all points (Theorem 3). The third page, [The points near the two structures](proof-cycles-four-colours-exact-3.md), has the Sections 5, 6 and 7: preparations, the count near the plane, and the count near the paired stars (Theorem 4). It is by hand. Section 8, on this page, puts everything together. The second page proves Theorem 2; Lemmas 2 to 8 are there.

## 2. The lower bounds

These colourings are known, see above. Let $n\ge 2$. A cycle lies in one block (a maximal 2-connected part, or an edge) of the graph of its colour.

**n = 1 modulo 3: 6n-2 points.** Replace every point of the affine plane of order 3 by a set of $(2n-2)/3$ points. An edge between two sets gets the direction of the line through the two points as colour, and an edge inside a set gets any colour. Then every component of every colour lies in the $2n-2$ points of one line. Add four points $v_1,\dots,v_4$. All edges from $v_c$ to the sets get colour $c$, and $v_cv_d$ gets the colour $c$ or $d$. In colour $c$ every block has at most $2n-1$ points: it consists of points of one line and possibly $v_c$, or it is an edge $v_cv_d$. So there is no $C_{2n}$ of one colour. The number of points is $9\cdot(2n-2)/3+4=6n-2$.

**n = 2 modulo 3: 6n-3 points.** Take the same colouring with sets of $(2n-1)/3$ points and without additional points. Every component has at most $2n-1$ points.

**n = 0 modulo 3 (and every n): 6n-4 points.** Take disjoint sets $A_i^e$ of $n-1$ points, $i\in\lbrace 1,2,3\rbrace$, $e\in\lbrace 0,1\rbrace$. Edges inside $A_i^0\cup A_i^1$ get colour 4. For $i\lt j$ the edges between $A_i^e$ and $A_j^e$ get colour $i$, and those between $A_i^e$ and $A_j^{1-e}$ get colour $j$. Add two points $v,w$. The edges from $v$ to the pairs 1, 2, 3 get the colours 4, 2, 3. The edges from $w$ to the pairs 1, 2, 3 get the colours 1, 4, 4. The edge $vw$ gets colour 1.

Let $i\le 3$. Without $v,w$ every edge of colour $i$ has exactly one end in $A_i^0\cup A_i^1$, and every set $A_j^g$ with $j\ne i$ is joined in colour $i$ to exactly one of $A_i^0,A_i^1$. So there are two parts, and the edges of each part all meet $A_i^0$ or all meet $A_i^1$. For $i=2,3$ the point $v$ is joined to both parts and is a cut vertex; for $i=1$ the same holds for $w$, and $v$ hangs at $w$ by one edge. So in every block with more than one edge all edges meet a set of $n-1$ points, and a cycle in it has at most $2n-2$ points. In colour 4 the blocks are the pair 1 with $v$, and the pairs 2 and 3, each with $w$. They have $2n-1$ points. So there is no $C_{2n}$ of one colour, and the number of points is $6(n-1)+2=6n-4$.

Hence $R_4(C_{2n})\ge 6n-1,\ 6n-2,\ 6n-3$ for $n\equiv 1,2,0$ modulo 3.

## 3. Decks of almost weight 6

**Lemma 1 (prices).** Let $(S,w^S)$ be the plane or one of the paired stars. There are numbers $y_K\ge 0$ for the labels $K$ of $S$ with sum 6 and the following property. Let the *cost* of a card $z$ be the sum of $y_K z_c$ over the colours $c$ in which $z$ has a label $K$ of $S$. Every card $z$ that meets all cards of $S$ other than $z$ has cost at least 1, with equality only for the cards of $S$.

*Proof for the plane.* Let $y_K=\frac12$ for all 12 lines $K$. Let $z$ meet all nine cards. (A card of $S$ has a value 1/2 and meets itself.) The card $z$ meets a card $p$ in a colour $c$ only if $z_c\ge\frac12$ and the label of $z$ in $c$ is the line of $p$. So the lines that are labels of $z$ with a positive value cover the plane. There is at most one of each direction. Three lines of different directions cover at most 7 points. So there are four, and the cost is at least $4\cdot\frac12\cdot\frac12=1$. If the cost is 1, all values are 1/2. Four lines $L_1,\dots,L_4$ of different directions that cover nine points have a common point: any two of them share a point, so if $m_p$ of them go through $p$, then $\sum(m_p-1)=12-9=3$ and $\sum\binom{m_p}{2}=6$, and for numbers $m_p\ge 1$ this is possible only if one $m_p$ is 4. (With $\sum(m_p-1)=3$ the other cases $m=3,2$ and $m=2,2,2$ give 4 and 3.) So $z$ is the card of this point.

*Proof for the paired stars.* If the values at $P_i$ are 1/2 and 1/2, let $y=1$ at $P_i$ and $y=\frac12$ at $K(i,0)$ and $K(i,1)$. If $A_i^e$ has the value 1 at $P_i$ and $A_i^{1-e}$ the value 0, let $y=\frac12$ at $P_i$ and at $K(i,e)$, and $y=1$ at $K(i,1-e)$. So every pair contributes 2, and the sum is 6. Every card of $S$ has cost 1.

Let $z$ meet all cards of $S$ other than $z$, and let $z$ be no card of $S$. Call a hub of $z$ *useful* if its colour is 1, 2 or 3 and its label belongs to $S$. In a colour $j\le 3$ without a useful hub $z$ meets at most one card, and this is a hub $A_j^g$ of the pair $j$. In colour 4 it meets only cards of one pair.

*(a)* $z$ has no useful hub. Then in each of the three pairs at most one card is met in the colours 1, 2, 3. So in each of the three pairs a card has to be met in colour 4. This is impossible.

*(b)* $z$ has exactly one useful hub, at $K(i,e)$. It does not meet $A_i^{1-e}$ in colour $i$, where the labels are different, and not in the two other colours $j\le 3$, where it meets at most a card of the pair $j$. So it meets $A_i^{1-e}$ in colour 4, and its label there is $P_i$. If the values at $P_i$ are 1/2 and 1/2, then $z_4\ge\frac12$, and the cost is at least $\frac12+\frac12$. If $A_i^{1-e}$ has the value 0 at $P_i$, then $z_4=1$, and the cost is at least $\frac12+\frac12$. If $A_i^{1-e}$ has the value 1 at $P_i$, then the cost at $K(i,e)$ is 1. So the cost is always at least 1. Suppose that it is 1. Then $z$ has the value of $A_i^e$ in colour 4, and for $j\ne i$, $j\le 3$, it has in colour $j$ the value 0 or a label outside $S$. In the pair $j$ one of the two cards belongs to $K(i,e)$. The other one, $A_j^g$, has to be met in colour $j$, because in the third colour $z$ meets only a card of the third pair. So $z$ has in colour $j$ the label $K(j,g)$. This is also the label of $A_i^e$, since $A_i^e$ does not meet $A_j^g$ in colour $i$ and so meets it in colour $j$. So $z=A_i^e$, a contradiction.

*(c)* $z$ has at least two useful hubs. Each costs at least $\frac12$. So the cost is at least 1, and it is more than 1 if there are three. Suppose that the cost is 1. Then there are two hubs, at $K(i,e)$ and $K(j,g)$, both of price $\frac12$, and everything else costs nothing. As $K(i,e)$ has the price $\frac12$, the card $A_i^e$ has the value 1/2 or 1 at $P_i$, and the same for $A_j^g$ at $P_j$. So $A_i^{1-e}$ has the value 1/2 or 0 at $P_i$. In colour 4 the card $z$ has the value 0 or a label outside $S$. So it does not meet $A_i^{1-e}$ in colour 4, and not in colour $i$ or in the third colour either. So it meets this card in colour $j$, that is, $A_i^{1-e}$ belongs to $K(j,g)$. In the same way $A_j^{1-g}$ belongs to $K(i,e)$. That is, $1-e\equiv g+s_{ji}$ and $1-g\equiv e+s_{ij}$. The sum gives $s_{ij}+s_{ji}\equiv 0$ modulo 2, a contradiction. ∎

**Consequences.** Let $P$ be a legal set that contains $S$, and let $w\ge 0$ be weights on $P$ with all loads at most 1. Every card of $P$ meets all other cards of $P$. So

(2) $\sum_{x\in P}w_x\le\sum_{x\in P}w_x\cdot\mathrm{cost}(x)\le\sum_K y_K\cdot(\text{load of }K)\le 6.$

If $\sum w_x=6$, then all cards with positive weight are cards of $S$, and all labels of $S$ have load 1, because all prices are positive. This determines $w$ on $S$. For the paired stars the load of $K(i,e)$ is the weight of $A_i^e$, so it is 1. For the plane every line has weight 2, the four lines through a point $p$ together have weight 8, and this is $6+3w_p$, so $w_p=\frac23$. So

(3) $w^S$ is the only system of weights on $P$ with loads at most 1 and sum 6.

**Lemma 9.** There are $\varepsilon_0\gt 0$ and $C\ge 1$ such that the following holds. Let $P$ be a legal set for four colours and $w\ge 0$ weights on $P$ with all loads at most 1 and $\sum w_x\ge 6-\varepsilon$, where $0\le\varepsilon\le\varepsilon_0$. Then $P$ contains a deck $(S,w^S)$ of the list of Theorem 2, and $\sum_{x\in P}|w_x-w^S_x|\le C\varepsilon$, where $w^S_x=0$ for $x\notin S$.

*Proof.* The weights on $P$ with loads at most 1 form a polytope; it is bounded, because every card has a value $\ge\frac12$. At a vertex $v$ of it the number of cards with positive weight is at most the number of labels with load 1, since these equations determine the positive weights. In one colour the loads have a sum of at most $\sum v_x\le 6$, by (1). So there are at most 6 labels with load 1 in each colour, and at most 24 cards with positive weight. Up to names there are only finitely many legal sets with at most 24 cards, and so only finitely many vertices occur, for all sets $P$ together. So there is $\varepsilon_1\gt 0$, independent of $P$, such that every vertex has weight 6 or at most $6-\varepsilon_1$. Let $\varepsilon_0=\varepsilon_1/2$.

Write $w=\sum_a\lambda_a v^a$ as a convex combination of vertices. The vertices of weight below 6 have together a coefficient $\lambda$ with $6-\varepsilon\le 6-\varepsilon_1\lambda$, so $\lambda\le\varepsilon/\varepsilon_1\le\frac12$. So some vertex has weight 6. By Theorem 2 its cards with positive weight form a deck $S$ of the list. By (3) it is the only vertex of weight 6. So $w-w^S$ is the sum of $\lambda_a(v^a-w^S)$ over the other vertices, and $\sum_x|w_x-w^S_x|\le 12\lambda\le 12\varepsilon/\varepsilon_1$. Put $C=\max(1,12/\varepsilon_1)$. ∎

So one legal set never contains two different decks of weight 6. This is what makes the structure in the next section unique.

## 4. From a colouring to one structure: proof of Theorem 3

The method is that of T. Łuczak: regularity lemma and connected matchings. The steps are those of the proof of Lemma 1 on the page [proof-cycles-several-even.md](proof-cycles-several-even.md). That lemma gives only a bound for the number of points. So we cannot quote it, and we write the proof out with the changes that we need.

**What is quoted.** [E] is the page [proof-cycles-one-even.md](proof-cycles-one-even.md) and [L] the page [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md).

- *Parts* ([E], Section 2, Lemma 1 and Lemma 4(a)). Let $0\lt\rho\le 1/250$. There are an even number $p$, which depends only on $\rho$, and a function $g$, which depends only on $\rho$, does not decrease and grows like a logarithm, such that the following holds. From every graph $G$ on $N$ points one can delete at most $2.5\rho N^2$ edges and split the set of points into parts, so that no remaining edge joins two parts and the remaining graph $H$ on each part is of one of two kinds (called $\rho$-mixing, and bipartite and $\rho$-bimixing). If $G$ has no $C_{2n}$, $2n\ge p+2$ and $n\ge g(N)$, then in every part there is a set $R$ of at most $g(N)$ points such that $H-R$ has no path with $2n$ edges, and $R=\emptyset$ is possible if the part has at most $2n$ points.
- *The regularity lemma* for four graphs on one set of points ([L], Section 3.1, quoted there from the literature). For disjoint sets $A,A'$ the density of a graph is the number of its edges between them, divided by $|A||A'|$. The pair is $\zeta$-regular if the density changes by at most $\zeta$ for all subsets with at least $\zeta|A|$ and $\zeta|A'|$ points. For all $\zeta\gt 0$ and $k_0$ there are $K_0$ and $N_0$: the set of $N\ge N_0$ points can be divided into at most $\zeta N$ exceptional points and $\ell$ clusters of the same size, $k_0\le\ell\le K_0$, such that all but at most $\zeta\ell^2$ of the pairs of clusters are $\zeta$-regular in all four graphs.
- *Fractional covers* ([L], Section 3.1, (Q2)). For a finite graph let $\nu^\ast$ be the largest sum of a fractional matching (numbers $\ge 0$ on the edges with sum at most 1 at each point). There is a cover with the same sum $\nu^\ast$, that is, a function with values in $\lbrace 0,\frac12,1\rbrace$ on the points whose values at the two ends of each edge have a sum $\ge 1$. Also some fractional matching with the sum $\nu^\ast$ has all values in $\lbrace 0,\frac12,1\rbrace$.
- *From matchings to paths* ([L], Section 3.1, (Q1)). Let $0\lt\Delta\le 1$, $0\lt\zeta\le\Delta/2$ and $\chi=2\zeta/(\Delta-\zeta)\le 1/20$. Let $A_1,\dots,A_\ell$ be disjoint sets of $q$ points in a graph, and let $\Gamma$ be a graph with the points $A_1,\dots,A_\ell$ such that every edge of $\Gamma$ is a $\zeta$-regular pair of density at least $\Delta$. Let $K$ be a component of $\Gamma$, $q\ge 2/\zeta$ and $q\ge(\ell^2+10)/\chi$. Then the graph has a path with at least $2q\nu^\ast(K)-10\chi\ell q$ edges.

**The constants.** Let $\delta\in(0,1]$ be given, and let $\varepsilon_0$ and $C$ be as in Lemma 9. Choose one after the other

- $\varepsilon\in(0,1]$ with $\varepsilon\le\delta/(200C)$ and $20\varepsilon\le\varepsilon_0$; $\lambda=\varepsilon/36$; an integer $m\ge 40/\lambda^2$;
- $\Delta\le\min(\delta/200,\frac18)$, and $\zeta\gt 0$ with $\zeta\le\varepsilon\Delta/120$ and $\zeta\le 1/(20m^2)$;
- $\rho=\zeta/250$. This fixes $p$ and $g$;
- $K_0$ and $N_0$ from the regularity lemma for $\zeta$ and $k_0=m$;
- $n_1$ so large that for $n\ge n_1$ we have $2n\ge p+2$, $g(6n)\le n$, $12g(6n)\le\varepsilon n/4$, $4n\ge N_0$, and every integer $q\ge 4n/K_0$ satisfies $q\ge 2/\zeta$ and $q\ge(K_0^2+10)/\chi$ with $\chi=2\zeta/(\Delta-\zeta)$.

Note that $\chi\le 4\zeta/\Delta\le\varepsilon/30\le 1/20$.

Let $n\ge n_1$ and $(6-\varepsilon)n\le N\le 6n$, and let a colouring of $K_N$ without a $C_{2n}$ of one colour be given.

**Step 1: kept edges.** Split the graph of each colour into parts as quoted. The edges that are not deleted are called *kept*. At most $10\rho N^2$ edges are deleted. In each colour at most $N/(2n)\le 3$ parts have more than $2n$ points. So there is a set $\Omega$ of at most $12g(6n)\le\varepsilon n/4$ points such that outside $\Omega$ no colour has a path with $2n$ kept edges.

**Step 2: clusters.** Apply the regularity lemma to the four graphs of the kept edges of one colour outside $\Omega$. We get $\ell$ clusters of size $q$ with $m\le\ell\le K_0$. Here

(4) $(6-2\varepsilon)n\le(1-\zeta)(N-|\Omega|)\le\ell q\le N\le 6n.$

A pair of clusters is *good* if it is $\zeta$-regular in all four graphs and at least half of its pairs of points are kept edges. A pair that is not good for the second reason contains at least $q^2/2$ deleted edges. So there are at most $20\rho N^2/q^2\le 60\rho\ell^2\le\zeta\ell^2$ such pairs, as $\ell q\ge 4n\ge\frac23N$. So at most $2\zeta\ell^2$ pairs are not good.

For each colour $c$ let $\Gamma_c$ be the graph on the clusters whose edges are all good pairs in which colour $c$ has density at least $\Delta$. A pair can belong to several of the graphs $\Gamma_c$. Every good pair belongs to at least one of them, because one colour has density at least $\frac18$. Let $K$ be a component of some $\Gamma_c$. The quoted path has fewer than $2n$ edges, so $2q\nu^\ast(K)\lt 2n+10\chi\ell q\le 2n+60\chi n$, and

(5) $\nu^\ast(K)\le c_0:=(1+\varepsilon)n/q,$ because $30\chi\le\varepsilon$.

**Step 3: every cluster gets a card.** For every colour $c$ and every component $K$ of $\Gamma_c$ choose a cover $\varphi_K$ with values in $\lbrace 0,\frac12,1\rbrace$ and sum $\nu^\ast(K)$. The card of a cluster $A$ has in colour $c$ as label the component $K$ of $\Gamma_c$ that contains $A$, and the value $\varphi_K(A)$. (If $A$ is alone in its component, the value is 0.) These labels are fixed once and for all, before any sample is taken. By the definition of a cover:

(6) If a good pair of clusters belongs to $\Gamma_c$, then their cards meet in the colour $c$. In particular the cards of a good pair meet in some colour. If both clusters have the same card, this card has a value $\ge\frac12$.

For a card $x$ let $\alpha_x$ be the number of clusters with the card $x$, divided by $\ell$. So $\sum\alpha_x=1$.

**Step 4: one good sample.** Take a random set of $m$ clusters, all sets of $m$ clusters with the same probability. Let $\beta_x$ be the number of chosen clusters with the card $x$, divided by $m$. Let $c_1=mc_0/\ell+\lambda m$.

- The probability that two given clusters are chosen is at most $m^2/\ell^2$. So the expected number of chosen pairs that are not good is at most $2\zeta m^2\le\frac1{10}$.
- Let $K$ be a component of $\Gamma_c$, $|K|$ the number of its clusters, and $T_K$ the sum of $\varphi_K$ over the chosen clusters in $K$. The expected value of $T_K$ is $m\nu^\ast(K)/\ell\le mc_0/\ell$. The variance is not larger than for choices with replacement, so it is at most $m|K|/\ell$. By Chebyshev's inequality $T_K\gt c_1$ has probability at most $|K|/(\ell\lambda^2m)$. The sum over all components of all four graphs is at most $4/(\lambda^2m)\le\frac1{10}$.
- In the same way $\beta_x$ has the expected value $\alpha_x$ and a variance of at most $\alpha_x/m$. So $|\beta_x-\alpha_x|\gt\varepsilon$ has probability at most $\alpha_x/(m\varepsilon^2)$. The sum over all cards $x$ is at most $1/(m\varepsilon^2)\le\frac1{10}$. It does not matter how many different cards there are.

So there is a sample in which all pairs are good, $T_K\le c_1$ for all components, and $|\beta_x-\alpha_x|\le\varepsilon$ for all cards $x$. We fix it. One such sample is enough.

At most one chosen cluster has a card with only zeros, since two such clusters would not form a good pair by (6). Let $P$ be the set of the cards of the other chosen clusters. By (6) it is legal. Give $x\in P$ the weight $w_x=m\beta_x/c_1$. The load of a label $K$ is at most $T_K/c_1\le 1$. By (4) and (5)

$$\frac16\ \le\ \frac n{\ell q}\ \le\ \frac{c_1}m=\frac{(1+\varepsilon)n}{\ell q}+\lambda\ \le\ \frac{1+\varepsilon}{6-2\varepsilon}+\frac\varepsilon{36}\ \le\ \frac{1+3\varepsilon}6 .$$

(For the last step: $\frac1{1-\varepsilon/3}\le 1+\frac\varepsilon2$ and $(1+\varepsilon)(1+\frac\varepsilon2)\le 1+2\varepsilon$.) The total weight is at least $(m-1)/c_1\ge 6/(1+3\varepsilon)-6/m\ge 6-18\varepsilon-\varepsilon\ge 6-20\varepsilon$. By Lemma 9 the set $P$ contains a deck $(S,w^S)$ of the list with $\sum_{x\in P}|w_x-w^S_x|\le 20C\varepsilon$.

**Step 5: back to all clusters.** As $\beta_x=w_xc_1/m$, we have $|\beta_x-\frac16w^S_x|\le|w_x-w^S_x|\cdot\frac{1+3\varepsilon}6+\frac12\varepsilon w^S_x$. The sum over $x\in S$ is at most $20C\varepsilon\cdot\frac46+3\varepsilon\le 17C\varepsilon$. As $S$ has at most nine cards, $\sum_{x\in S}|\alpha_x-\frac16w^S_x|\le 17C\varepsilon+9\varepsilon\le 26C\varepsilon$. So the cards of $S$ belong to all but at most $26C\varepsilon\ell$ of *all* clusters.

For $x\in S$ let $V_x$ be the union of the clusters with the card $x$. So $|V_x|=\alpha_x\ell q$, and by (4) this differs from $w^S_xn$ by at most $6n|\alpha_x-\frac16w^S_x|+2\varepsilon n\le 158C\varepsilon n\le\delta n$. The number of points in no $V_x$ is at most $6n-(1-26C\varepsilon)(6-2\varepsilon)n\le 158C\varepsilon n\le\delta n$.

Let $x\ne y$ be cards of $S$. They meet only in the colour $c(x,y)$. Let $A$ have the card $x$ and $A'$ the card $y$, and let the pair be good. By (6) it belongs to no $\Gamma_c$ with $c\neq c(x,y)$. So each of the three other colours has density less than $\Delta$ among the kept edges between $A$ and $A'$. So the number of pairs of points between different sets $V_x,V_y$ that do not have the colour $c(x,y)$ is at most

$$2\zeta\ell^2q^2+10\rho N^2+3\Delta\cdot\tfrac12\ell^2q^2\ \le\ (72\zeta+360\rho+54\Delta)n^2\ \le\ \delta n^2 .$$

The three terms count the pairs of clusters that are not good, the deleted edges, and the edges of other colours in good pairs; for the last step use $\Delta\le\delta/200$, $\zeta\le\Delta/120$ and $\rho\lt\zeta$. This proves Theorem 3. ∎

## 8. Proof of Theorem 1

The lower bounds are in Section 2. For the upper bounds let $n$ be large, and let $N_n=6n-1,\ 6n-2,\ 6n-3$ for $n\equiv 1,2,0$ modulo 3. Suppose that $K_{N_n}$ has a colouring without a $C_{2n}$ of one colour. Apply Theorem 3 with $\delta=\delta_0=\eta^2/3$, where $\eta=\frac1{1000}$. This is possible, as $6n-3\le N_n\le 6n$ and $6n-3\ge(6-\varepsilon)n$ for large $n$. It gives the structure from which Sections 5 to 7 on the [third page](proof-cycles-four-colours-exact-3.md) start. If $S$ is one of the paired stars, then $N_n\le 6n-4$ by Section 7. If $S$ is the plane, then $N_n\le 6n-2,\ 6n-3,\ 6n-4$ for $n\equiv 1,2,0$ modulo 3 by Section 6. In all cases this is a contradiction. So $R_4(C_{2n})\le N_n$. ∎

**What the proof depends on.**

- (1), the bound 6 for decks: Theorem 3 of [F] with its computer check, or the theorem of Qiao, Lu and Ying.
- Theorem 2, proved on the [second page](proof-cycles-four-colours-exact-2.md) with a computer check of its own.
- The regularity lemma, and the statements quoted from [E] and [L] in Section 4. These are pages of ours that have not been peer reviewed.

This text has not been peer reviewed, and no human expert has read it. It is not formalised in Lean.
