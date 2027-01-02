# Long even cycles in four colours: the exact value for all n from 10^248 on

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

Graphs are finite and simple, and $\ln$ is the natural logarithm. $C_{2n}$ is the cycle with $2n$ edges. $R_4(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph $K_N$ with four colours contains a $C_{2n}$ with all edges of one colour.

**Theorem 1.** For all integers $n\ge10^{248}$

- $R_4(C_{2n})=6n-1$ if $n\equiv1$ modulo 3,
- $R_4(C_{2n})=6n-2$ if $n\equiv2$ modulo 3,
- $R_4(C_{2n})=6n-3$ if $n\equiv0$ modulo 3.

The page [Long even cycles in four colours: the exact value for large n](proof-cycles-four-colours-exact.md) proves the same formula for all $n\ge n_0$, where $n_0$ is not explicit. Here the two steps of that proof that give no number are replaced. These are a finiteness argument (Lemma 9 there: up to names there are only finitely many legal sets of bounded size) and the regularity lemma.

**What is not claimed.**

- We do not think that so large an $n$ is needed, but we cannot prove it. The number $10^{248}$ is only what this proof gives with simple estimates.
- For smaller $n$ nothing is claimed, except that the formula fails at $n=3$. There it gives 15, but the edges of $K_{17}$ can be coloured with four colours without a $C_6$ of one colour. That is the known bound $R_4(C_6)\ge18$; see [the page on hexagons](proof-hexagons-4-colours.md) for the sources.
- The result depends on the computer check behind the published list of the optimal decks (Theorem 2 of the [second page](proof-cycles-four-colours-exact-2.md) of the proof for large $n$), and on the bound 6 for decks, which has a computer check of its own. Section 8 lists everything that is used.

**Cards and decks.** We repeat the definitions of the exact page. A *card* $x$ gives every colour $c\in\lbrace1,2,3,4\rbrace$ a *label* and a *value* $x_c\in\lbrace0,\frac12,1\rbrace$. Labels of different colours have nothing to do with each other. The values 1, 1/2, 0 are called *hub*, *half*, *zero*. Two cards *meet* in the colour $c$ if they have the same label in $c$ and their values there have a sum of at least 1. A finite set $P$ of cards is *legal* if any two different cards of $P$ meet in some colour and every card of $P$ has a value $\ge\frac12$. Let every card $x$ of $P$ have a weight $w_x\ge0$. The *load* of a label is the sum of weight times value over the cards with this label. A *deck* is a legal set with positive weights such that all loads are at most 1. Its weight is $\sum_xw_x$.

The *listed decks* are the plane and the paired stars, with any names of the colours and labels.

- *The plane.* The nine cards are the points of the affine plane of order 3, the colours are the four directions, and the label of a point in a colour is its line of this direction. All values are 1/2 and all weights are 2/3.
- *Paired stars.* The six cards are $A_i^e$ with $i\in\lbrace1,2,3\rbrace$ and $e\in\lbrace0,1\rbrace$, and all weights are 1. The colour $i\le3$ has two labels $K(i,0)$ and $K(i,1)$, and $A_i^e$ is a hub at $K(i,e)$. Colour 4 has three labels $P_1,P_2,P_3$, and $A_i^0$, $A_i^1$ have the label $P_i$, with the values 1/2 and 1/2, or 1 and 0, or 0 and 1. For $i\ne j$ there are signs $s_{ij}\in\lbrace0,1\rbrace$ with $s_{ij}+s_{ji}=1$. For $j\ne i$ the card $A_j^g$ has in colour $i$ the value 0 and the label $K(i,e)$ with $g\equiv e+s_{ij}$ modulo 2.

All loads are 1, both kinds have weight 6, and two different cards $x,y$ of a listed deck meet in exactly one colour. We call it $c(x,y)$. For a listed deck $S$ let $w^S$ be its weights, and $w_x^S=0$ for all cards $x\notin S$.

**Theorem 2 (gap).** Let $P$ be a legal set for four colours, and let $W$ be the largest value of $\sum_xw_x$ over all weights $w\ge0$ on $P$ with all loads at most 1. Then

- $W=6$, and $P$ contains a listed deck, or
- $W\lt6-2^{-31}$, and $P$ contains no listed deck.

So no legal set has its largest weight strictly between $6-2^{-31}$ and 6. (This is a statement about the largest weight. If one makes the weights of a listed deck a little smaller, one gets a deck of any weight a little below 6, but on the same cards.)

**Theorem 3 (distance).** Let $P$ be a legal set for four colours, and let $w\ge0$ be weights on $P$ with all loads at most 1 and $\sum_xw_x\ge6-\varepsilon$, where $\varepsilon\ge0$. If $P$ contains a listed deck $S$, then $\sum_{x\in P}|w_x-w_x^S|\le55\varepsilon$. If $\varepsilon\le2^{-31}$, then $P$ contains exactly one listed deck.

**Theorem 4 (colourings with almost the largest number of points).** Let $n\ge10^{248}$ and $6n-3\le N\le6n-1$, and let the edges of $K_N$ be coloured with four colours without a $C_{2n}$ of one colour. Then there are nine disjoint sets $V_x$ of points, one for each card $x$ of a plane $S$, such that

- at most $10^{-9}n$ points lie in no set $V_x$, and every $|V_x|$ differs from $\frac23n$ by at most $10^{-9}n$,
- all but at most $2\cdot10^{-24}n^2$ of the pairs of points from two different sets $V_x,V_y$ have the colour $c(x,y)$.

**What was known, and what is not ours.** The exact page has the details; here is a short form.

- *The lower bounds in Theorem 1 are due to others.* The bound $6n-4$ for all $n$ is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi (Graphs Combin. 22, 2006). The bounds $6n-3$ for all $n$, and $6n-1$ if 3 divides $n-1$, are in the repositories [Ivaj1/erdos-555-even-cycles](https://github.com/Ivaj1/erdos-555-even-cycles), [jartox11/erdos-mining](https://github.com/jartox11/erdos-mining) and [rolottr/erdos-555-denniston-even-cycles](https://github.com/rolottr/erdos-555-denniston-even-cycles) (December 2026). The bound $6n-2$ if 3 divides $2n-1$ is the classical blow-up of the affine plane, usually credited to J. Bierbrauer and A. Gyárfás.
- *The leading term* $R_4(C_{2n})=(6+o(1))n$ was stated by C. Qiao, Z. Lu and Q. Ying, [The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles), 6 December 2026. The same authors use optimal models and stability for the exact value with five colours, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), 22 December 2026.
- *The way from colourings to a finite problem* goes back to T. Łuczak (1999).
- *What is new here, as far as we found,* is the explicit range of $n$. We found no earlier explicit range of $n$ for the exact value with four colours. (Our page [proof-cycles-polynomial-length.md](proof-cycles-polynomial-length.md) has an explicit range for the value up to an error $\varepsilon n$.) Our search was limited, and we may have missed something.

**Plan.** Sections 2 and 3 prove Theorems 2 and 3. Section 4 states what is quoted from other pages and fixes the numbers. Section 5 passes from a colouring to one listed deck. Section 6 goes through the exact count near this deck and gives a number for each place where $n$ has to be large. Section 7 puts the parts together. Section 8 lists all places where the size of $n$ is used, and what the proof depends on. Section 9 describes the program.

**Names of the quoted pages.** [X1] is [proof-cycles-four-colours-exact.md](proof-cycles-four-colours-exact.md), [X2] its second page [proof-cycles-four-colours-exact-2.md](proof-cycles-four-colours-exact-2.md), [X3] its third page [proof-cycles-four-colours-exact-3.md](proof-cycles-four-colours-exact-3.md). [P] is [proof-cycles-polynomial-length.md](proof-cycles-polynomial-length.md), [F] is [proof-cycles-four-colours.md](proof-cycles-four-colours.md), and [E] is [proof-cycles-one-even.md](proof-cycles-one-even.md).

We use the following three statements about decks.

- (1) Every deck for four colours has weight at most 6. (Theorem 3 of [F].)
- (2) Every deck for four colours of weight 6 is a listed deck. (Theorem 2 of [X1], proved on [X2].)
- (3) *Prices* (Lemma 1 of [X1] and its proof). Let $S$ be a listed deck. There are numbers $y_K\in\lbrace\frac12,1\rbrace$ for the labels $K$ of $S$ with sum 6 such that the following holds. Let the *cost* of a card $z$ be the sum of $y_Kz_c$ over the colours $c$ in which $z$ has a label $K$ of $S$. Every card of $S$ has cost 1. Every card $z\notin S$ that meets all cards of $S$ has a cost greater than 1. For the plane all prices $y_K$ are $\frac12$.

Costs are multiples of $\frac14$. So in (3)

(4) every card $z\notin S$ that meets all cards of $S$ has cost at least $\frac54$.

Here $z\notin S$ means that $z$ differs from each card of $S$ in a label or a value. Two cards with the same labels and values are the same card.

## 2. The gap

*Proof of Theorem 2.* The weights $w\ge0$ on $P$ with loads at most 1 form a polytope; it is bounded, because every card has a value $\ge\frac12$. So $W$ is taken at a vertex $w$. Let $P'$ be the set of the cards of positive weight. It is legal, so with the weights $w$ it is a deck, and $W\le6$ by (1).

If $P$ contains a listed deck, then $W\ge6$, so $W=6$. If $W=6$, then $P'$ is a listed deck by (2), and $P$ contains it. It remains to show $W\lt6-2^{-31}$ if $W\lt6$. We may assume $5.99\le W\lt6$.

*A regular system of equations.* Let $p=|P'|$. As $w$ is a vertex, the equations "load = 1" that hold for $w$ determine its $p$ positive weights. So there are $p$ labels $K_1,\dots,K_p$ of load 1 for which the matrix of the values, with $p$ rows for the cards and $p$ columns for these labels, has a determinant different from 0. (The entry is 0 if the card does not have this label.)

*Step (a): at most 17 labels have load 1, so* $p\le17$. Let $T$ be the number of all labels of load 1. At a label $K$ let $H,Q,I$ be the total weights of its hubs, halves and zeros. So $H+\frac12Q\le1$. The ordered pairs $(x,y)$ of cards, $x=y$ allowed, that meet at $K$ have the weight

$$\sum w_xw_y=H^2+2HQ+2HI+Q^2=2(H+Q+I)-D_K,\qquad D_K=H(2-H)+Q(2-2H-Q)+2I(1-H)\ge0 .$$

All ordered pairs meet somewhere; a pair $(x,x)$ does because $x$ has a value $\ge\frac12$. The sum of $H+Q+I$ over the labels of one colour is $W$. So $W^2\le8W-\sum_KD_K$.

If $K$ has load 1, then $Q=2-2H$. So $H+Q=2-H$ and $D_K\ge H(2-H)\ge H$. Let $t_c$ be the number of labels of load 1 in the colour $c$. The sum of $2-H$ over them is at most $W$, so the sum of $H$ over them is at least $2t_c-W$. So the sum of $D_K$ over the labels of colour $c$ is at least $2t_c-W$. Adding the four colours we get $W^2\le8W-(2T-4W)$, that is,

$$2T\le12W-W^2=36-(6-W)^2\lt36 .$$

So $T\le17$.

*Step (b): the weight is a fraction with a small denominator.* Let $B$ be twice the matrix above. Its entries are 0, 1 or 2, and $\det B\ne0$. Let $\mathbf 1$ be the column of $p$ ones. The equations for the loads are $B^Tw=2\cdot\mathbf 1$. So

$$W=\mathbf 1^Tw=2\cdot\mathbf 1^TB^{-1}\mathbf 1=\frac{2z}{\det B}\quad\text{with an integer }z,\qquad 6-W=\frac{6\det B-2z}{\det B} .$$

The numerator is an even integer, and it is not 0. So $6-W\ge2/|\det B|$.

*Step (c):* $|\det B|\lt2^{32}$. Let $a=\frac8{17}$ and let $J$ be the matrix of ones. Then

$$\det(B-aJ)=\det B\cdot(1-a\cdot\mathbf 1^TB^{-1}\mathbf 1)=\det B\cdot\left(1-\frac{aW}2\right)=-\det B\cdot\left(\frac{4W}{17}-1\right) .$$

A card has one label in each colour, so a row of $B$ has at most four entries different from 0. Let it have $g$ entries 2 and $b$ entries 1, so $g+b\le4$. The row of $B-aJ$ has the squared length

$$g(2-a)^2+b(1-a)^2+(p-g-b)a^2=g(4-4a)+b(1-2a)+pa^2\le4(4-4a)+17a^2=\frac{208}{17} ,$$

because $4-4a\gt1-2a\gt0$. By Hadamard's inequality, and since $\frac{208}{17}\gt1$, $p\le17$ and $W\ge5.99$,

(5) $|\det B|\le\left(\frac{208}{17}\right)^{17/2}\Big/\left(\frac{4\cdot5.99}{17}-1\right)\lt4291036387\lt4294967296=2^{32}.$

(The first comparison in (5) is squared and checked with integers by the program. A pocket calculator is enough too: the numerator is about $1.7568\cdot10^9$ and the denominator about $0.40941$.) With (b) this gives $6-W\gt2^{-31}$. ∎

## 3. The distance

*Proof of Theorem 3.* Let $P$ contain the listed deck $S$, and take the prices of (3) for $S$. Every card of $P$ meets all other cards of $P$. So by (3) and (4) the cards of $P$ outside $S$ cost at least $\frac54$. Let $u$ be their total weight, and write $l_K$ for the load of $K$. Then

$$6-\varepsilon+\frac u4\le\sum_{x\in P}w_x\cdot\mathrm{cost}(x)=\sum_Ky_Kl_K=6-\sum_Ky_K(1-l_K) ,$$

where $K$ runs over the labels of $S$. So $\sum_Ky_K(1-l_K)+\frac u4\le\varepsilon$. All terms are $\ge0$. So $u\le4\varepsilon$, and as $y_K\ge\frac12$, the sum of the numbers $1-l_K$ is at most $2\varepsilon$.

Now leave out the cards outside $S$, and let $l_K'$ be the new loads. A card has four labels and values of at most 1, so

$$\sum_K(1-l_K')\le2\varepsilon+4u\le18\varepsilon ,\qquad\text{and all }1-l_K'\ge0 .$$

*Paired stars.* The load $l_K'$ of $K(i,e)$ is the weight of $A_i^e$. So the sum of $|w_x-1|$ over the six cards of $S$ is at most $18\varepsilon$. Together with $u$ this is at most $22\varepsilon$.

*The plane.* Let $w(S)$ be the sum of the nine weights, so $0\le6-w(S)\le\varepsilon+u\le5\varepsilon$. Let $p$ be a point of the plane. The four lines $L$ through $p$ contain $p$ four times and every other point once, and all values are 1/2. So $2\sum_{L\ni p}l_L'=w(S)+3w_p$, and

$$3w_p-2=-2\sum_{L\ni p}(1-l_L')+(6-w(S)) .$$

Every line has three points. So the sum of $|3w_p-2|$ over the nine points is at most $2\cdot3\cdot18\varepsilon+9\cdot5\varepsilon=153\varepsilon$, and the sum of $|w_p-\frac23|$ is at most $51\varepsilon$. Together with $u$ this is at most $55\varepsilon$.

*Exactly one listed deck.* Let $\varepsilon\le2^{-31}$. The largest weight on $P$ is at least $6-\varepsilon$, so by Theorem 2 it is 6 and $P$ contains a listed deck. If $P$ contained two listed decks $S$ and $S'$, we could apply the inequality just proved to $S$ and to the weights $w^{S'}$, with $\varepsilon=0$. This gives $w^{S'}=w^S$, so $S'=S$. ∎

## 4. What is quoted, and the numbers

**Parts.** Let $H$ be a graph on a set of $h$ points and $0\lt\rho\lt1$. For two sets $X,Y$ of points let $E(X,Y)$ be the number of ordered pairs $(u,v)$ such that $uv$ is an edge and exactly one of the statements $u\in X$, $v\in Y$ is true. $H$ is *mixing* if $E(X,Y)\ge\rho z(2h-z)$ for all $X,Y$, where $z=|X|+|Y|$. A bipartite graph $H$ is *bimixing* if for every set $X$ of points at least $\rho|X|(h-|X|)$ edges join $X$ to the other points. These two properties are only used to pass from Lemma 5 to Lemma 6.

**Lemma 5** ((Q1) of [P]; Lemma 1 of [E]). Let $G$ be a graph on $N$ points and $0\lt\rho\lt1$. One can delete at most $2.5\rho N^2$ edges and split the set of points into parts, so that no remaining edge joins two parts, and the remaining graph on each part is mixing, or bipartite and bimixing, with the constant $\rho$.

A *fractional cover* of a graph gives every point $x$ a number $y_x\ge0$ with $y_x+y_z\ge1$ for every edge $xz$. For $0\lt\rho\le\frac1{250}$ put, as in [P],

$$\Lambda=\ln\frac1\rho,\quad s=\left\lfloor\frac{5\Lambda}\rho\right\rfloor,\quad p=\text{the even one of }s,\ s+1,\quad g(h)=(p-1)\left\lceil\frac4{\rho^2}\ln(h^2p)\right\rceil,\quad\sigma=\log_2\frac1\rho+2 .$$

**Lemma 6** (Lemma 5 of [P]). Let $0\lt\rho\le\frac1{250}$ and $0\lt\kappa\le\frac1{10}$. Let $H$ be a graph with $h\gt2n$ points that is mixing, or bipartite and bimixing, with the constant $\rho$, and that contains no $C_{2n}$. Suppose that

(6) $g(h)\le h,$

(7) $1.02\left(\frac{16\sigma}{\rho^2}\ln(16h^2)+\sigma+\frac{32}{\rho^2}\ln(4h^2p)+\frac{8p}{\rho^2}+1\right)\le\frac{\kappa n}{16},$

(8) $\kappa\rho^2n\ge104250\Lambda.$

Then one can delete at most $2.52\cdot10^{12}\frac{\Lambda^3h}{\kappa^4\rho^6}$ edges of $H$ such that the remaining graph has a fractional cover with sum at most $(1+\kappa)n$.

This is the place where a cycle with exactly $2n$ edges is built. Lemma 6 takes the place of the regularity lemma.

**Lemma 7 (sampling).** (Lemma 2 of [P], with a smaller number in place of $M(4)$.) Let $V'$ be a set of $N'$ points. Let every point of $V'$ have a card, and let at most 24 labels be used in all four colours together. Let $0\lt q\le\frac1{10}$ and $m=\left\lceil24\cdot\frac{40}q\ln\frac1q\right\rceil$. Let $B\gt0$ be such that for every label the values at this label, added over all points of $V'$, have a sum of at most $B$. Suppose that at most $\frac q{5m}N'^2$ unordered pairs of different points have cards that do not meet, and that $N'\ge\frac{20m}q$. Let $M$ be a number with the following property: whenever $P$ is a legal set of cards of points of $V'$, all weights $w\ge0$ on $P$ with loads at most 1 have a sum of at most $M$. Then

$$N'\le\frac{MB}{1-q} .$$

*Why this follows from the proof in* [P]. Lemma 2 of [P] is this statement for $k=4$ colours and $D=24$ labels (one can add labels without points until there are 24), with $M=M(4)$, the largest weight of any deck. Its proof draws $m$ points at random, deletes some of them, and keeps a set $S'$ of points, any two of which have cards that meet, and each of which has a value $\ge\frac12$. The number $M(4)$ enters at one place only, in the sentence "So the least sum is at most $M(k)$"; the last line of the proof only repeats this bound. There it bounds $\sum w_i$ for weights $w_i\ge0$ on the points of $S'$ with all loads at most 1. Points of $S'$ with the same card can be joined to one card, whose weight is the sum. Then the different cards of the points of $S'$ form a legal set $P$ as in the definition of $M$. So $M$ can replace $M(4)$ there, and the rest of the proof does not change. ∎

**The numbers.** Choose one after the other

$$\varepsilon_1=2^{-31},\quad q=2^{-34},\quad\kappa=2^{-36},\quad\theta=2^{-40},\quad\eta=\frac1{1000},$$

$$m=\left\lceil\frac{960}q\ln\frac1q\right\rceil,\quad\rho=\frac q{101m},\quad\tau=20\rho,\quad\Lambda=\ln\frac1\rho,\quad f=1-\frac{2\tau}\theta .$$

None of them depends on $n$. Numerically $m=388682926240764$, $\frac1\rho\approx6.744\cdot10^{26}$, $\Lambda\approx61.776$, $\tau\approx2.966\cdot10^{-26}$ and $1-f\approx6.52\cdot10^{-14}$. From now on $n\ge10^{248}$ and $6n-3\le N\le6n-1$. We need

| | condition | left side divided by right side at $n=10^{248}$, rounded up |
|---|---|---|
| (N1) | $1.008\cdot10^{12}\frac{\Lambda^3}{\kappa^4\rho^7}\le6n-3$ | 0.5606 |
| (N2) | $\rho\le\frac1{250}$, $15.4\le\Lambda$, $q\le\frac1{10}$, $\kappa\le\frac1{10}$ | $4\cdot10^{-25}$, 0.25, $6\cdot10^{-10}$, $2\cdot10^{-10}$ |
| (N3) | $f\gt0$ and $\tau\le\frac q{5m}f^2$ | 0.9901 |
| (N4) | $\frac{20m}q\le f\cdot(6n-3)$ | $3\cdot10^{-223}$ |
| (N5) | $6-\frac{(1-q)f}{1+\kappa}\left(6-\frac3n\right)\lt\varepsilon_1$ | 0.9384 |
| (N6) | $5\left(6\kappa+54\theta+\frac3n\right)\le\frac23-0.65$ | $5\cdot10^{-8}$ |
| (N7) | $5\left(6\kappa+\frac{72}{0.65}\tau+\frac3n\right)+\frac{72\tau}\eta\le\eta$ | $5\cdot10^{-7}$ |

*Why they hold.* At $n=10^{248}$ the program checks all of them with fractions; the logarithms are enclosed between two fractions. (N2), (N4), (N6) and (N7) have a lot of room. (N3) and (N5) can also be seen by hand. In (N3) we have $\tau=\frac q{5m}\cdot\frac{100}{101}$, and $f^2\ge\frac{100}{101}$. In (N5) the left side is at most $6q+6\kappa+6(1-f)+\frac3n$, because $\frac{(1-q)f}{1+\kappa}\ge1-q-\kappa-(1-f)$. Here $6q+6\kappa=\frac{15}{16}\cdot2^{-31}$, and the remaining $\frac1{16}\cdot2^{-31}\approx2.9\cdot10^{-11}$ is larger than $6(1-f)+\frac3n\approx4\cdot10^{-13}$.

*Why they stay true for larger n.* In (N1) and (N4) $n$ occurs only on the right side, which grows with $n$. (N2) and (N3) do not contain $n$. In (N5), (N6) and (N7) the left side has the form $A+\frac{A'}n$ with $A'\ge0$, so it falls when $n$ grows, and the right side does not contain $n$.

Only (N1) needs $n$ near $10^{248}$: (N4) holds from $2.3\cdot10^{25}$ on, (N5) from $1.1\cdot10^{11}$ on, and (N6) and (N7) from $10^5$ on. With these constants it is true at $10^{248}$ and false at $10^{247}$.

**The conditions of Lemma 6.** As $\frac1\rho\ge250$ and $6n\gt1.008\cdot10^{12}\frac{\Lambda^3}{\kappa^4\rho^7}$ by (N1), we have

(9) $n\ge10^{12}\frac{\Lambda^3}{\kappa^4\rho^6}.$

We show that (6), (7), (8) hold for all $h$ with $2n\lt h\le12n$. This is Section 8.2 of [P], with 4 colours. We have $p\le\frac{5\Lambda}\rho+1\le\frac{6\Lambda}\rho\le n$ and $\sigma\le1.81\Lambda$ (because $\frac1{\ln2}\lt1.4428$ and $0.367\Lambda\gt2$), and we use $\ln x\le\sqrt x$ for $x\ge1$.

- (8) follows at once from (9).
- (6): $\ln(h^2p)\le3\ln h\le3\sqrt h$. So $g(h)\le p\left(\frac{12}{\rho^2}\sqrt h+1\right)\le\frac{6\Lambda}\rho\cdot\frac{13}{\rho^2}\sqrt h=\frac{78\Lambda}{\rho^3}\sqrt h$. This is at most $h$, because $h\ge\frac{6084\Lambda^2}{\rho^6}$ by (9).
- (7): $16h^2\le2304n^2\le n^5$ and $4h^2p\le576n^3\le n^6$. With $192\le12.5\Lambda$ and $\sigma+1\le\frac\Lambda{\rho^3}$ the bracket in (7) is at most

$$\frac1{\rho^2}\left(144.8\Lambda\ln n+192\ln n+\frac{48\Lambda}\rho+\frac\Lambda\rho\right)\le\frac\Lambda{\rho^2}\left(158\ln n+\frac{49}\rho\right) .$$

So (7) holds if $n\ge\frac{16.32\Lambda}{\kappa\rho^2}\left(158\ln n+\frac{49}\rho\right)$. As $16.32\cdot158\lt2600$, $16.32\cdot49\lt800$ and $\ln n\le\sqrt n$, it is enough that $\sqrt n\ge\frac{5200\Lambda}{\kappa\rho^2}$ and $n\ge\frac{1600\Lambda}{\kappa\rho^3}$. Both follow from (9).

## 5. From a colouring to one listed deck

**Proposition 8.** Let $n\ge10^{248}$ and $6n-3\le N\le6n-1$, and let the edges of $K_N$ be coloured with four colours without a $C_{2n}$ of one colour. Put $\omega=6\kappa+\frac{72}{0.65}\tau+\frac3n$. Then there are a listed deck $S$ and disjoint sets $V_x$ of points, $x\in S$, such that

- (a) at most $5\omega n$ points lie in no set $V_x$, and $|V_x|$ differs from $w_x^Sn$ by at most $5\omega n$ for all $x\in S$,
- (b) all but at most $36\tau n^2$ of the pairs of points from two different sets $V_x,V_y$ have the colour $c(x,y)$.

*Proof.* Let $V$ be the set of the $N$ points, and $B=(1+\kappa)n$.

**Kept edges.** Apply Lemma 5 with $\rho$ to the graph of each colour. In each colour at most $2.5\rho N^2$ edges are deleted. Apply Lemma 6 to every part with $h\gt2n$ points; here $h\le N\lt12n$, and the part contains no $C_{2n}$ of this colour. For one colour this deletes, in all parts together, at most

$$2.52\cdot10^{12}\frac{\Lambda^3N}{\kappa^4\rho^6}\le2.5\rho N^2$$

further edges; the inequality is $N\ge1.008\cdot10^{12}\frac{\Lambda^3}{\kappa^4\rho^7}$, which is (N1). Edges that are not deleted are called *kept*. So at most $20\rho N^2=\tau N^2$ edges are not kept. In every part the kept edges have a fractional cover with sum at most $B$. For a part with more than $2n$ points this is Lemma 6, and in a smaller part we give every point the number $\frac12$.

**Cards.** Let $K$ be a component of the graph of the kept edges of one colour (it may be a single point). It lies in one part. Choose a fractional cover of $K$ with the least sum $\nu(K)$ and with values in $\lbrace0,\frac12,1\rbrace$. This is possible by a standard fact. Then $\nu(K)\le B$, and $\nu(K)$ is at most half the number of points of $K$. In each colour form groups of components. Start with one group for each component, and as long as there are two groups in each of which the numbers $\nu(K)$ have a sum of at most $\frac B2$, unite two such groups. In every group the sum stays at most $B$. At the end at most one group has a sum of at most $\frac B2$. All sums together are at most $\frac N2$, so fewer than $\frac NB\lt6$ groups have a sum of more than $\frac B2$. So there are at most 6 groups in each colour.

The card of a point has in each colour the group of the point as label, and the number of the point in the cover as value. At most 24 labels are used, and for every label the values of all points at this label have a sum of at most $B$. Moreover:

(10) if an edge of colour $c$ is kept, then the cards of its two ends meet in the colour $c$.

Indeed, the two ends lie in one component, and their values have a sum of at least 1.

**A listed deck exists.** Call a point *poor* if more than $\theta N$ of its edges are not kept. There are at most $\frac{2\tau}\theta N$ poor points. Let $V'$ be the set of the others, so $|V'|\ge fN$. We claim that among the cards of the points of $V'$ there are all cards of some listed deck $S$.

Suppose not. Then no legal set of cards of points of $V'$ contains a listed deck. So by Theorem 2 the number $M=6-\varepsilon_1$ has the property in Lemma 7. By (10) at most $\tau N^2$ pairs of points of $V'$ have cards that do not meet, and $\tau N^2\le\frac q{5m}f^2N^2\le\frac q{5m}|V'|^2$ by (N3). By (N4) $|V'|\ge fN\ge\frac{20m}q$. So Lemma 7 gives

$$f\cdot(6n-3)\le fN\le|V'|\le\frac{(6-\varepsilon_1)(1+\kappa)n}{1-q} .$$

But (N5) says $\frac{(1-q)f}{1+\kappa}\left(6-\frac3n\right)\gt6-\varepsilon_1$. This is a contradiction.

We fix $S$ and its prices $y_K$ from (3). The sample in the proof of Lemma 7 is not used any more. What follows is about all points of $V$.

**Counting with prices.** For $x\in S$ let $V_x$ be the set of all points of $V$ whose card is $x$. It is not empty. Choose a point $s_x$ in each $V_x$, and let $G$ be the set of all points of $V$ whose card meets all cards of $S$ other than itself. Let $r$ be the number of points of $V$ outside $G$.

(11) $r$ is at most the number of edges at the points $s_x$, $x\in S$, that are not kept.

Indeed, if $v\notin G$, then the card of $v$ is different from some card $x\in S$ and does not meet it. So $v\ne s_x$, and the edge $vs_x$ is not kept, by (10).

All sets $V_x$ lie in $G$, because $S$ is legal. Let $U$ be the set of the other points of $G$. Write $c_v$ for the cost of the card of $v$ with respect to $S$. So $c_v=1$ on the sets $V_x$, and $c_v\ge\frac54$ on $U$ by (4). For a label $K$ of $S$ let $L_K\le B$ be the sum of the values at $K$ over all points of $V$. Then $\sum_vc_v=\sum_Ky_KL_K=6B-\sum_Ky_K(B-L_K)$. Define $\omega'$ by $\omega'n=6B-N+r$. Then

(12) $\sum_Ky_K(B-L_K)+\sum_{v\in U}(c_v-1)+\sum_{v\notin G}c_v=\omega'n.$

To see this, subtract $N=\sum_v1$ from $\sum_vc_v$ and add $r$. All terms on the left side of (12) are $\ge0$, and $c_v-1\ge\frac14$ for $v\in U$. We have $6B-N=6n+6\kappa n-N$, and this lies between $6\kappa n$ and $6\kappa n+3$, so it is positive. So

(13) $r\le\omega'n,\quad|U|\le4\omega'n,\quad\kappa n\le\frac16\omega'n,\quad\omega'\le6\kappa+\frac{r+3}n.$

In particular at most $r+4\omega'n\le5\omega'n$ points lie in no set $V_x$. Next we show

(14) $|V_x|$ differs from $w_x^Sn$ by at most $5\omega'n$ for all $x\in S$.

*Paired stars.* Let $K=K(i,e)$ and $x=A_i^e$. In $S$ only $x$ has a positive value at $K$, and this value is 1. So $|V_x|$ is $L_K$ minus the values at $K$ of the points outside all sets $V_y$. So $|V_x|\le B$. A point $v\in U$ has at $K$ a value of at most $1\le4(c_v-1)$, and a point $v\notin G$ has a value of at most $2c_v$, because $y_K\ge\frac12$. Also $B-L_K\le2y_K(B-L_K)$. So by (12) $|V_x|\ge B-4\omega'n$. As $B=n+\kappa n$ and $\kappa n\le\omega'n$, this gives (14).

*The plane.* Let $x$ be the card of the point $p$ of the plane. For a point $v\in V$ let $\zeta_v$ be the sum of the values of its card at the four lines through $p$. It is 2 for $v\in V_x$, and $\frac12$ for $v\in V_y$ with $y\in S$, $y\ne x$. Let $V^\ast$ be the set of the points in no set $V_y$. So

$$\sum_{L\ni p}L_L=2|V_x|+\frac12\left(N-|V^\ast|-|V_x|\right)+\sum_{v\in V^\ast}\zeta_v ,$$

$$2B-3|V_x|=2\sum_{L\ni p}(B-L_L)+\sum_{v\in V^\ast}(2\zeta_v-1)-(6B-N) .$$

As all prices are $\frac12$, we have $6B-N=\frac12\sum_L(B-L_L)+\sum_{v\in V^\ast}(c_v-1)$, where $L$ runs over all 12 lines. Insert this:

$$2B-3|V_x|=\frac32\sum_{L\ni p}(B-L_L)-\frac12\sum_{L\not\ni p}(B-L_L)+\sum_{v\in V^\ast}(2\zeta_v-c_v) .$$

The cost $c_v$ is half the sum of the values of the card of $v$ at all lines. So $0\le\zeta_v\le2c_v$ and $-c_v\le2\zeta_v-c_v\le3c_v$. For $v\in U$ we have $c_v\ge\frac54$, so $c_v\le5(c_v-1)$ and $3c_v\le15(c_v-1)$. For $v\notin G$ the term in (12) is $c_v$ itself. Compare each term with its term in (12), where a line $L$ has the term $\frac12(B-L_L)$. The result is

$$-5\omega'n\le2B-3|V_x|\le15\omega'n,\qquad\text{that is,}\qquad\frac23B-5\omega'n\le|V_x|\le\frac23B+\frac53\omega'n .$$

As $\frac23B=\frac23n+\frac23\kappa n$ and $\kappa n\le\frac16\omega'n$, this gives (14).

**First choice of the points.** Choose $s_x$ in $V'$ for all $x\in S$. This is possible by the choice of $S$. As $s_x$ is not poor and $S$ has at most nine cards, (11) gives $r\le9\theta N\le54\theta n$. So $\omega'\le6\kappa+54\theta+\frac3n$. By (14) and (N6) $|V_x|\ge\left(\frac23-5\omega'\right)n\ge0.65n$ for all $x\in S$. The sets $V_x$ do not depend on the choice of the points $s_x$.

**Second choice of the points.** Now let $s_x$ be a point of $V_x$ with the smallest number of edges that are not kept. This number is at most the average over $V_x$. The sets $V_x$ are disjoint, and the sum over all points of $V$ of the numbers of edges that are not kept is at most $2\tau N^2$. So by (11)

$$r\le\frac{2\tau N^2}{0.65n}\le\frac{72}{0.65}\tau n .$$

So (13) gives $\omega'\le\omega$, and (13) and (14) give (a).

**Colours.** Let $v\in V_x$ and $v'\in V_y$ with $x\ne y$, and let the edge $vv'$ have a colour different from $c(x,y)$. The cards $x$ and $y$ meet only in the colour $c(x,y)$. So by (10) this edge is not kept. There are at most $\tau N^2\le36\tau n^2$ such edges. This proves (b). ∎

## 6. The points near the listed deck

On the page [X3] the numbers of points near the plane and near the paired stars are counted exactly. There $\eta=\frac1{1000}$, as here, and the input is the following. We have a colouring of $K_N$ without a $C_{2n}$ of one colour, with $6n-4\le N\le6n$, a listed deck $S$, and disjoint sets $V_x$, $x\in S$, called blocks. $X$ is the set of the points in no block. These satisfy

- (C1) $|X|\le\eta n$, and $|V_x|$ differs from $w_x^Sn$ by at most $\eta n$;
- (C2) a point $v\in V_x$ has the colour $c(x,y)$ to all but at most $\eta n$ points of $V_y$, for all $y\ne x$;
- (C3) for a point $v\in X$ and a block $V_x$ there is a colour in which $v$ is joined to at least $n/8$ points of $V_x$.

**Lemma 9 (cleaning).** In the situation of Proposition 8 let a point of $V_x$ be *bad* if for some $y\ne x$ it is joined to more than $\eta n$ points of $V_y$ in colours other than $c(x,y)$. Take all bad points out of the sets $V_x$. Then (C1), (C2) and (C3) hold.

*Proof.* A pair of points as in Proposition 8(b) with a wrong colour has two ends. So there are at most $\frac{2\cdot36\tau n^2}{\eta n}=\frac{72\tau}\eta n$ bad points. So $|X|$ and the differences in (C1) are at most $\left(5\omega+\frac{72\tau}\eta\right)n$, and this is at most $\eta n$ by (N7). (C2) holds by the definition of a bad point. For (C3) we need $\frac14\left(\frac23-\eta\right)\ge\frac18$, and this is true. ∎

(On [X3] the same is done with a bound $\delta_0n^2$, $\delta_0=\eta^2/3$, for the wrong pairs. After the cleaning $\delta_0$ does not occur any more.)

**Proposition 10.** Let $n\ge1000$ and $6n-4\le N\le6n$, and let a colouring of $K_N$ with four colours without a $C_{2n}$ of one colour satisfy (C1), (C2) and (C3) with $\eta=\frac1{1000}$. Then

- $N\le6n-4$ if $S$ is one of the paired stars,
- $N\le6n-2$, $6n-3$, $6n-4$ for $n\equiv1,2,0$ modulo 3, if $S$ is the plane.

*Proof.* This is the proof of Theorem 4 in Sections 5, 6 and 7 of [X3], from (C1), (C2) and (C3) on. It is written there for "large $n$". We go through it and list every place where the size of $n$ is used. The numbers of the lemmas, rules and steps are those of [X3]. The last column gives the least $n$ from which on the inequality holds for $\eta=\frac1{1000}$. Each inequality can be written as $An\ge A'$ with $A\gt0$, so it stays true for larger $n$.

| | place in [X3] | inequality that is needed | $n\ge$ |
|---|---|---|---|
| 1 | (C3) | $\frac14\left(\frac23-\eta\right)n\ge\frac n8$ | 1 |
| 2 | Section 5, inserting $v$: the points $v^-,v^+$ | $\frac n8\ge3\eta n+2$ | 17 |
| 3 | Section 5, inserting $v$: the point $u$ | $(1-2\eta)n\ge3\eta n+2$ | 3 |
| 4 | Lemma 11, bipartite, $h=\frac{t+1}2$ with $t\le\frac{3n}2$ | $\frac12\left(\frac{3n}2+1\right)\le0.76n$ | 50 |
| 5 | Lemma 11, bipartite, choice of $h$ points; up to 11 are forbidden | $0.76n\le(1-\eta)n-11$ | 47 |
| 6 | Lemma 11, bipartite, degrees, with $h\ge\frac n4$ | $h-2\eta n\ge\frac{h+2}2$ | 9 |
| 7 | Lemma 11, same side, the point $z$ | $(1-3\eta)n\ge12$ | 13 |
| 8 | Lemma 11, tripartite, $h=t+1$ | $\frac13\left(\frac{3n}2+1\right)+2\le0.51n$ | 234 |
| 9 | Lemma 11, tripartite, choice of the points | $0.51n\le\left(\frac23-\eta\right)n-10$ | 65 |
| 10 | Lemma 11, tripartite, degrees $\frac23h-4-2\eta n\ge\frac{h+1}2$, with $h\ge\frac n2$ | $\frac n{12}\ge4.5+2\eta n$ | 56 |
| 11 | Lemma 12, at most six different neighbours | $\frac n8\ge6$ | 48 |
| 12 | Lemma 12, lengths for $r=2$ | $n-4\ge\frac n2$ | 8 |
| 13 | Lemma 12, lengths for $r=3$ | $\frac{2n-6}3-2\ge\frac n2$ | 24 |
| 14 | Rule 1, degrees | $2\left(\frac23-\eta\right)n-6\eta n\ge n$ | 1 |
| 15 | (F1), degrees $h-2\eta n\ge\frac12(h+\lvert Q\rvert+1)$ | $(1-\eta)n\ge4\eta n+\eta n+1$ | 2 |
| 16 | (F2), degrees $h-\eta n\ge\frac12(h+\lvert Q_0\rvert+\lvert Q_1\rvert+1)$ | $(1-\eta)n\ge2\eta n+\eta n+1$ | 2 |
| 17 | (A1), the point $z$ | $(2-6\eta)n\ge2$ | 2 |
| 18 | (A1), lengths | $n-7\ge\frac n2$ | 14 |
| 19 | (A2), the points $u_s$ | $(1-2\eta)n\ge2\eta n$ | 1 |
| 20 | (A2), degrees $h-2\eta n\ge\frac12(h+m+1)$, $m\le2\eta n$ | $(1-\eta)n\ge4\eta n+2\eta n+1$ | 2 |
| 21 | (A3), inserting at most $17\eta n$ points | $\left(\frac18-\eta-16\eta-34\eta\right)n\ge1$ | 14 |
| 22 | (A3), degrees, with $h\ge(2-17\eta)n$ | $h-1-\eta n\ge n$ | 2 |

Some remarks.

- *Row 2.* At most $|X|\le\eta n$ points are inserted at the same time, and each needs at most three ordinary points. So at most $3\eta n$ points have to be avoided.
- *Rows 4 to 7.* If $y,y'$ are on the same side, Lemma 11 is applied once more with $t-1$ and with one more point to be avoided. Then $h=\frac t2\ge\frac n4$, and at most 11 points are forbidden. So the rows cover this case.
- *Rows 12, 13 and 18* are for the lower bound $t\ge\frac n2$ in Lemma 11. The numbers of edges are at most $n$ there, so the upper bound $\frac{3n}2$ is clear.
- *Rows 15, 16 and 20* use the lower bound $h\ge(1-\eta)n$.
- *Lemma 10* needs only $h\ge3$ points, or $h\ge2$ on each side. This holds at all places.
- *The other choices of sets* need only $\eta=\frac1{1000}$. In (F1) we need $h\le n$ points of a zero side, which has at least $2(1-\eta)n$ points, without at most $\eta n$ points. In (F2) the set $U_e$ must contain at most $3\eta n$ prescribed points. In (A2) we need $h\le n$ points of a zero side without at most $2\eta n$ points. In (F3), (F4), (F5) and (A4) only Lemma 12 is used.
- *The counting* in Rules 2 and 3, in the rest of Section 6 of [X3] and in the statements (10), (11), (12), the claim, and the cases A and B of its Section 7 uses only whole numbers and the facts proved before. There $n$ need not be large.

All numbers in the last column are at most 234, so $n\ge1000$ is enough. ∎

## 7. End of the proofs

*Proof of Theorem 1.* The lower bounds are proved for all $n\ge2$ in Section 2 of [X1]; they are due to others, see Section 1. For the upper bounds let $n\ge10^{248}$, and let $N_n=6n-1$, $6n-2$, $6n-3$ for $n\equiv1,2,0$ modulo 3. Suppose that there is a colouring of $K_{N_n}$ with four colours without a $C_{2n}$ of one colour. By Proposition 8 and Lemma 9 we have a listed deck $S$ and blocks with (C1), (C2), (C3). By Proposition 10 $N_n\le6n-4$ if $S$ is one of the paired stars, and $N_n\le6n-2$, $6n-3$, $6n-4$ for $n\equiv1,2,0$ modulo 3 if $S$ is the plane. All this is false. So $R_4(C_{2n})\le N_n$. ∎

*Proof of Theorem 4.* Take $S$ and the sets $V_x$ of Proposition 8. As $N\ge6n-3$, Lemma 9 and Proposition 10 show that $S$ is not one of the paired stars. So $S$ is the plane. We have $6\kappa\lt8.74\cdot10^{-11}$, and the two other terms of $\omega$ are together less than $10^{-23}$. So $5\omega\lt4.4\cdot10^{-10}$. Also $36\tau\lt1.1\cdot10^{-24}$. ∎

## 8. Where the size of n is used, and what the proof depends on

**All places where n has to be large.** Each has its inequality on this page.

| place | inequality | holds for |
|---|---|---|
| Section 5, number of deleted edges | (N1) | $n\ge10^{248}$; false at $10^{247}$ |
| Lemma 6, its three conditions | (6), (7), (8) for $2n\lt h\le12n$ | proved from (9), which follows from (N1) |
| Lemma 7, number of points | (N4) | $n\ge10^{248}$, with much room |
| Section 5, a listed deck exists; terms with $\frac3n$ | (N5) | $n\ge10^{248}$, with much room in $n$ |
| Section 5, first choice of the points | (N6) | the same |
| Lemma 9 (cleaning) | (N7) | the same |
| Proposition 10 | the 22 rows in Section 6 | $n\ge234$ |
| lower bounds | none | $n\ge2$ |

The proofs of the quoted Lemmas 5, 6 and 7 need nothing else about $n$; their assumptions are stated in full in Section 4.

**What the proof depends on.**

- (1), the bound 6 for decks. This is Theorem 3 of [F], with a computer check. The theorem of Qiao, Lu and Ying would do as well, see [X1].
- (2), the list of the optimal decks. This is Theorem 2 of [X1], proved on [X2] with a computer check in integers. It also uses the bounds 3 and 4 for decks with two and three colours, from Section 3 and Theorem 3 of [F].
- Lemma 1 of [X1] (prices), by hand. The program of this page checks it again for all cards.
- Lemmas 2 and 5 of [P] and Lemma 1 of [E], by hand. Their proofs use Lemmas 3 and 4 of [P], Lemma 2 of [E], and Lemma 1 and parts (i) and (ii) of the proof of Lemma 2 of [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md), all by hand.
- Sections 5, 6 and 7 of [X3], by hand.

The regularity lemma is not used. These pages have not been peer reviewed, and no human expert has read them.

**Why the number is so large.** The bound in (N1) is about $\frac16\cdot10^{12}\Lambda^3\kappa^{-4}\rho^{-7}$. By (N5) $q$ and $\kappa$ have to be smaller than about a sixth of the gap $2^{-31}$, and $\rho$ is about $q^2$ divided by $97000\ln\frac1q$. We did not try to make the number small.

## 9. The program

The program [code/cycles_four_colours_explicit.py](code/cycles_four_colours_explicit.py) needs only the standard library of Python (3.8 or newer), uses fixed seeds and takes a few seconds. Run

    python3 code/cycles_four_colours_explicit.py

It decides everything with integers and fractions; logarithms are enclosed between two fractions that differ by less than $2^{-150}$. At the end it prints one line that begins with `ALL CHECKS PASSED` and says what was checked. If a check fails, the last line begins with `FAILED`, and the exit status is 1.

**What the proof needs from it.**

1. The conditions (N1) to (N7) at $n=10^{248}$. For each of them the program also checks the signs of the coefficients that make it true for all larger $n$. By hand this is the remark after the table in Section 4.
2. The comparison (5), that is, the determinant bound.

Both could be done with a pocket calculator. Everything else on this page is by hand.

**What it checks besides.**

3. The conditions (6), (7), (8) of Lemma 6 directly at $n=10^{248}$ for the worst $h$.
4. The last column of the table in Section 6.
5. All cards against all 217 listed decks with fixed names, the plane and $3^3\cdot2^3$ forms of the paired stars. These decks are legal and have weight 6 and loads 1. Every other card that meets all cards of the deck costs at least $\frac54$. The inequalities for one card after (12) hold for all cards.
6. The identities in Sections 2, 3 and 5 on examples: 300 matrices, and 400 systems of points around a listed deck. Such examples can find mistakes, but they are not a proof.

In every part false versions are tried, and the program fails if one of them is not caught. Examples are $n=10^{247}$, the gap $2^{-32}$, $q$ or $\kappa$ larger or smaller by the factor 2, 18 labels of load 1 in step (a), the determinant bound without the shift by $aJ$, cost at least $\frac32$ in place of $\frac54$, and $\eta=\frac1{408}$ in Section 6.

*What the program does not check:* the quoted theorems and lemmas. Theorem 2 of [X1] and Theorem 3 of [F] have their own programs, described on [X2] and [F].

This text has not been peer reviewed, and no human expert has read it. It is not formalised in Lean. Worked out with the help of an AI assistant.
