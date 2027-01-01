# Long even cycles in five or more colours: at most (2k-3/2)n+o(n)

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

Worked out with the help of an AI assistant. No human expert has read this proof.

*Smaller factors, for every k from 5 to 48 and every k ≥ 62, are on the page [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md). That page uses the tools of this one.*

## 1. Results

$R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph $K_N$ with $k$ colours contains a cycle $C_{2n}$ with $2n$ edges, all of one colour. Here $k$ is fixed and $n$ is large.

**Theorem 1.** For every fixed $k\ge 5$ we have $R_k(C_{2n})\le(2k-\frac32)n+o(n)$ as $n\to\infty$.

**Theorem 2.** For every fixed $k\ge 49$ we have $R_k(C_{2n})\le(2k-\frac32-\frac1{\sqrt k})n+o(n)$ as $n\to\infty$.

The same bounds hold for the path $P_{2n}$ with $2n$ points, because $C_{2n}$ contains it.

| $k$ | factor here | factor on the page [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md) | lower bound $2k-2$ |
|---|---|---|---|
| 5 | 8.5 (the page [proof-cycles-five-colours-2.md](proof-cycles-five-colours-2.md) has the better 8.1, by computer) | 8.583 | 8 |
| 6 | 10.5 | 10.568 | 10 |
| 7 | 12.5 | 12.558 | 12 |
| 18 | 34.5 | 34.522 | 34 |
| 19 | 36.5 | 36.68 | 36 |
| 100 | 198.4 | 198.68 | 198 |

**What was known.** The factor $2k-1$, for $k\ge 4$, is due to C. Knierim and P. Su (Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26). The lower bound $R_k(C_{2n})\ge 2(k-1)(n-1)+2$, with the factor $2k-2$, is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi (New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22, 2006). Earlier upper bounds are listed on the page [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md).

The proof is by hand, apart from arithmetic with fractions, which the program [code/cycles_five_or_more_colours_2.py](code/cycles_five_or_more_colours_2.py) does exactly. It does not use the four-colour value or any computer search.

**What we do not claim.** We do not have the asymptotic value for any $k\ge 5$. There is no explicit $n$ and no estimate of the error term, because the reduction uses the regularity lemma. Nothing is claimed for $k\le 4$.

## 2. Types and the reduction

**Definitions.** A *type* $x$ gives each of the $k$ colours a *label* and a *value* 0, 1/2 or 1, with at least one value $\ge 1/2$. A value 1 is a *hub*, 1/2 a *half*, 0 a *zero*. Two types *meet* in a colour if they have the same label there and their values there add up to at least 1. A finite set of types is *legal* if any two different types of it meet in at least one colour. (Every type meets itself, in the colours of its hubs and halves.) Labels of different colours have nothing to do with each other.

Weights $w_x\ge 0$ are *allowed* if for every label of every colour the *load*, the sum of $w_x$ times the value of $x$ over the types $x$ with this label, is at most 1. Let $T=\sum w_x$, and let $M(k)$ be the supremum of $T$ over all legal sets and all allowed weights.

**Theorem 3.** We have $M(k)\le 2k-\frac32$ for every $k\ge 5$, and $M(k)\le 2k-\frac32-\frac1{\sqrt k}$ for every $k\ge 49$.

**Theorem 3 implies Theorems 1 and 2.** A *k-system of capacity* $\nu$ is a finite set of points in which every pair of different points has exactly one of $k$ colours, such that for every component of the graph of one colour the largest fractional matching has size at most $\nu$. Section 2 of [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md) shows, for the same definition of $M(k)$, that every $k$-system of capacity $\nu>0$ has at most $M(k)\nu+1$ points. For every component of every colour one takes a minimal fractional cover with values in 0, 1/2, 1. A point becomes a type, with the components as labels and the cover as values. (At most one point has only zeros. It is left out, and this is the term $+1$.)

Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), used without odd colours, says: if for every $\varepsilon'>0$ all $k$-systems of sufficiently large capacity $\nu$ have at most $(B+\varepsilon')\nu$ points, then $R_k(C_{2n})\le(B+\varepsilon)n$ for every $\varepsilon>0$ and all large $n$. Here $k\ge 2$ is any fixed number, and all cycles have the same length $2n$. Its proof uses the regularity lemma and connected matchings, a method of Łuczak. We use it with the bounds of Theorem 3 as $B$. ∎

The rest of this page proves Theorem 3.

**A vertex.** Fix a legal set. Every type has a value $\ge 1/2$, so every allowed weight is at most 2, and the allowed weights form a bounded polyhedron. Take a vertex with $T$ as large as possible and delete the types of weight 0. The set stays legal and $T$ and the loads do not change. At a vertex the conditions that hold with equality determine the weights. So

(V) the number of types is at most the number of labels with load exactly 1, and so at most the sum of all loads.

**Notation.** The type $x$ has $p$ hubs and $q$ halves, $p+q\ge 1$, and $w$ is its weight; we call it a $(p,q)$-type. It is *pure* if $(p,q)=(1,0)$, *hubless* if $p=0$, and a *one-hub type* if $p=1$. (So pure types are one-hub types.) At a label let $H,Q,I$ be the weights of the types which have there a hub, a half, a zero. So $H+Q/2\le 1$, and the halves at a label weigh $Q\le 2(1-H)\le 2$. Let $m(x,y)$ be the number of colours in which $x$ and $y$ meet. It is $\ge 1$, and $m(x,x)=p+q$. Sums over $x\ne y$ run over ordered pairs. Put $T=2k-2+\varepsilon$. We always assume $\varepsilon>0$.

## 3. Tools

**3.1. The main inequality.** For every $u\ge 0$

(1) $\varepsilon T\le\sum_x v(x)-\sum_{x\ne y}(m(x,y)-1)w_xw_y$, where $v(x)=(2-p)w+u((p+\frac q2)w-1)-(p+q-1)w^2$.

*Proof.* The ordered pairs, also with $x=y$, that meet at a given label have the weight $H^2+2HQ+2HI+Q^2=2(H+Q+I)-D$ with

$$D=H(2-H)+Q(2-2H-Q)+2I(1-H)\ge H(2-H)\ge H.$$

The sum of $H+Q+I$ over all labels is $kT$. So

$$T^2+\sum_{x,y}(m(x,y)-1)w_xw_y=2kT-\sum D,\qquad \sum D\ge\sum H=\sum_x pw.$$

The terms with $x=y$ on the left are $(p+q-1)w^2$. So

$$T(2k-T)\ge\sum_x pw+\sum_x(p+q-1)w^2+\sum_{x\ne y}(m(x,y)-1)w_xw_y.$$

Subtract $2T$, and note that $T(2k-T)-2T=-\varepsilon T$. By (V), $\sum_x((p+\frac q2)w-1)\ge 0$. Add $u$ times this. ∎

All terms $m-1$ are $\ge 0$, so pairs may be dropped. In particular $T\le 2k$. The inequality between the two means gives

(2) $v/w\le 2-p+u(p+\frac q2)-2\sqrt{u(p+q-1)}$.

**3.2. Hubless types.** Let $y$ be a hubless type with weight $w$ and $z$ zeros. All types meet $y$, and $y$ meets itself $k-z\ge 1$ times. At a label where $y$ has a half, the types that meet $y$ weigh $H+Q\le 2-H$. At a label where $y$ has a zero, they weigh $H$. So

$$T+(k-z-1)w\le\sum_{\text{halves of }y}(2-H)+\sum_{\text{zeros of }y}H\le 2k-z.$$

As $T=2k-2+\varepsilon$, this gives:

(3) $z\le 1$. If $z=0$, then $w\le(2-\varepsilon)/(k-1)$. If $z=1$, then $w\le(1-\varepsilon)/(k-2)$.

(4) The sum of $H$ over the $k$ labels of $y$ is at most $2-\varepsilon$. (For $z=1$ let $H_0\le 1$ belong to the zero. Then the other labels have at most $H_0-\varepsilon$ together.)

(5) Let $A$ be a set of one-hub types with total weight $a$, and let $W_0$ be the weight of all hubless types. Then $W_0(a-(2-\varepsilon))\le 2\sum_{x\in A}q_xw_x$.

*Proof of (5).* Let $x\in A$ have its hub at the label $l$. A hubless type meets $x$ at $l$, or half to half at one of the $q$ labels where $x$ has a half. There the halves weigh at most 2. So the hubless types with the label $l$ weigh at least $W_0-2q$. Multiply by $w_x$ and add over $A$. The smaller side becomes $W_0a-2\sum_A qw$. The larger side is the sum, over the hubless types $y$, of $w_y$ times the weight of the types of $A$ with their hub at a label of $y$. By (4) it is at most $(2-\varepsilon)W_0$. ∎

**3.3. Pure types.** Two pure types with the hub in the same colour $c$ can meet only in $c$. So all of them have the same label there, called $l_c$. If there are such types, we call the *colour* $c$ pure. A pure type with hub in $c$ meets another type only at $l_c$ or at a hub of the other type. So every hubless type has the label $l_c$ in $c$, and a one-hub type with its hub in $c$ has it at $l_c$. In particular the one-hub types with hub in a pure colour $c$ weigh at most $H(l_c)\le 1$.

(6) Let $x,x'$ be one-hub types with hubs at different labels of the same colour $b$, and let $b$ be not pure. If $x$ and $x'$ meet half to half in a pure colour $c$, they do this at $l_c$.

*Proof of (6).* Otherwise neither of them has the label $l_c$ in $c$. Then a pure type with hub in $c$ meets both of them at their hubs. So it has two different labels in $b$, which is impossible. ∎

**3.4. The (1,1)-types with hub in one colour.** Let $b$ be a colour. The $(1,1)$-types with hub in $b$ weigh at most 2. If their hubs are at two or more labels, all of them have their half at one common label.

*Proof.* If all hubs are at one label, they weigh at most 1. Otherwise two of them with different hub labels meet half to half, so they have the same half label. A third one has a hub label different from that of one of the two, so it has the same half label too. The load there is at most 1, so they weigh at most 2. ∎

**3.5. One-hub types with hub in the same colour.** Let $S_1$ and $S_2$ be sets of one-hub types with hubs in one colour, at the label $l_1$ for $S_1$ and at $l_2\ne l_1$ for $S_2$. (One of them may be empty.) Choose any numbers $0\le r_x\le 1$ and let $a'_i$ be the sum of $r_xw_x$ over $S_i$. Then

(7) $\sum(m(x,y)-1)w_xw_y\ge 2a'_1a'_2+\sum_x(1-r_x^2)q_xw_x^2$,

where the first sum runs over all ordered pairs of $S_1\cup S_2$, also with $x=y$.

*Proof.* Let $h_x$ be the 0/1 vector of the labels where $x$ has a half. If $x$ and $y$ have the same hub label, then $m(x,y)-1=\langle h_x,h_y\rangle$, and for $x=y$ this is $q_x$. If they have different hub labels, they meet only half to half, and $m(x,y)-1=\langle h_x,h_y\rangle-1\ge 0$. All terms with $x\ne y$ are $\ge 0$, so multiplying them by $r_xr_y$ does not make the sum larger. Let $V_i$ be the sum of $r_xw_xh_x$ over $S_i$. So the sum is at least

$$\sum_x(1-r_x^2)q_xw_x^2+|V_1|^2+|V_2|^2+2\langle V_1,V_2\rangle-2a'_1a'_2\ge\sum_x(1-r_x^2)q_xw_x^2+4\langle V_1,V_2\rangle-2a'_1a'_2,$$

and $\langle V_1,V_2\rangle\ge a'_1a'_2$, because every type of $S_1$ has a common half label with every type of $S_2$. ∎

## 4. The case of 5 to 19 colours

Let $5\le k\le 19$. Suppose that $T>2k-\frac32$. So $\varepsilon>\frac12$ and $\varepsilon T>\frac12(2k-\frac32)=k-\frac34$. Let $\rho=0.3358$ and $\gamma=0.4142$. So $\frac74-\sqrt2\lt\rho$ and $\gamma\lt\sqrt2-1$.

**4.1. There is no hubless type.** Suppose that there is one. By 3.3 and (4) the pure types weigh together $P\le 2-\varepsilon\lt\frac32$, and for them $v\le w$, as $w\le 1$. We show that there are $u$ and $\beta$ with $0\lt\beta\lt\frac12$ and $v\le\beta w$ for all other types. Then $\varepsilon T\le P+\beta(T-P)$, so

$$(\tfrac12-\beta)(2k-\tfrac32)\lt(\varepsilon-\beta)T\le(1-\beta)P\lt\tfrac32(1-\beta).$$

*Six or more colours.* Take $u=\frac12$ and $\beta=\rho$. By (2):

- $(1,1)$: $v/w\le\frac74-\sqrt2\lt\rho$.
- $(1,q)$ with $2\le q\le 18$: $v/w\le\frac32+\frac q4-\sqrt{2q}\le 0$, because $(\frac32+\frac q4)^2\le 2q$ says $(q-2)(q-18)\le 0$.
- $p\ge 2$, $n=p+q\le 19$: $v/w\le 2+\frac n4-\frac{3p}4-\sqrt{2(n-1)}$. This is largest for $p=2$, where it is convex in $n$. For $n=2$ it is $1-\sqrt2$ and for $n=19$ it is $-\frac34$. So $v\le-\gamma w$.
- Hubless, $z=0$: $v/w=2+\frac k4-\frac1{2w}-(k-1)w$. By (3) $w\lt\frac32/(k-1)$, which is at most $\sqrt{1/(2(k-1))}$. Up to there $v/w$ increases with $w$. So $v/w\le 2+\frac k4-\frac{k-1}3-\frac32=\frac56-\frac k{12}\le\frac13\lt\rho$.
- Hubless, $z=1$: $w\lt\frac12/(k-2)\le\sqrt{1/(2(k-2))}$, so in the same way $v/w\le 2+\frac{k-1}4-(k-2)-\frac12\lt 0$.

Now $(\frac12-\rho)(2k-\frac32)\ge 0.1642\cdot 10.5>1.7$, but $\frac32(1-\rho)\lt 1$. This is a contradiction.

*Five colours.* Take $u=\frac7{10}$ and $\beta=\frac{23}{60}$. So $0.3833\lt\beta\lt 0.3834$.

- $(1,1)$: by (2) $v/w\le 2.05-2\sqrt{0.7}\lt 0.377\lt\beta$.
- $(1,q)$ with $2\le q\le 4$: by (2) $v/w\le 1.7+0.35q-2\sqrt{0.7q}\lt 0.04$.
- $p\ge 2$: the bound (2) is negative for all these pairs $(p,q)$ with $p+q\le 5$. It is largest for $(2,0)$, where it is $1.4-2\sqrt{0.7}\lt-0.27$.
- Hubless, $z=0$: $v/w=2+\frac74-\frac{0.7}w-4w$. By (3) $w\lt\frac38\lt\sqrt{0.7/4}$, and up to there this increases with $w$. So $v/w\le\frac{15}4-\frac{28}{15}-\frac32=\frac{23}{60}$.
- Hubless, $z=1$: $v/w=2+1.4-\frac{0.7}w-3w$ and $w\lt\frac16\lt\sqrt{0.7/3}$. So $v/w\le 3.4-4.2-0.5\lt 0$.

Now $(\frac12-\beta)\cdot 8.5=\frac{119}{120}$, but $\frac32(1-\beta)=\frac{37}{40}$. This is a contradiction. ∎

**4.2. Every type has a hub.** From now on $u=\frac12$, and the first three items of the list for six or more colours in 4.1 hold for every $k$ from 5 to 19. Let $m$ be the number of colours that are not pure. For a pure colour $c$ let $\sigma_c\le 1$ be the weight of the one-hub types with hub in $c$, and let $\delta\ge 0$ be the sum of $1-\sigma_c$ over the pure colours. Let $W_2$ be the weight of the types with $p\ge 2$, and $W_{11}$ the weight of the $(1,1)$-types with hub in a colour that is not pure. For the types counted in $\sigma_c$ we use $v\le w$. The other $(1,q)$-types with $q\ge 2$ have $v\le 0$. By (1)

(8) $k-\frac34\lt\varepsilon T\le(k-m-\delta)+\rho W_{11}-\gamma W_2$, and $W_{11}\le 2m$ by 3.4.

So $\delta+\gamma W_2\lt\frac34-(1-2\rho)m=0.75-0.3284m$. So $m\le 2$.

*No such colour,* $m=0$. Then $T=k-\delta+W_2$, so $W_2>k-\frac32\ge\frac72$. But $W_2\lt 0.75/\gamma\lt 2$.

*One such colour,* $m=1$. Now $\delta\lt 0.4216$ and $W_2\lt 0.4216/\gamma\lt 1.02$. Let $b$ be the colour that is not pure, and $Y$ the weight of the one-hub types with hub in $b$. Then $Y=T-(k-1-\delta)-W_2>k-\frac12-1.02>3.4$. The types with hub at one label of $b$ weigh at most 1. So the ordered pairs with different hub labels in $b$ weigh at least $Y^2-Y$. Each of them meets half to half in a pure colour $c$, and by (6) at $l_c$. There the halves weigh at most $2(1-H(l_c))\le 2(1-\sigma_c)$. So

$$Y^2-Y\le\sum_c 4(1-\sigma_c)^2\le 4\delta,$$

and $\delta>3.4\cdot 2.4/4>2$. This is a contradiction.

*Two such colours,* $m=2$. Now $\delta\lt 0.0932$. By (8) $W_{11}>\frac54/\rho>3.7$. Let $b$ and $d$ be the two colours that are not pure. By 3.4 the $(1,1)$-types with hub in $b$ weigh at most 2, and the same holds for $d$. So both classes weigh more than 1.7. The hubs at one label weigh at most 1, so each class has hubs at two or more labels, and by 3.4 each has one common half label.

If the common half label of one class is in a pure colour $c$, then it is $l_c$ by (6), and the class weighs at most $2(1-H(l_c))\le 2(1-\sigma_c)\le 2\delta\lt 0.2$. This is not so. So the class of $b$ has its common half label $L$ in $d$, and the class of $d$ has its common half label $K$ in $b$. Choose $x$ in the first class with its hub label different from $K$, and $y$ in the second class with its hub label different from $L$. Then $x$ and $y$ have different labels in $b$ and in $d$, and in all other colours both have the value 0. So they do not meet. This is a contradiction. ∎

## 5. The case of 20 or more colours

Let $k\ge 20$. Let $e=\frac12$ in the first part of Theorem 3, and $e=\frac12-\frac1{\sqrt k}$ for $k\ge 49$ in the second part. Suppose that $T>2k-2+e$. So $\varepsilon>e$. Put

$$u=\frac4k,\qquad f=2-e,\qquad \kappa=\frac f{k-1}.$$

So $f=\frac32$ in the first part, and $f=\frac32+\frac1{\sqrt k}\lt 1.65$ in the second. For a one-hub type write $t=uq=4q/k$. Let $A$ be the set of the one-hub types with $3q\le k-1$ (also the pure types). Let $a$ be the weight of $A$, $W_0$ the weight of the hubless types and $W'$ the weight of all other types. So $a+W_0+W'=T\le 2k$.

**5.1. The other types.** They have $v\le-gw$, with $g=0.98\sqrt u$ in the first part and $g=2\sqrt u-2u$ in the second part.

- *One hub,* $3q\ge k$. Then $\frac43\le t\lt 4$, and $v/w\le 1+u+\frac t2-2\sqrt t$ by (2). This decreases in $t$. So it is at most $u+\frac53-2\sqrt{4/3}\lt u-0.6427$.
- *Two or more hubs,* $p\ge 2$. With $n=p+q$, (2) says $v/w\le 2-p+\frac u2(n+p)-2\sqrt{u(n-1)}$. This decreases in $p$. For $p=2$ and $s=\sqrt{u(n-1)}$, where $\sqrt u\le s\lt 2$, it is $\frac{s^2}2-2s+\frac{3u}2$. This decreases in $s$, so it is at most $2u-2\sqrt u$.

In the first part $u\le\frac15$. There $0.6427-u\ge 0.98\sqrt u$, because this holds for $u=\frac15$ ($0.4427>0.4383$), the left side decreases and the right side increases in $u$. Also $2-2\sqrt u>1.1>0.98$, so $2\sqrt u-2u>0.98\sqrt u$. In the second part $u\le\frac4{49}$, and there $0.6427-u>0.56>0.41>2\sqrt u-2u$.

**5.2. Hubless types.** They have $v\le\kappa w$. For $q=k$ we have $v=4w-\frac4k-(k-1)w^2=w^2-k(w-\frac2k)^2\le w^2$, and $w\lt\kappa$ by (3). For $q=k-1$, (3) gives $w\lt(1-e)/(k-2)$, so

$$\frac vw\le 2+\frac{2(k-1)}k-\frac uw\lt 4-\frac{4(k-2)}{k(1-e)}.$$

This is negative, because $1-e\le 0.65$ and $k-2>0.65k$.

**5.3. The types of A.** In every colour the hubs of $A$ are at no more than two labels. To see this, let $x\in A$ have its hub at $l$, and let $n_l$ be the weight of all types with the label $l$. All types meet $x$: at $l$, or at one of its $q$ half labels, where types of weight at most 2 meet it, or at one of its $k-1-q$ zero labels, where types of weight at most 1 meet it. So $T\le n_l+2q+(k-1-q)$, that is, $n_l\ge k-1+\varepsilon-q$. Three such labels in one colour would give $T\ge 3(k-1+\varepsilon)-(k-1)=2k-2+3\varepsilon>T$.

Let the types of $A$ with hub in one colour have the weights $a_1,a_2\le 1$ at the two labels. (One or both may be 0.) Use (7) with $r_x=1/\sqrt{1+t_x}$. Its terms with $x=y$ are the terms $qw^2$ of $v(x)$. As $a'_i\le a_i\le 1$, we have $a_1a_2-a'_1a'_2\le\sum(1-r_x)w_x$. So in (1) these types and the pairs among them give at most

$$a_1+a_2-2a_1a_2+\sum_x\left[2(1-r)w+u(w+\tfrac{wq}2-1)-(1-r^2)qw^2\right].$$

By the inequality between the two means $u+(1-r^2)qw^2\ge 2w\sqrt{t(1-r^2)}=2wt/\sqrt{1+t}$. So the bracket is at most $w(u-c(t))$ with $c(t)=2\sqrt{1+t}-2-\frac t2$. This function is concave, $c(0)=0$ and $c(\frac43)>0.388$. So $c(t)\ge 0.291t$ for $0\le t\le\frac43$. Also $a_1+a_2-2a_1a_2\le\min(a_1+a_2,2-a_1-a_2)$, because $(1-a_1)(1-a_2)\ge 0$. Add this over all colours: $A$ gives at most

$$\min(a,2k-a)+ua-0.291u\sum_{x\in A}q_xw_x.$$

If $a\ge f$, then (5) gives $\sum_A qw\ge\frac12W_0(a-f)$, because $2-\varepsilon\lt f$. And $0.291\cdot\frac4k\cdot\frac12>\frac{0.58}k$.

**5.4. The sum.** All pairs that were not used in 5.3 are dropped in (1). So $\varepsilon T\le F$ with

$$F=\min(a,2k-a)+\frac{4a}k+\kappa W_0-g(T-a-W_0)-\frac{0.58}kW_0\max(a-f,0).$$

For fixed $a$ and $T$ this is linear in $W_0$, and $0\le W_0\le T-a$. So $F\le\max(F_0,F_1)$ with the values $F_0$ for $W_0=0$ and $F_1$ for $W_0=T-a$.

*The value* $F_0$. As $T>2k-2+e=2k-f$, we have $F_0\le\min(a,2k-a)+\frac{4a}k-g(2k-f-a)$. This increases for $a\lt k$ and decreases for $a>k$, as $u+g\lt 1$. So

(9) $F_0\le k+4-g(k-f)$.

*The value* $F_1$. Here $2k-f-a\lt W_0\le 2k-a$.

- If $a\le f$, then $F_1\le f+\frac{4f}k+\frac{2kf}{k-1}\lt 6$.
- If $a\ge 2k-f$, then $F_1\le f+8+f\kappa\lt 10$.
- If $f\le a\le 2k-f$, then $F_1\le\min(a,2k-a)+\frac{4a}k+\kappa(2k-a)-\frac{0.58}k(2k-f-a)(a-f)$. This is convex on $[f,k]$ and on $[k,2k-f]$. So it is at most the largest of its values at $f$, $k$ and $2k-f$. At $f$ and $2k-f$ it is less than 10, as before. At $a=k$ it is at most $k+4+\frac{kf}{k-1}-0.58(k-2f)$, because $(k-f)^2/k\ge k-2f$.

So

(10) $F_1\lt 10$ or $F_1\le k+4+\frac{kf}{k-1}-0.58(k-2f)$.

**5.5. The end of the first part.** Here $\varepsilon T>\frac12(2k-\frac32)=k-\frac34\ge 19.25$. In (9) $g(k-f)=1.96(k-\frac32)/\sqrt k$ increases with $k$ and is more than 8.1 for $k=20$. So $F_0\lt k-4$. In (10) $\frac{kf}{k-1}\lt 1.58$ and $0.58(k-3)\ge 9.86$, so $F_1\lt 10$ or $F_1\lt k-4$. So $F\lt\varepsilon T$, a contradiction. ∎

**5.6. The end of the second part.** Let $r=\sqrt k\ge 7$. Then

$$\varepsilon T>\left(\frac12-\frac1r\right)\left(2k-\frac32-\frac1r\right)=k-2r-\frac34+\frac1r+\frac1k.$$

- By (9) with $g=\frac4r-\frac8k$ and $f\lt 1.65$, $F_0\lt k+12-4r+\frac{6.6}r-\frac{13.2}k$. This is smaller than the lower bound for $\varepsilon T$, because the difference $2r-12.75-\frac{5.6}r+\frac{14.2}k$ is more than 0.7 for $r=7$ and increases with $r$.
- We have $10\lt k-2r-\frac34$, because the right side increases with $r$ and is 34.25 for $r=7$.
- In (10) $\frac{kf}{k-1}\lt 1.69$, so the second bound is less than $0.42k+7.7$. And $0.58k-2r-8.45$ is more than 5.9 for $r=7$ and increases with $r$.

So $F\lt\varepsilon T$, a contradiction. This proves Theorem 3. ∎

## 6. The program

    python3 code/cycles_five_or_more_colours_2.py             all checks, about ten seconds
    python3 code/cycles_five_or_more_colours_2.py --faults    every planted fault must be noticed

The program uses fractions only and replaces every square root by a rational bound on the safe side. It ends with exit code 0 if all checks pass.

- *Part 1 belongs to the proof.* It is the arithmetic of Section 4 for each $k$ from 5 to 19 and all pairs $(p,q)$, and the final inequalities of Section 5. These are written as polynomials in $k$, or in $r=\sqrt k$. The program puts $k=20+t$, or $r=7+t$, and finds that all coefficients are $\ge 0$ and the constant one is positive. So they hold for all $k\ge 20$ and for all $k\ge 49$, not only for the values in a table.
- *Not checked by the program:* the steps about types and labels, the reasons for convexity and for monotonicity in $w,p,q,t,a$ and $W_0$, and the reduction in Section 2. They are in the text and have to be read.
- *Part 2 is a test and not a part of the proof.* It builds random sets of types for 3 to 24 colours, computes exact vertex weights, and tests 3.1 to 3.5, (8), the pair count and the crossed classes of 4.2, and the bounds of 5.3 and 5.4. Legal sets with $T>2k-2$ exist for all large $k$, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md). So the program also takes sets in which some pairs do not meet. There $T$ can be larger, and the inequalities get a correction term for these pairs.
- *Planted faults.* Ten changes, seven in Part 1 and three in Part 2, must all be noticed.
