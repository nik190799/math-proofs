# Long even cycles in five or more colours: at most (2k-1.52)n+o(n), and (2k-7/4+7.5/k)n+o(n)

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

$R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph $K_N$ with $k$ colours contains a cycle with $2n$ edges, all of one colour. Here $k$ is fixed and $n$ is large.

**Theorem 1.** For every fixed $k\ge 5$ we have $R_k(C_{2n})\le(2k-1.52)n+o(n)$.

**Theorem 2.** For every fixed $k\ge 24$ we have $R_k(C_{2n})\le(2k-\frac74+\frac{7.5}k)n+o(n)$.

The factor $2k-1$, for $k\ge4$, is due to C. Knierim and P. Su (Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26). The lower bound $R_k(C_{2n})\ge2(k-1)(n-1)+2$, with the factor $2k-2$, is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi (New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22, 2006).

The page [proof-cycles-five-or-more-colours-2.md](proof-cycles-five-or-more-colours-2.md), below called *the earlier page*, has the factor $2k-\frac32$ for $k\ge5$ and $2k-\frac32-\frac1{\sqrt k}$ for $k\ge49$. The table compares the factors, rounded up to four decimals.

| $k$ | Theorem 1 | Theorem 2 | earlier page | lower bound $2k-2$ |
|---|---|---|---|---|
| 5 | 8.48 | | 8.5 | 8 |
| 6 | 10.48 | | 10.5 | 10 |
| 24 | 46.48 | 46.5625 | 46.5 | 46 |
| 33 | 64.48 | 64.4773 | 64.5 | 64 |
| 48 | 94.48 | 94.4063 | 94.5 | 94 |
| 49 | 96.48 | 96.4031 | 96.3572 | 96 |
| 61 | 120.48 | 120.3730 | 120.3720 | 120 |
| 62 | 122.48 | 122.3710 | 122.3730 | 122 |
| 100 | 198.48 | 198.3250 | 198.4 | 198 |
| 1000 | 1998.48 | 1998.2575 | 1998.4684 | 1998 |

- For $5\le k\le48$ this page is better than the earlier page. For $k=5$ the page [proof-cycles-five-colours-2.md](proof-cycles-five-colours-2.md) has the still better factor 8.1, by computer.
- For $49\le k\le61$ the earlier page is better.
- For every $k\ge62$ Theorem 2 is better than the earlier page, because $\frac{7.5}k+\frac1{\sqrt k}\lt\frac14$ there.
- Theorem 2 is better than Theorem 1 from $k=33$ on. For $k\ge90$ its factor is at most $2k-\frac53$.

The definitions of type, label, hub, half, zero, meet, legal, load, allowed weights and $M(k)$ and the reduction are those of Section 2 of the earlier page. By that reduction, a bound $M(k)\le B$ gives $R_k(C_{2n})\le Bn+o(n)$. So it is enough to prove

**Theorem 3.** $M(k)\le 2k-2+\frac14+\frac{7.5}k$ for every $k\ge24$, and $M(k)\le2k-2+0.48$ for every $k\ge5$.

The first part is by hand (Sections 2 to 6). The second part follows from it by hand for $k\ge33$ (Section 7). For $5\le k\le32$ it uses five inequalities, proved by hand, and a table of multipliers which the program [code/cycles_five_or_more_colours_3.py](code/cycles_five_or_more_colours_3.py) checks with fractions (Section 8).

**What we do not claim.** We do not have the asymptotic value for any $k\ge5$. Nothing is claimed for $k\le4$; the second bound of Theorem 3 is false for $k=2$, where $M(2)\ge3$. (Take a type of weight 2 with a half in the first colour and a zero in the second one, and a type of weight 1 with a hub at the label of this zero and a zero at another label of the first colour.) There is no explicit $n$ and no estimate of the error term, because the reduction uses the regularity lemma.

## 2. Notation and tools

As on the earlier page we fix a legal set, take a vertex $w$ with $T=\sum w_x$ as large as possible, and delete the types of weight 0. A type $x$ has $p$ hubs, $q$ halves and weight $w$. At a label $H,Q,I$ are the weights of the types with a hub, a half, a zero there, so $H+\frac Q2\le1$. The number of colours in which $x,y$ meet is $m(x,y)$, and $m(x,x)=p+q$. Put $T=2k-2+\varepsilon$ and $f=2-\varepsilon$. We always assume $\varepsilon>0$. Put

$$e(x,y)=m(x,y)-1\ge0 .$$

For $x=y$ this is $p+q-1$. In this page sums over pairs run over ordered pairs *and contain the pairs* $x=y$.

**2.1. The main inequality.** For every $u\ge0$

(1) $\varepsilon T\le\sum_x\left[(2-p)w+u((p+\frac q2)w-1)\right]-\sum_{x,y}w_xw_ye(x,y)-\sum_{\text{labels}}H(1-H)$.

*Proof.* This is 3.1 of the earlier page with one term kept. There the pairs that meet at a label weigh $2(H+Q+I)-D$ with $D\ge H(2-H)=H+H(1-H)$. The sum of $H$ over all labels is $\sum pw$. So $T^2+\sum w_xw_ye\le2kT-\sum pw-\sum H(1-H)$, and $T^2-2kT=-(2-\varepsilon)T$. The term with $u$ is $\ge0$ by (V) of the earlier page. ∎

In particular $T\le2k$, so $\varepsilon\le2$.

**2.2. Hubless types.** We use (3), (4), (5) of the earlier page, which need only $\varepsilon>0$. A hubless type has at most one zero. If it has none, then $(k-1)w\le f$. If it has one, then $(k-2)w\le1-\varepsilon$. If $A$ is a set of one-hub types of total weight $a$, and $W_0$ is the weight of all hubless types, then

(2) $\sum_{x\in A}q_xw_x\ge\frac12W_0(a-f)$.

**2.3. Two hub labels.** Let $A$ be the set of the one-hub types with $3q\le k-1$. In every colour the hubs of $A$ are at no more than two labels. (This is shown at the start of 5.3 of the earlier page and needs only $\varepsilon>0$: if $x\in A$ has its hub at $l$, the types with the label $l$ weigh at least $k-1+\varepsilon-q$, and three such labels in one colour would give $T\ge3(k-1+\varepsilon)-(k-1)>T$.)

**2.4. Types with two or more hubs.**

**Lemma.** Let $U$ be a finite non-empty set of types with at least two hubs each, any two of which meet. Let $r$ be the number of labels at which some type of $U$ has a hub. Then for all numbers $w_x\ge0$

(3) $\displaystyle\sum_{x,y\in U}w_xw_ye(x,y)\ge\frac1r\Big(\sum_{x\in U}w_x\Big)^2$.

*Proof.* The matrix $e$ is symmetric with entries $\ge0$, and its diagonal entries are $p+q-1\ge1$. Let $\mu>0$ be the least value of $\sum w_xw_ye(x,y)$ over all $w\ge0$ with sum 1, let $w$ be a point where it is taken, $S$ the set of the $x$ with $w_x>0$, and $\sigma=w/\mu$ on $S$. At a minimum the derivatives in the directions of $S$ are equal, so $\sum_{y\in S}e(x,y)\sigma_y=1$ for $x\in S$, and $\sum_S\sigma=1/\mu$.

Let $B$ be the matrix on $S$ with entries $\sqrt{\sigma_x\sigma_y}\,e(x,y)$. The vector $(\sqrt{\sigma_x})$ is positive and $B$ maps it to itself. A symmetric matrix with entries $\ge0$ and a positive eigenvector has the eigenvalue of this vector as its largest one. So all eigenvalues of $B$ are at most 1.

For a label $l$ let $h_l,g_l,i_l$ be the 0/1 vectors on $S$ of the types with a hub, a half, a zero at $l$. Then

$$m(x,y)=\sum_l\left[h_l(x)h_l(y)+h_l(x)(g_l+i_l)(y)+(g_l+i_l)(x)h_l(y)+g_l(x)g_l(y)\right].$$

If a vector $z$ is orthogonal to all $h_l$, then $\sum z_xz_ye(x,y)=\sum_l\langle g_l,z\rangle^2-(\sum z_x)^2\le\sum_l\langle g_l,z\rangle^2$. At most $r$ of the $h_l$ are not 0. So there is an orthogonal projection $P$, with $1-P$ of rank at most $r$, such that on the image of $P$ the form of $B$ is at most the form of the matrix $B'$ with entries $\sqrt{\sigma_x\sigma_y}\sum_lg_l(x)g_l(y)$. $B'$ is positive semidefinite with trace $\sum\sigma_xq_x$. So

$$\sum_S\sigma(p+q-1)=\mathrm{tr}B=\mathrm{tr}PB+\mathrm{tr}(1-P)B\le\sum_S\sigma q+r .$$

As $p\ge2$, we get $1/\mu=\sum_S\sigma\le\sum_S\sigma(p-1)\le r$. ∎

## 3. Five classes

Let $k\ge24$. We show $\varepsilon\le\frac14+\frac{7.5}k$. So assume $\varepsilon>\frac14$, that is $f\lt\frac74$. Put

$$u=\frac{21}{4k}\lt\frac14,\qquad t=uq .$$

| class | types | weight |
|---|---|---|
| $Z$ | $p=0$ | $W_0$ |
| $A$ | $p=1$, $3q\le k-1$, so $0\le t\lt\frac74$ | $a$ |
| $R$ | $p=1$, $3q\ge k$, so $\frac74\le t\lt\frac{21}4$ | |
| $L$ | $p\ge2$, $w(p+q-1)\le2$ | $W_2$ |
| $K$ | $p\ge2$, $w(p+q-1)>2$ | |

From the sum over pairs in (1) we keep only these parts, which have no pair in common: the pairs $x=y$ for the types of $Z$, $R$, $K$; the pairs of types of $A$ with hubs in the same colour; all pairs of types of $L$. All other terms are $\ge0$ and are dropped.

At a label let $\alpha,g,r$ be the weights of the types of $A$, of $L$, and of $R$ and $K$ together, which have a hub there. So $H=\alpha+g+r\le1$.

## 4. The contribution of each class

"Contribution" means the terms of the first sum in (1) and the kept pairs of the class, but for $L$ without the pairs.

**4.1. Z contributes at most 0.** If there is no zero, put $y=kw$. The contribution divided by $w$ is

$$2+\frac{21}8-\frac{21}{4y}-\frac{k-1}ky .$$

It increases in $y$ as long as $y^2\le\frac{21}4\cdot\frac k{k-1}$. By 2.2 $y\le\frac{fk}{k-1}$, and $f^2\lt\frac{49}{16}\lt\frac{21}4\cdot\frac{k-1}k$, so $y$ is in this range. So it is at most $\frac{37}8-\left(\frac{21}4\cdot\frac{k-1}{kf}+f\right)$. The bracket decreases in $f$ for $f\le\frac74$, and increases in $k$. For $f=\frac74$, $k=24$ it is $\frac{23}8+\frac74=\frac{37}8$. If there is one zero, then $w\le\frac{1-\varepsilon}{k-2}$ with $1-\varepsilon\lt\frac34$, and the contribution divided by $w$ is at most $\frac{37}8-\frac uw\le\frac{37}8-7\cdot\frac{k-2}k\lt0$, because $7\cdot\frac{22}{24}>6$.

**4.2. R contributes at most $(u-0.77)w$ for each type.** The contribution divided by $w$ is $1+u+\frac t2-\frac uw-qw\le1+u+\frac t2-2\sqrt t$. This is convex in $\sqrt t$. At $t=\frac74$ and at $t=\frac{21}4$ it is less than $u-0.77$.

**4.3. L contributes, without its pairs, at most $\frac{3u}2w-(1-\frac u2)(p-2)w$ for each type.** Indeed

$$(2-p)w+u\left((p+\tfrac q2)w-1\right)=-(p-2)\left(1-\tfrac u2\right)w+u\left(\tfrac{w(p+q-1)}2-1\right)+\tfrac{3u}2w,$$

and the middle term is $\le0$.

**4.4. K contributes at most $\left(\frac{3u}2-1.95-(1-\frac u2)(p-2)\right)w$ for each type.** Put $y=w(p+q-1)>2$. By the same identity the contribution divided by $w$ is

$$-(p-2)\left(1-\tfrac u2\right)+\tfrac{3u}2+u(p+q-1)\left(\tfrac12-\tfrac1y\right)-y .$$

As $u(p+q-1)\lt\frac{21}4$ and $y>2$, the last two terms are at most $\frac{21}8-\frac{21}{4y}-y\le\frac{21}8-2\sqrt{21/4}\lt-1.95$.

**4.5. A contributes at most**

(4) $\displaystyle \sum_{\text{colours}}\left[1-(1-a_1-a_2)^2\right]-\sum_{\text{labels}}\alpha(1-\alpha)+ua-\frac{0.66}kW_0\max(a-f,0),$

where $a_1,a_2$ are the weights of the hubs of $A$ in the colour: by 2.3 these hubs are at two labels at most, and $a_1,a_2$ are the values of $\alpha$ there. So $0\le a_1,a_2\le1$, and one or both may be 0.

*Proof.* Take one colour. By (7) of the earlier page with $r_x=1/\sqrt{1+t_x}$, the pairs weigh at least $2a_1'a_2'+\sum(1-r^2)qw^2$, where $a_i'\le a_i$ are the sums of $r_xw_x$. As $a_1a_2-a_1'a_2'\le\sum(1-r)w$, these types contribute at most

$$a_1+a_2-2a_1a_2+\sum_x\left[2(1-r)w+u(w+\tfrac{qw}2-1)-(1-r^2)qw^2\right].$$

Here $u+(1-r^2)qw^2\ge2w\sqrt{t(1-r^2)}=\frac{2wt}{\sqrt{1+t}}$. So the bracket is at most $w(u-c(t))$ with $c(t)=2\sqrt{1+t}-2-\frac t2$. This function is concave, $c(0)=0$ and $c(\frac74)\ge0.252\cdot\frac74$. So $c(t)\ge0.252t$ for $0\le t\le\frac74$. Also

$$a_1+a_2-2a_1a_2=1-a_1(1-a_1)-a_2(1-a_2)-(1-a_1-a_2)^2 .$$

Add this over all $k$ colours. Last, $0.252\sum_Awt=0.252\,u\sum_Awq$, where by (2) $\sum_Awq\ge\frac12W_0(a-f)$, and $0.252\cdot\frac{21}4\cdot\frac12>0.66$. ∎

## 5. The types with two or more hubs are paid for

For $0\le\alpha\le1$ put

$$\psi(\alpha)=\alpha(\tfrac34-\alpha)\ \text{ if }\alpha\le\tfrac34,\qquad \psi(\alpha)=(1-\alpha)(\alpha-\tfrac34)\ \text{ if }\alpha\ge\tfrac34 .$$

So $\psi\ge0$ and $\psi(0)=0$.

(5) $\displaystyle\sum_{\text{labels}}\alpha(1-\alpha)+\sum_{\text{labels}}H(1-H)+\sum_{x,y\in L}w_xw_ye(x,y)+\frac14\sum_{R,K}pw+\frac14\sum_L(p-2)w\ \ge\ \frac{W_2}2+\sum_{\text{labels}}\psi(\alpha) .$

*Proof.* Let $G$ be the set of the labels with $g\ge\frac14$. Let $X$ be the weight of the types of $L$ which have all their hubs at labels of $G$. Then $X\ge W_2-\sum_{l\notin G}g_l$. By (3) the pairs of these types weigh at least $X^2/|G|\ge X-\frac14|G|$. (If $G$ is empty, then $X=0$.)

Also $\sum g=\sum_Lpw=2W_2+\sum_L(p-2)w$. So $\frac{W_2}2=\frac14\sum g-\frac14\sum_L(p-2)w$. The sum of $r$ over all labels is $\sum_{R,K}pw$. So the left side of (5) minus $\frac{W_2}2$ is at least the sum over all labels of

$$\Psi=\alpha(1-\alpha)+\frac r4+H(1-H)+\frac g4-\min(g,\tfrac14),\qquad H=\alpha+g+r\le1 .$$

We show $\Psi\ge\psi(\alpha)$. Fix $\alpha$. The pairs $(g,r)$ with $g,r\ge0$ and $g+r\le1-\alpha$ form a triangle. If $\alpha\lt\frac34$, the line $g=\frac14$ cuts it into two convex parts; otherwise $g\le\frac14$ in the whole triangle. On each part $\Psi$ is concave, so it is enough to look at the corners.

| corner $(g,r)$ | $\Psi$ for $\alpha\le\frac34$ | $\Psi$ for $\alpha\ge\frac34$ |
|---|---|---|
| $(0,0)$ | $2\alpha(1-\alpha)$ | $2\alpha(1-\alpha)$ |
| $(0,1-\alpha)$ | $(1-\alpha)(\alpha+\frac14)=\psi(\alpha)+\frac14$ | $(1-\alpha)(\alpha+\frac14)$ |
| $(1-\alpha,0)$ | $\alpha(\frac34-\alpha)$ | $(1-\alpha)(\alpha-\frac34)$ |
| $(\frac14,0)$ | $2\alpha(\frac34-\alpha)$ | |
| $(\frac14,\frac34-\alpha)$ | $\alpha(\frac34-\alpha)$ | |

All these values are at least $\psi(\alpha)$. ∎

## 6. The sum

Add 4.1 to 4.5, the terms $-H(1-H)$ and the pairs of $L$, and use (5). After this each type of $R$ has a factor of at most $u-0.77+\frac14\le\frac{3u}2-\frac12$. Each type of $K$ has at most $\frac{3u}2-1.95+\frac12\le\frac{3u}2-\frac12$, because $\frac p4=\frac12+\frac{p-2}4$ and $\frac14\le1-\frac u2$. Each type of $L$ has at most $\frac{3u}2-\frac12$ for the same reason. These three classes weigh $T-a-W_0$. So

$$\varepsilon T\le\sum_{\text{colours}}\left[1-(1-a_1-a_2)^2-\psi(a_1)-\psi(a_2)\right]+ua+\frac{3u}2(T-a)-\frac12(T-a-W_0)-\frac{0.66}kW_0\max(a-f,0).$$

Here $ua+\frac{3u}2(T-a)=\frac{3u}2T-\frac{ua}2\le\frac{63}4-\frac{ua}2$, because $T\le2k$. For fixed $T$ and fixed numbers $a_1,a_2$ in all colours the right side is linear in $W_0$, and $0\le W_0\le T-a$. So it is at most the larger one of its values at the two ends.

*The end* $W_0=0$. As $T=2k-f$ and $a$ is the sum of all $a_1+a_2$, the value is at most

$$\frac{63}4+\frac f2+\sum_{\text{colours}}\Phi(a_1,a_2),\qquad \Phi(a_1,a_2)=\frac{(1-u)(a_1+a_2)}2-(1-a_1-a_2)^2-\psi(a_1)-\psi(a_2) .$$

The function $\psi(\alpha)+\alpha^2$ is $\frac34\alpha$ for $\alpha\le\frac34$ and $\frac74\alpha-\frac34$ for $\alpha\ge\frac34$. So on each of the four rectangles into which the lines $a_1=\frac34$ and $a_2=\frac34$ cut the unit square, the squares cancel, and $\Phi$ is a linear function of $a_1$ for fixed $a_2$ and of $a_2$ for fixed $a_1$. Such a function takes its maximum over a rectangle at a corner. The values at the corners are, up to the order of $a_1,a_2$:

| $(a_1,a_2)$ | $(0,0)$ | $(\frac34,0)$ | $(1,0)$ | $(\frac34,\frac34)$ | $(1,\frac34)$ | $(1,1)$ |
|---|---|---|---|---|---|---|
| $\Phi$ | $-1$ | $\frac5{16}-\frac{3u}8$ | $\frac12-\frac u2$ | $\frac12-\frac{3u}4$ | $\frac5{16}-\frac{7u}8$ | $-u$ |

As $0\lt u\lt\frac14$, all are at most $\frac12-\frac u2$. So the value is at most $\frac{63}4+\frac78+\frac k2-\frac{21}8=\frac k2+14$.

*The end* $W_0=T-a$. We use only $\psi\ge0$. The sum of $(1-a_1-a_2)^2$ over the colours is at least $\frac{(k-a)^2}k$ by the Cauchy-Schwarz inequality, and $k-\frac{(k-a)^2}k=\frac{a(2k-a)}k$. So the value is at most

$$\frac{a(2k-a)}k-\frac{0.66}k(T-a)\max(a-f,0)-\frac{ua}2+\frac{63}4 .$$

If $a\lt f$, this is at most $2f+\frac{63}4\lt19.25\lt\frac k2+14$. If $a\ge f$, then

$$(T-a)(a-f)=(2k-f-a)(a-f)=a(2k-a)-2kf+f^2,$$

so the value is at most $\frac{0.34}ka(2k-a)-\frac{21a}{8k}+1.32f+\frac{63}4$. With $a=k+d$ the first two terms are

$$0.34k-\frac{21}8-\frac{0.34d^2+\frac{21}8d}k\le0.34k-\frac{21}8+\frac{(21/8)^2}{1.36k}\lt0.34k-2.4 .$$

As $1.32f\lt2.31$, the value is less than $0.34k+15.66$, and for $k\ge24$ this is less than $\frac k2+14$.

So in all cases

(6) $\varepsilon(2k-2+\varepsilon)\le\frac k2+14$.

As $2\varepsilon-\varepsilon^2\le1$, this gives $2k\varepsilon\le\frac k2+15$, and $\varepsilon\le\frac14+\frac{7.5}k$. This proves the first part of Theorem 3. ∎

## 7. 33 or more colours

Let $k\ge33$ and suppose that $\varepsilon\ge0.48$. Then (6) holds, and its left side is at least $0.96k-0.7296$. But $0.46k>14.7296$ for $k=33$, and so for all larger $k$. This is a contradiction. ∎

## 8. 5 to 32 colours

Let $5\le k\le32$ and suppose that $T>2k-2+E$ with $E=0.48$. So $\varepsilon>E$. A type is *pure* if it has one hub and else only zeros. By 3.3 of the earlier page the pure types with hub in a colour $c$ have the same label $l_c$ there; if there are such types, the colour $c$ is called pure; every hubless type has the label $l_c$, and every one-hub type with hub in $c$ has it at $l_c$.

Let $j$ be the number of pure colours and $m=k-j$. For a pure colour $c$ let $\sigma_c\le1$ be the weight of the one-hub types with hub in $c$. Then the halves at $l_c$ weigh at most $2(1-\sigma_c)$. Let $\sigma=\sum\sigma_c$. For $q\ge1$ let $Y_q$ be the weight of the $(1,q)$-types with hub in a colour that is not pure, and $Y=\sum Y_q$.

**8.1. Five inequalities.**

(a) $\sigma\le j$.

(b) $2\sigma+(j-1)W_0\le2j$ if $j\ge1$.

(c) $2\sigma+Y_1\le2j+\max(2m-2,1)$ if $m\ge1$.

(d) $4\sigma+\sum_q\left(\frac{2t}m-1-2\min(q,m-1)\right)Y_q\le4j+\frac{t^2}m$ for every $t\ge0$, if $1\le j\lt k$.

(h) $\sigma\le2-E$ if there is a hubless type.

*Proof of (a), (b), (h).* (a) is clear. A hubless type has at most one zero, so it has a half at $j-1$ or more of the labels $l_c$. There the halves weigh together at most $2(j-\sigma)$. This is (b). For (h): a hubless type has all the labels $l_c$, and by (4) of the earlier page the hubs at its labels weigh at most $2-\varepsilon$.

*Proof of (c).* We look at the $(1,1)$-types with hub in a colour that is not pure. Call such a colour *multiple* if these hubs are at two or more labels of it. By 3.4 of the earlier page the $(1,1)$-types with hub in a multiple colour $b$ then have one common half label $L$, in a colour $d\ne b$. We say that $b$ points to $d$.

If $d$ is pure, then $L=l_d$ by (6) of the earlier page, because two of these types have their hubs at different labels of $b$ and meet half to half at $L$. So all $(1,1)$-types of all multiple colours that point to $d$ weigh together at most $2(1-\sigma_d)$. For all pure $d$ together this is at most $2(j-\sigma)$.

If $d$ is not pure, then every $(1,1)$-type $y$ with hub in $d$ has its hub at $L$. Otherwise $y$ could meet a $(1,1)$-type $x$ with hub in $b$ only at the hub of $x$, so $y$ would have the label of this hub in $b$; but there are two such labels. So $d$ is not multiple. Let $r\ge1$ be the number of the multiple colours which point to $d$, and call these $r+1$ colours a group. If there is no $(1,1)$-type with hub in $d$, then the $(1,1)$-types of the group weigh at most $2r$ by 3.4 of the earlier page. If there are such types, of weight $\beta$, then for all $r$ colours the common half label is the same $L$. By the load at $L$ the other types of the group weigh at most $2(1-\beta)$. So the group weighs at most $2-\beta\le2r$.

Different groups have no colour in common. A colour that is not pure, not in a group and not multiple gives at most 1. So if there are groups, then all $(1,1)$-types weigh at most $2(j-\sigma)+2m-2$, because a group of $r+1$ colours gives at most $2(r+1)-2$ and every other colour at most 2. If there is no group, they weigh at most $2(j-\sigma)+m$, and $m\le\max(2m-2,1)$. ∎

*Proof of (d).* Take the ordered pairs of one-hub types with hubs at different labels of the same colour, where this colour is not pure. The hubs at one label weigh at most 1. So these pairs weigh at least $\frac{Y^2}m-Y$. Each pair meets half to half. If this is in a pure colour $c$, it is at $l_c$ by (6) of the earlier page. These pairs weigh at most $4(1-\sigma_c)^2\le4(1-\sigma_c)$, together at most $4(j-\sigma)$. If it is in a colour that is not pure, at a label where the halves of our types weigh $Q'\le2$, the pairs weigh at most $Q'^2\le2Q'$. The sum of all these $Q'$ is at most $\sum_q\min(q,m-1)Y_q$, because the hub is in one of the $m$ colours. So

$$\frac{Y^2}m-Y\le4(j-\sigma)+2\sum_q\min(q,m-1)Y_q .$$

Now use $Y^2\ge2tY-t^2$. ∎

**8.2. The multipliers.** By (1), without the pairs $x\ne y$ and without $H(1-H)$, for every $u>0$

$$\varepsilon T\le\sum_xw\,\rho(p,q,w),\qquad \rho(p,q,w)=2-p+u\left(p+\tfrac q2\right)-\frac uw-(p+q-1)w .$$

For every $k$, every $j$ from 0 to $k$, and both cases "there is a hubless type" and "there is none", the program has a number $u$, multipliers $\ge0$ for some of the inequalities (a), (b), (c), (d), (h), and a number $\mu$. (In (d) it uses values $t$ with $2t$ an integer.) For a type $x$ let $C_x$ be the sum of the multipliers times the coefficients which $w_x$ has on the left sides. Let $S$ be the sum of the multipliers times the right sides. The program checks with fractions:

1. $\rho(p,q,w)\le C_x+\mu$ for all possible types: one hub in a pure colour, $0\le q\le k-1$; one hub in another colour, $1\le q\le k-1$; two or more hubs, $p+q\le k$; in each case for all $0\lt w\le1$; and hubless with $q=k$, $w\le\frac{2-E}{k-1}$, or $q=k-1$, $w\le\frac{1-E}{k-2}$.
2. $S+\mu T_0\lt ET_0$ for $T_0=2k-2+E$, and $\mu\lt T_0+E$.

By 1 we get $\varepsilon T\le\sum w_x(C_x+\mu)\le S+\mu T$. But $(T-2k+2)T-\mu T-S$ is positive for $T=T_0$ by 2, and its derivative $2T-2k+2-\mu$ is positive for $T\ge T_0$. This is a contradiction. So $M(k)\le2k-2+E$. ∎

For item 1 the program uses that $\frac uw+(p+q-1)w$ is at least $2\sqrt{u(p+q-1)}$, and that up to $w=\sqrt{u/(p+q-1)}$ it decreases in $w$. Both are compared without roots.

## 9. The program

    python3 code/cycles_five_or_more_colours_3.py             all checks, about two seconds
    python3 code/cycles_five_or_more_colours_3.py --faults    every planted fault must be noticed

It uses only integers and fractions and needs no other package. Part 1 checks the numbers and the two tables of corner values in Sections 4 to 7 at the smallest $k$, and the text says why larger $k$ are better. Part 2 checks the 1092 cases of Section 8 for $5\le k\le32$. This part is needed for the proof. The table of multipliers is in the file, and every entry is checked.

**What is checked, and what is quoted.**

- The program does not check the steps about types and labels, the Lemma in 2.4, the inequalities (a), (b), (c), (d), (h), or the concavity and monotonicity. They are proved in the text and have to be read.
- Quoted from the earlier page, with proofs there: the definitions, the bound (V), the statements 3.1 to 3.5 with (3) to (7), the first step of 5.3, and the reduction in Section 2.
- The reduction rests on Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), which uses the regularity lemma and further statements named there. If one of these pages has an error in the parts used here, then this page has it too.
- The results of Knierim and Su and of Sun, Yang, Xu and Li, and the factor 8.1 for five colours, are named only for comparison. The proof does not use them.
