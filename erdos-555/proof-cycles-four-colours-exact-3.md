# Long even cycles in four colours, third page: the points near the two structures

Worked out with the help of an AI assistant. No human expert has read this proof.

This page belongs to [Long even cycles in four colours: the exact value for large n](proof-cycles-four-colours-exact.md), called the first page here. It contains Sections 5, 6 and 7 and proves Theorem 4. Everything on this page is by hand. We use from the first page the definition of the plane and of the paired stars $S$ with the weights $w_x$, the colour $c(x,y)$ in which two cards of $S$ meet, and Theorem 3. The plane has nine cards of weight 2/3, the paired stars have six cards $A_i^e$ of weight 1.

## 5. Cleaning, and cycles of one exact length

On this page $\eta=\frac1{1000}$, $\delta_0=\eta^2/3$, and $n$ is large. Let a colouring of $K_N$ without a $C_{2n}$ of one colour be given, $6n-4\le N\le 6n$, with a deck $S$ and the sets $V_x$, $x\in S$, as in Theorem 3 for $\delta=\delta_0$.

**Cleaning.** Call a point of $V_x$ *bad* if for some $y\in S$, $y\ne x$, it is joined to more than $\eta n$ points of $V_y$ in colours other than $c(x,y)$. There are at most $2\delta_0n^2/(\eta n)=\frac23\eta n$ bad points. Take them out of the sets $V_x$. We keep the notation $V_x$ and call these sets *blocks*. Let $X$ be the set of all points in no block. Its points are called *special*, the others *ordinary*. So

- (C1) $|X|\le\eta n$, and $|V_x|$ differs from $w_xn$ by at most $\eta n$;
- (C2) an ordinary point $v\in V_x$ has the colour $c(x,y)$ to all but at most $\eta n$ points of $V_y$, for all $y\neq x$;
- (C3) for a special point $v$ and a block $V_x$ there is a colour in which $v$ is joined to at least $n/8$ points of $V_x$.

(C3) holds because $|V_x|\ge(\frac23-\eta)n$ and there are four colours. For all $v\in X$ and $x\in S$ we choose one such colour and call it $\chi_v(x)$.

**Lemma 10.** (a) Let $G$ be a graph with $h\ge 3$ points and $M$ a set of $m$ edges of $G$ without common ends. If every point has degree at least $(h+m)/2$, then $G$ has a Hamilton cycle that contains $M$.

(b) Let $G$ be bipartite with $h\ge 2$ points on each side and $M$ a set of $m$ edges of $G$ without common ends. If every point has degree at least $(h+m+1)/2$, then $G$ has a Hamilton cycle that contains $M$.

*Proof.* (This is well known; (a) is a case of a theorem of L. Pósa.) Suppose that it is false. Add edges, in (b) only between the two sides, as long as there is no Hamilton cycle that contains $M$. The complete graph and the complete bipartite graph have such a cycle, so at the end there are two points $x,y$ (on different sides in (b)) that are not joined, and there is a Hamilton path $x=z_1,z_2,\dots,z_t=y$ that contains $M$. Suppose that for some $i$ there are the edges $xz_{i+1}$ and $yz_i$, and $z_iz_{i+1}\notin M$. Then $x\dots z_iy\dots z_{i+1}x$ is a Hamilton cycle that contains $M$, a contradiction. In (a) $t=h$, at least $(h+m)/2$ indices $i\le h-1$ satisfy the first condition and as many the second one. So at least $m+1$ indices satisfy both, and one of them satisfies also the third, a contradiction. In (b) $t=2h$, the neighbours of $x$ have even indices and those of $y$ odd ones. So only the $h$ odd indices $i$ count, and at least $(h+m+1)-h=m+1$ of them satisfy the first two conditions. ∎

**How it is used.** We often want a cycle that goes through given special points. Let $v$ be such a point, and let $v^-,v^+$ be two ordinary neighbours of $v$ in the colour in question. Take $v$ out and add $v^-v^+$ as an edge of $M$. At the end replace this edge by the path $v^-vv^+$. In the bipartite case choose also an ordinary neighbour $u$ of $v^+$ on the side of $v$, take out $v$ and $v^+$, and add the edge $v^-u$ to $M$. At the end replace it by $v^-vv^+u$. We call this *inserting* $v$. The points $v^\pm,u$ are chosen one after the other, different from all points chosen before. This is possible as long as the number of points to be avoided is smaller than the number of neighbours that we know. Adding the edges of $M$ to the graph only increases degrees.

**Hosts.** A *bipartite host* of colour $c$ consists of two disjoint sets $U,W$ of ordinary points with at least $(1-\eta)n$ points each, such that every point of $U$ has the colour $c$ to all but at most $2\eta n$ points of $W$, and the other way round. A *tripartite host* of colour $c$ is the union of three blocks such that the points of each two of them have the colour $c$ with the exceptions in (C2). Here each of the three blocks has at least $(\frac23-\eta)n$ points.

**Lemma 11.** Let $y\ne y'$ be points of a host of colour $c$, let $D$ be a set of at most 10 points that does not contain $y,y'$, and let $n/2\le t\le 3n/2$ be an integer. In a bipartite host let $t$ be even if $y,y'$ are on the same side and odd if not. Then there is a path with exactly $t$ edges of colour $c$ from $y$ to $y'$ in the host that avoids $D$.

*Proof.* *Bipartite, different sides.* Choose $h=(t+1)/2$ points on each side, $y$ and $y'$ among them, outside $D$. This is possible, as $h\le 0.76n$. In this bipartite graph all degrees are at least $h-2\eta n$. Add the edge $yy'$. As $h\ge n/4$, we have $h-2\eta n\ge(h+2)/2$. By Lemma 10(b) there is a Hamilton cycle through $yy'$. Take this edge away.

*Bipartite, same side.* Choose a point $z\notin D$ on the other side with $zy'$ of colour $c$. Apply the first case to $y,z$, the set $D\cup\lbrace y'\rbrace$ and $t-1$. (The bounds used there allow this.)

*Tripartite.* Choose $h=t+1$ points outside $D$, $y,y'$ among them, such that the numbers in the three blocks differ from $h/3$ by at most 2. This is possible, as $h/3+2\le 0.51n$. All degrees are at least $\frac23h-4-2\eta n\ge(h+1)/2$, because $h/6\ge n/12$. Add the edge $yy'$, and use Lemma 10(a). ∎

**Lemma 12 (chains).** Let $r\in\lbrace 2,3\rbrace$, let $H_1,\dots,H_r$ be disjoint hosts of the same colour $c$, and let $v_1,\dots,v_r$ be different special points. For $s=1,\dots,r$ let $Y_s$ and $Z_s$ be blocks of $H_s$ such that $v_s$ has at least $n/8$ neighbours of colour $c$ in $Z_s$ and at least $n/8$ in $Y_{s+1}$ (where $Y_{r+1}=Y_1$). If the number of bipartite hosts $H_s$ for which $Y_s$ and $Z_s$ are on different sides is even, then there is a $C_{2n}$ of colour $c$.

*Proof.* Choose a neighbour $z_s\in Z_s$ and a neighbour $y_{s+1}\in Y_{s+1}$ of $v_s$ for every $s$, all different. We look for paths from $y_s$ to $z_s$ in $H_s$ with $t_s$ edges such that $t_1+\dots+t_r=2n-2r$. Together with the edges at the points $v_s$ they form a $C_{2n}$. In the bipartite hosts the parity of $t_s$ is prescribed, and the number of odd ones is even. If there is no tripartite host, the sum of the prescribed parities is even, as it has to be. So we can choose $t_s$ with these parities, with the right sum, and all within 2 of $(2n-2r)/r$. (In a tripartite host the parity is free. We use tripartite hosts only for $r=2$, both tripartite.) These numbers lie between $n/2$ and $3n/2$. Use Lemma 11. ∎

## 6. Near the plane

In this section $S$ is the plane. There are nine blocks $V_p$, one for each point $p$, with about $\frac23n$ points each. For a line $L$ of direction $c$ let $V(L)$ be the union of its three blocks. It is a tripartite host of colour $c$. For a special point $v$ let $J(v)$ be the set of the lines $L_p$, where $p$ runs over the nine points and $L_p$ is the line through $p$ of direction $\chi_v(p)$. So the lines in $J(v)$ cover the plane, and if $L\in J(v)$ has the direction $c$, then $v$ has at least $n/8$ neighbours of colour $c$ in some block of $L$.

**Rule 1.** For every line $L$ we have $|V(L)|+a_L\le 2n-1$, where $a_L$ is the number of special points $v$ with $L\in J(v)$.

*Proof.* Let $Q$ be the set of these points $v$, so $|Q|\le\eta n$, and suppose $|V(L)|+|Q|\ge 2n$. Choose $v^-,v^+\in V(L)$ for all $v\in Q$ as in Section 5. Choose $h=2n-|Q|$ points of $V(L)$, among them all $v^\pm$. We leave out at most $|V(L)|-h\le 4\eta n$ points of $V(L)$. So in the graph of colour $c$ on the chosen points all degrees are at least $2(\frac23-\eta)n-2\eta n-4\eta n\ge n=(h+|Q|)/2$. By Lemma 10(a) there is a Hamilton cycle through the $|Q|$ edges $v^-v^+$. Insert the points $v$. This is a cycle of colour $c$ with $h+|Q|=2n$ points. ∎

**Rule 2.** Two different special points have at most one common line of each direction in their sets $J$.

*Proof.* Two common lines $L,L'$ of direction $c$ are disjoint. So $V(L),V(L')$ are disjoint hosts of colour $c$, and Lemma 12 with $r=2$ gives a $C_{2n}$. ∎

**Rule 3.** Let $J$ be a set of lines that covers the plane. Then $|J|\ge 3$. If $|J|=3$, then $J$ is a full direction (three parallel lines). If $|J|=4$, then $J$ contains a full direction or consists of the four lines through one point.

*Proof.* Every line has three points. So $|J|\ge 3$, and three lines cover only if they are disjoint. Let $|J|=4$, and suppose that no direction is full. If two lines of $J$ have the same direction, then the third line of this direction has three points, and each of the two other lines of $J$ contains at most one of them. So the four directions are different, and the lines have a common point by the count in the proof of Lemma 1 on the first page: if $m_p$ of the lines go through $p$, then $\sum(m_p-1)=3$ and $\sum\binom{m_p}2=6$, and this is possible only if some $m_p$ is 4. ∎

**The bound 6n-2.** Let $B$ be the number of all ordinary points, so $N=B+|X|$. For each direction the three lines give $B+\sum_{L}a_L\le 3(2n-1)$. The sum over the four directions is $4B+\sum_v|J(v)|\le 12(2n-1)$. So

(7) $4N\le 12(2n-1)+\sum_{v\in X}(4-|J(v)|).$

By Rule 3 a point $v$ contributes at most 1, and it contributes 1 only if $J(v)$ is a full direction. By Rule 2 this happens for at most one $v$ for each direction. So $4N\le 12(2n-1)+4$, that is, $N\le 6n-2$.

**Equality only for n = 1 modulo 3.** Let $N=6n-2$. Then there is equality in Rule 1 for all lines. There are four points $v_1,\dots,v_4$ such that $J(v_c)$ is the full direction $c$, and all other special points have $|J(v)|=4$. By Rule 2 these sets $J(v)$ contain no full direction. So by Rule 3 each of them consists of the four lines through a point $p$. Count $v$ in the block of this $p$, and let $b_p$ be the new sizes. In the sum $|V(L)|+a_L$ the point $v$ counts once for each of the four lines through $p$, so now every line $L$ has $\sum_{p\in L}b_p+1=2n-1$. So all lines have $2n-2$ points, and all nine new blocks together have $3(2n-2)$ points. The four lines through $p$ give $4(2n-2)=3(2n-2)+3b_p$, so $b_p=(2n-2)/3$ and $n\equiv 1$ modulo 3.

**n = 0 modulo 3: at most 6n-4 points.** Suppose $n\equiv 0$ modulo 3 and $N=6n-3$. Count every special point whose $J(v)$ consists of the four lines through a point $p$ in the block of $p$, as before. Let $b_p$ be the new sizes, $X_1$ the set of the other special points and $x=|X_1|$. Now $a_L$ counts only the points of $X_1$. Let

$$s_L=2n-1-\sum_{p\in L}b_p-a_L\ \ge\ 0 .$$

Let $m_c(v)$ be the number of lines of direction $c$ in $J(v)$. For a direction $c$ let $\sigma_c$ be the sum of $s_L$ over its three lines. The sum over the three lines is $3(2n-1)=(N-x)+\sum_{v\in X_1}m_c(v)+\sigma_c$. As $N=3(2n-1)$, we get

(8) $\sum_{v\in X_1}(m_c(v)-1)+\sigma_c=0$ for each direction $c$, and so $\sum_{v\in X_1}(|J(v)|-4)+\sum_Ls_L=0.$

For a point $p$ of the plane let $j_p(v)\ge 1$ be the number of lines of $J(v)$ through $p$, and let

$$e_p=\sum_{v\in X_1}(j_p(v)-1)+\sum_{L\ni p}s_L\ \ge\ 0 .$$

The sum of the definition of $s_L$ over the four lines through $p$ gives $4(2n-1)=(N-x)+3b_p+e_p+x$, so $3b_p=2n-1-e_p$. As $n\equiv 0$, this gives $e_p\equiv 2$ modulo 3, and so $e_p\ge 2$, for all nine points $p$. On the other hand, every line has three points, so by (8)

$$\sum_pe_p=\sum_{v\in X_1}(3|J(v)|-9)+3\sum_Ls_L=3x .$$

So $3x\ge 18$ and $x\ge 6$.

Let $f$ be the number of points $v\in X_1$ for which $J(v)$ contains a full direction, and $x_3$ the number of those with $|J(v)|=3$. By Rule 2 we have $x_3\le f\le 4$, and the $f$ points belong to different directions. Call the other points of $X_1$ *free*. By Rule 3 and the definition of $X_1$ they have $|J(v)|\ge 5$. So by (8) there are at most $x_3\le f$ free points, and $x\ge 6$ gives $f\ge 3$.

*Let f = 4.* There are at least two free points. By Rule 2, applied to a free point and the point with the full direction $c$, we have $m_c(v)\le 1$ for every free $v$ and all four directions. So $|J(v)|\le 4$, a contradiction.

*Let f = 3.* There are at least three free points, so there are exactly three, $x_3=3$ and $x=6$. By (8) all $s_L$ are 0, and $|J(v)|=5$ for the free points. Let $d$ be the direction that is not full for any of the three points with a full direction. As before, $m_c(v)\le 1$ for free $v$ and the three other directions $c$. As $d$ is not full in $J(v)$, we get $m_d(v)=2$ and $m_c(v)=1$ for $c\neq d$. Let $v_1,v_2,v_3$ be the free points. Each $J(v_j)$ leaves out exactly one line $l_j$ of direction $d$. By Rule 2 the lines $l_1,l_2,l_3$ are different, so they are all lines of direction $d$.

As $x=6$, $\sum_pe_p=18$ and so $e_p=2$ for all $p$. The three points with a full direction have $j_p=1$ for all $p$. So

(9) $\sum_{j=1}^3(j_p(v_j)-1)=2$ for all points $p$.

Take coordinates in $\mathbb Z_3$ such that the lines of direction $d$ are $\xi=0$, $\xi=1$ and $\xi=2$, and the other lines are $\upsilon=\mu\xi+\beta$ with $\mu,\beta\in\mathbb Z_3$, where $\mu$ stands for the direction. Let $l_j$ be $\xi=\tau$, and let $\upsilon=\mu\xi+\beta_\mu$, $\mu\in\mathbb Z_3$, be the three lines of $J(v_j)$ with another direction. The line $l_j$ is covered by them, and each of them meets it in one point. So $\mu\mapsto\mu\tau+\beta_\mu$ is a bijection of $\mathbb Z_3$. Every bijection of $\mathbb Z_3$ has the form $\mu\mapsto u\mu+u'$ with $u=\pm1$. On the line $\xi=\tau+\vartheta$ with $\vartheta=\pm1$ the three lines have the points $(u+\vartheta)\mu+u'$. For $\vartheta=-u$ this is the same point three times. For $\vartheta=u$ these are three different points. So on one of the two lines of direction $d$ other than $l_j$, the three lines of $J(v_j)$ go through one point, and on the other one they go through three different points. In $j_p(v_j)-1$ the line of direction $d$ through $p$ cancels with the $-1$ if it is in $J(v_j)$. So $j_p(v_j)-1$ has on the first line the values 3, 0, 0, on the second line the values 1, 1, 1, and on $l_j$ the values 0, 0, 0.

Consider (9) on the line $l_i$. There $j=i$ contributes 0. So neither of the two other points $v_j$ contributes 3, 0, 0, and both contribute 1, 1, 1. This holds for all $i$. So $v_1$ contributes 1, 1, 1 on both $l_2$ and $l_3$. But on one of them it contributes 3, 0, 0. This is a contradiction. So $N=6n-3$ is impossible for $n\equiv 0$ modulo 3.

So for $6n-4\le N\le 6n$ we have shown: $N\le 6n-2$; if $N=6n-2$, then $n\equiv 1$; and if $n\equiv 0$, then $N\ne 6n-3$ (all modulo 3). This is the second part of Theorem 4. ∎

## 7. Near the paired stars

In this section $S$ is one of the paired stars. The blocks are $A_i^e$, $i\in\lbrace 1,2,3\rbrace$, $e\in\lbrace 0,1\rbrace$; we use the names of the cards also for the blocks. They have about $n$ points each. For $i\le 3$ let $Z(i,e)$ be the union of the two blocks that are zeros at $K(i,e)$. So $A_i^e$ and $Z(i,e)$ are the sides of a bipartite host of colour $i$, which we call again $K(i,e)$. We call $A_i^e$ its hub side and $Z(i,e)$ its zero side. $K(i,0)$ and $K(i,1)$ are disjoint, and every block $A_j^g$ with $j\ne i$ lies in exactly one of $Z(i,0),Z(i,1)$. The blocks $A_i^0,A_i^1$ are the sides of a bipartite host of colour 4, which we call the *pair* $i$.

Let $v$ be special. If $A_j^g$ is a block and $c=\chi_v(A_j^g)$ is neither $j$ nor 4, then $A_j^g$ lies in one of the sets $Z(c,0)$, $Z(c,1)$, say in $Z(c,e)$. Then we say that $v$ is *hublike* at $K(c,e)$. Let $h(v)$ be the number of the hosts $K(c,e)$ at which $v$ is hublike.

**(F1)** For all $i,e$ the number of points of $A_i^e$ and of the special points that are hublike at $K(i,e)$ is together at most $n-1$.

*Proof.* Let $Q$ be the set of these special points, and suppose $|A_i^e|+|Q|\ge n$. We have $|Q|\le\eta n$. Take a set $U\subseteq A_i^e$ of $n-|Q|$ points. Insert the points of $Q$: for $v\in Q$ choose $v^-,v^+\in Z(i,e)$ and $u\in U$ with $uv^+$ of colour $i$. Let $h=n-|Q|\ge(1-\eta)n$. Choose $h$ points of $Z(i,e)$ without the points $v^+$, among them all $v^-$. This is possible, since $|Z(i,e)|\ge 2(1-\eta)n$. In the bipartite graph of colour $i$ between $U$ and these points all degrees are at least $h-2\eta n\ge(h+|Q|+1)/2$. By Lemma 10(b) and the insertion there is a cycle of colour $i$ with $2h+2|Q|=2n$ points. ∎

**(F2)** For $e\in\lbrace 0,1\rbrace$ let $Q_e$ be a set of special points that have at least $n/8$ neighbours of colour 4 in $A_i^{1-e}$, where $Q_0\cap Q_1=\emptyset$. Then $|A_i^0|+|Q_0|\le n-1$ or $|A_i^1|+|Q_1|\le n-1$.

*Proof.* Suppose that both are at least $n$. Choose for $v\in Q_e$ the points $v^-,v^+\in A_i^{1-e}$ and $u\in A_i^e$, all different, with $uv^+$ of colour 4. Choose sets $U_e\subseteq A_i^e$ of $n-|Q_e|$ points that contain all these points in $A_i^e$. Insert all points of $Q_0\cup Q_1$. Each insertion takes one point away from each side, $v$ itself and $v^+$. So $h=n-|Q_0|-|Q_1|$ ordinary points are left on each side. All degrees are at least $h-\eta n\ge(h+|Q_0|+|Q_1|+1)/2$. So there is a cycle of colour 4 with $2n$ points. ∎

**Counting.** Let $v$ be special with $h(v)=1$, hublike at $K(i,e)$, and $\chi_v(A_i^{1-e})=4$. Count $v$ in the block $A_i^e$, and do this for all such $v$. Let $B_i^e$ be the sets that we get. Let $X'$ be the set of the other special points, and

$$X_0=\lbrace v\in X':h(v)=0\rbrace,\quad W=\lbrace v\in X':h(v)=1\rbrace,\quad X_2=\lbrace v\in X':h(v)\ge 2\rbrace .$$

For $i\le 3$ let $g_i=2(n-1)-|B_i^0|-|B_i^1|$, let $h_i$ be the number of pairs of a point $v\in X'$ and a host $K(i,e)$, $e\in\lbrace 0,1\rbrace$, at which $v$ is hublike, and $u_i=g_i-h_i$. By (F1) $|B_i^e|$ and the number of points of $X'$ that are hublike at $K(i,e)$ have a sum of at most $n-1$. So $u_i\ge 0$. We have $\sum_ih_i=|W|+\sum_{v\in X_2}h(v)$. Put $Y=\sum_{v\in X_2}(h(v)-1)$, so $Y\ge|X_2|$. Then

(10) $N=\sum_{i=1}^3(2(n-1)-g_i)+|X_0|+|W|+|X_2|=6(n-1)+|X_0|-\sum_iu_i-Y.$

Let $x_0=|X_0|$. So the first part of Theorem 4 follows from the

**Claim.** $x_0\le 2+\sum_iu_i+Y$.

*The points of W.* Let $v\in W$ be hublike at $K(i,e)$. We say that $v$ *belongs to* the pair $i$. Then $\chi_v(A_i^{1-e})=i$. Indeed, it is not 4, by the definition of $B_i^e$. If it were a colour other than $i$ and 4, then $v$ would be hublike at a second host. So in colour $i$ the point $v$ has at least $n/8$ neighbours on the zero side of $K(i,e)$ and at least $n/8$ on the hub side of $K(i,1-e)$.

*The points of* $X_0$. For $v\in X_0$ all colours $\chi_v(A_j^g)$ are $j$ or 4. Let $T_i$ be the set of the points $v\in X_0$ with $\chi_v(A_i^0)=\chi_v(A_i^1)=i$, and $t_i=|T_i|$. Let $w_i$ be the number of points of $W$ that belong to the pair $i$.

**(F3)** $t_i\le 1$. *Proof.* Two points of $T_i$ have both at least $n/8$ neighbours of colour $i$ on the hub sides of $K(i,0)$ and $K(i,1)$. Use Lemma 12 with $r=2$ and these two hosts. In no host the two sides are different. ∎

**(F4)** $w_i\le 1$. *Proof.* Let $v,v'$ be two points of $W$ that belong to the pair $i$, $v$ hublike at $K(i,e)$ and $v'$ at $K(i,e')$. If $e=e'$, both have their neighbours on the zero side of $K(i,e)$ and on the hub side of $K(i,1-e)$, and the sides are different in no host. If $e\ne e'$, the sides are different in both hosts. Use Lemma 12. ∎

*Sides.* A point $v\in X_0\setminus T_i$ has $\chi_v(A_i^{1-e})=4$ for some $e$. Choose such an $e$ and say that $v$ is on the side $e$ of the pair $i$. So $v$ has at least $n/8$ neighbours of colour 4 in $A_i^{1-e}$. The points that were counted in $B_i^e$ have this property too. So (F2) says that for some $e$ the set $B_i^e$ and the points of $X_0$ on the side $e$ have together at most $n-1$ points. Call this the *small* side of the pair $i$ and the other one the *big* side, and let $s_i$ be the number of points of $X_0$ on the small side. By (F1) the other set $B_i^{1-e}$ has at most $n-1$ points. So

(11) $s_i\le g_i=u_i+h_i.$

**(F5)** Consider the bipartite graph with the sides $X_0$ and $\lbrace 1,2,3\rbrace$, in which $v$ is joined to $i$ if $v\notin T_i$ and $v$ is on the big side of the pair $i$. This graph has no cycle. *Proof.* A cycle has the form $v_1,i_1,v_2,i_2,\dots,v_r,i_r$ with $r\in\lbrace 2,3\rbrace$. The points $v_s$ and $v_{s+1}$ are on the same side of the pair $i_s$, so both have at least $n/8$ neighbours of colour 4 in the same block. Use Lemma 12 for the hosts of colour 4 formed by the pairs $i_1,\dots,i_r$. In no host the sides are different. ∎

A graph without cycles has fewer edges than points, so $\sum_i(x_0-t_i-s_i)\le x_0+2$, that is,

(12) $2x_0\le 2+\sum_it_i+\sum_is_i.$

(If $x_0=0$, there is nothing to prove.)

**Case B:** $\sum_i(t_i+w_i)\le 3$. By (11), and as $h\le 2(h-1)$ for $h\ge 2$,

$$\sum_is_i\ \le\ \sum_iu_i+|W|+\sum_{v\in X_2}h(v)\ \le\ \sum_iu_i+\sum_iw_i+2Y .$$

So (12) gives $2x_0\le 5+\sum u_i+2Y$, that is, $x_0-Y\le\frac52+\frac12\sum u_i$. If $\sum u_i=0$, then $x_0-Y\le 2$, because it is an integer. If $\sum u_i\ge 1$, then $\frac52+\frac12\sum u_i\le 2+\sum u_i$. In both cases the claim holds.

**Case A:** $\sum_i(t_i+w_i)\ge 4$. By (F3) and (F4) there is an $i$ with $t_i=w_i=1$. Let $T_i=\lbrace t\rbrace$, and let $w\in W$ belong to the pair $i$, hublike at $K(i,e)$.

*(A1) No edge of colour i lies inside* $A_i^0$ *or inside* $A_i^1$. Suppose that $uu'$ is such an edge, inside $A_i^f$. In the host $K(i,e)$ the points $t$ and $w$ have their neighbours on different sides, in $K(i,1-e)$ both on the hub side. We build a cycle through $t$ and $w$ as in Lemma 12, but in the host $K(i,f)$ we go through the edge $uu'$. Choose a neighbour $y\in A_i^f$ of $t$ and a neighbour $y'$ of $w$ in $K(i,f)$ (on the zero side if $f=e$, on the hub side if not), all different and different from $u,u'$. Choose a point $z\ne y'$ in $Z(i,f)$ that has colour $i$ to $y$ and $u$. Start with $yzuu'$, and go on from $u'$ to $y'$ by a path of Lemma 11 that avoids $y,z,u$. Because of the three first edges, the number of edges between $y$ and $y'$ has the parity opposite to that in Lemma 11: even if $f=e$, odd if $f\ne e$. In the other host we use Lemma 11 directly: the number is even if $f=e$, and odd if $f\neq e$. So the sum of the two numbers can be $2n-4$, with both close to $n$. This gives a $C_{2n}$ of colour $i$.

*(A2) Few other colours.* Let $j\le 3$, $j\ne i$, and $f\in\lbrace 0,1\rbrace$. *Inside* $A_i^f$ *there is no set of* $2\eta n$ *edges of colour j without common ends.* The block $A_i^f$ is contained in $Z(j,g)$ for some $g$. Let $h=|A_j^g|$. By (C1) and (F1) $(1-\eta)n\le h\le n-1$. Suppose that there are $m=2(n-h)\le 2\eta n$ edges $z_sz_s'$, $s\le m$, of colour $j$ inside $A_i^f$ without common ends. For each $s$ choose a point $u_s\in A_j^g$ with $u_sz_s'$ of colour $j$, all different. Consider the bipartite graph of colour $j$ between $A_j^g$ and a set of $h$ points of $Z(j,g)$ that contains all $z_s$ and no $z_s'$, and add the edges $z_su_s$. All degrees are at least $h-2\eta n\ge(h+m+1)/2$. By Lemma 10(b) there is a Hamilton cycle that contains all edges $z_su_s$. Replace each of them by the path $z_sz_s'u_s$. The cycle has $2h+m=2n$ points, a contradiction.

So the ends of a largest set of edges of colour $j$ inside $A_i^f$ without common ends are fewer than $4\eta n$ points, and they meet all edges of colour $j$ inside $A_i^f$. Together, for both $j$ and both $f$, there is a set $R\subseteq A_i^0\cup A_i^1$ with $|R|\le 16\eta n$ such that all edges inside $A_i^0\setminus R$ and inside $A_i^1\setminus R$ have colour 4, by (A1).

*(A3) The whole pair together has at most* $2n-1$ *points.* Let $Q$ be the set of all special points that have at least $n/8$ neighbours of colour 4 in $A_i^0$ or in $A_i^1$. Then $|A_i^0|+|A_i^1|+|Q|\le 2n-1$. Suppose not. We have $|A_i^0|+|A_i^1|\le 2n-2$ by (F1). Choose $2n-|Q|$ ordinary points of the pair, and let $R'$ be the set of those in $R$. We leave out at most $|Q|\le\eta n$ points. Every point of $Q\cup R'$ has at least $n/8-\eta n$ neighbours of colour 4 among the chosen points (a point of $R'$ by (C2)), and at most $16\eta n$ of them are in $R$. So we can insert all points of $Q\cup R'$, with $v^-,v^+$ outside $R$: at most $34\eta n$ points have to be avoided, and $\frac18-\eta-16\eta-34\eta\gt 0$. The remaining $h=2n-|Q|-|R'|$ points are joined in colour 4 except for at most $\eta n$ points for each of them. So all degrees are at least $h-1-\eta n\ge n=(h+|Q|+|R'|)/2$. By Lemma 10(a) there is a cycle of colour 4 with $2n$ points, a contradiction.

*(A4) The end of case A.* The set $Q$ of (A3) contains the special points that were counted in $B_i^0$ or $B_i^1$, and all points of $X_0\setminus T_i$, that is, all points of $X_0$ except $t$. It also contains $w$. To see this, let $c=\chi_w(A_i^e)$. If $c$ were neither $i$ nor 4, then $w$ would be hublike at a host of colour $c\ne i$, and $h(w)\ge 2$. If $c=i$, then $w$ has at least $n/8$ neighbours of colour $i$ on the hub sides of both $K(i,0)$ and $K(i,1)$, and so does $t$. As in (F3) this gives a $C_{2n}$. So $c=4$ and $w\in Q$. So (A3) gives

$$|B_i^0|+|B_i^1|+(x_0-1)+1\le 2n-1,\quad\text{that is,}\quad x_0\le 1+g_i=1+u_i+h_i .$$

Here $h_i$ is $w_i=1$ plus the number of pairs of a point $v\in X_2$ and a host $K(i,f)$ at which $v$ is hublike. No $v\in X_2$ is hublike at both $K(i,0)$ and $K(i,1)$: otherwise $t$ and $v$ have their neighbours on different sides in both hosts, and Lemma 12 gives a $C_{2n}$. So $h_i\le 1+|X_2|\le 1+Y$, and $x_0\le 2+u_i+Y$. This proves the claim, and with (10) $N\le 6n-4$. ∎

Back to the [first page](proof-cycles-four-colours-exact.md), Section 8.
