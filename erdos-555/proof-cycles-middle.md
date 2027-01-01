# Cycles of length 2n down to n of order log k / log log k: the constant 2

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

Graphs are finite and simple. $|F|$ is the number of points and $e(F)$ the number of edges of a graph $F$. $C_{2n}$ is the cycle with $2n$ edges, and $\mathrm{ex}(N,C_{2n})$ is the largest number of edges of a graph with $N$ points that contains no $C_{2n}$. $R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph on $N$ points with $k$ colours contains a $C_{2n}$ with all edges of one colour. The logarithm is natural.

**Theorem 1.** There is an absolute constant $C$ such that for all integers $n\ge2$ and $N\ge1$

$$\mathrm{ex}(N,C_{2n})\le nN+C\left(n^{4/5}(\log 2n)^{1/5}+N^{2/n}\right)N .$$

In words: a graph without a cycle of length $2n$ has at most about $n$ edges per point, as soon as $n$ is large and $N^{2/n}$ is small compared with $n$. We have not computed $C$.

**Theorem 2.** For all $\varepsilon\gt0$ and $\delta\gt0$ there is a number $k_0$ such that

$$R_k(C_{2n})\le(2+\varepsilon)kn\qquad\text{for all }k\ge k_0\text{ and all }n\ge(2+\delta)\frac{\log k}{\log\log k} .$$

Sun, Yang, Xu and Li proved $R_k(C_{2n})\ge2(k-1)(n-1)+2$. So $R_k(C_{2n})=(2+o(1))kn$ when $k\to\infty$ and $n$ stays in this range.

**Theorem 3.** (a) Let $n\ge2$, $g\ge3$ and $k\ge3g^2(4gn)^{3n/4+2}$ be integers. Then $R_k(C_{2n})\gt4\left(1-\frac3g\right)k(n-1)$.
(b) For all $\eta\gt0$ and $\delta$ with $0\lt\delta\lt\frac43$ there is a number $k_0$ such that

$$R_k(C_{2n})\ge(4-\eta)kn\qquad\text{for all }k\ge k_0\text{ and all }n\text{ with }2\le n\le\left(\tfrac43-\delta\right)\frac{\log k}{\log\log k} .$$

So the factor 2 of Theorem 2 is wrong in the range of Theorem 3 (b). For $n$ between $\frac43$ and $2$ times $\log k/\log\log k$ we claim nothing about the factor.

For one graph, Theorem 1 gives the following.

**Corollary.** For all $\varepsilon\gt0$ and $\delta\gt0$ there is a number $N_0$ such that $\mathrm{ex}(N,C_{2n})\le(1+\varepsilon)nN$ for all $N\ge N_0$ and all $n\ge(2+\delta)\log N/\log\log N$. If $N\to\infty$, $n$ stays in this range and $n/N\to0$, then $\mathrm{ex}(N,C_{2n})=(1+o(1))nN$.

The page has two parts. This part contains the credit, the plan, a theorem on graphs of small radius (Section 4), a counting lemma (Section 5), the statements of two lemmas on detours (Section 6) and the proofs of Theorems 1 and 2 (Section 7). [The second part](proof-cycles-middle-2.md) contains the proofs of the two lemmas, the proof of Theorem 3, and a description of the program.

For shorter cycles and all $n$, $N$ and $k$ see [Cycles of length 2n for every n and N](proof-cycles-every-length.md) and [Lower bounds for short even cycles](proof-cycles-short-lower.md).

## 2. Earlier work, and what is different here

**Liu, Yu and Zeng.** The order of magnitude in this range is due to Zhen Liu, Chenglong Yu and Qinghou Zeng, Forbidden cycle lengths in graphs, arXiv 2612.43706 (version 1, 27 December 2026). Their Theorem 1.6 says that for $2\le n\le N/2$

$$cnN\max\lbrace1,(N/n^n)^{1/(2n-1)}\rbrace\le\mathrm{ex}(N,C_{2n})\le CN\max\lbrace n,N^{2/n}\rbrace ,$$

so $\mathrm{ex}(N,C_{2n})$ has the order $nN$ for all large $N$ and $(2+\varepsilon)\log N/\log\log N\le n\le N/2$. Their Theorem 1.7 says that $R_k(C_{2n})\ge ck\max\lbrace n,\sqrt n k^{1/(2n-2)}\rbrace$ for all $k,n\ge2$, that $R_k(C_{2n})$ has the order $kn$ for $n\ge(2+\varepsilon)\log k/\log\log k$, and that $R_k(C_{2n})/(kn)\to\infty$ uniformly for $2\le n\le\log k/\log\log k$.

Our proof of Theorem 1 starts from their tools. These are: the deletion of edges without short and long detours by sampling (their Lemmas 12.3, 21.1 and 21.2), the passage from small subgraphs to large ones (Lemma 3.3), the analysis of a shortest cycle through two edges and of its contacts (Section 5 and Lemma 23.1), and the count of the edges in classes made of short cycles, with weights that decrease geometrically with the distance (Lemma 22.1). Each step that we take over is proved again here, in the form in which we need it. So our proof does not rest on the preprint, which has, as far as we know, not been peer reviewed. The credit for these ideas is theirs.

**What is different** is the leading constant. In their result the constants are absolute but not specified, and their argument loses constant factors in several places: in the passage to a bipartite graph, in dropping points of large degree, in the density of a class, and in the counting. Here

- a class of edges lies in a ball of radius less than $n$, and Theorem 4 below shows that such a graph has at most $(1+\varepsilon)n$ edges per point. This is the main new step;
- the graph is never made bipartite. The counting lemma uses only even cycles (Lemma 5), and the analysis of a shortest cycle allows odd cycles (Claims 8 and 10). For other purposes, Liu, Yu and Zeng also study classes of short cycles in graphs with odd cycles (their Section 13);
- the lost edges are only $O(n^{1/5}+N^{2/n})$ per point, because the detours are cycles of lengths 40 and 42 in place of 4.

Theorem 3 is new, as far as we know, for $n$ between about $1$ and $\frac43$ times $\log k/\log\log k$. For smaller $n$ their Theorem 1.7 gives more.

**Other earlier work.** Bondy and Simonovits (1974) proved that $\mathrm{ex}(N,C_{2n})$ is at most of the order $nN^{1+1/n}$. Pikhurko (A note on the Turán function of even cycles, Proc. Amer. Math. Soc. 140 (2012), 3687–3692, Theorem 1.1) proved

$$\mathrm{ex}(N,C_{2n})\le(n-1)N^{1+1/n}+16(n-1)N\qquad\text{for all }n\ge2\text{ and }N\ge1 , \qquad(2.1)$$

which gives the order $nN$ for $n\ge\log N$. His observation on cycles with a chord between two layers is used in Section 8. The upper bound $201kn$ for $R_k(C_{2n})$ with $k\le10^n/(201n)$ is due to Erdős and Graham (1975). The lower bound $2(k-1)(n-1)+2$ is in Sun, Yang, Xu and Li, New lower bounds on the multicolor Ramsey numbers, Graphs Combin. 22 (2006), 283–288. For a fixed number of colours and $n\to\infty$ better upper bounds are known (Knierim and Su; see the references on the page named next).

Our earlier page [Cycles of length exactly 2n in graphs with more than (1+eps) n N edges](proof-cycles-long.md) proves $R_k(C_{2n})\le(2+\varepsilon)kn$ for all $k\ge1$ and $n\ge C(\varepsilon)\log k$, with an explicit $C(\varepsilon)$. Theorem 2 lowers the bound on $n$ by a factor of order $\log\log k$ and replaces the large constant by any number above 2. In exchange $k_0$ is not explicit here. The same page shows that the bound $(2+\varepsilon)kn$ fails for $n\le(\frac23-o(1))\log k/\log\log k$. Theorem 3 (b) doubles this range.

**Is the constant known?** We found no earlier statement with the constant 1 in $\mathrm{ex}(N,C_{2n})\le(1+o(1))nN$, or with the constant 2 in $R_k(C_{2n})\le(2+o(1))kn$, for $n$ below the order of $\log N$ or $\log k$. Our search was limited, and we may have missed something.

## 3. Plan and tools

Write $s=2n$. Let $G$ be a graph with $N$ points and without $C_s$.

1. Delete all edges of $G$ that have no detours of certain kinds avoiding any given small set of points. Only $o(n)N+O(N^{2/n})N$ edges are lost (Lemma 6).
2. Call two edges of the remaining graph $H$ related if they are joined by a chain of edges in which neighbouring edges lie on a common even cycle of length at most $s-800$. Each class of related edges lies in a ball of radius $O(n^{19/20})$ in $H$ (Lemma 7).
3. A graph without $C_s$ that lies in a ball of radius $n-O(\varepsilon^{-2})$ has at most $(1+\varepsilon)n$ edges per point (Theorem 4). So each class can be oriented with out-degrees at most $(1+\varepsilon)n+1$.
4. Every even cycle of length at most $s-800$ lies in one class. So different classes fit together almost like a graph without short cycles, and a weighted count (Lemma 5) gives $e(H)\le(1+O(\varepsilon))nN+O(N^{2/n})N$.

**Tools from our earlier page.** A cycle with a chord is a cycle together with one edge that joins two points of the cycle which are not consecutive on it. We use two lemmas of the page [proof-cycles-long.md](proof-cycles-long.md), where they are proved in full (Sections 5 and 6). Lemma A is Lemma 2.1 of Pikhurko, who credits Bondy–Simonovits and Verstraëte; Lemma C follows the argument of his Claim 3.1.

**Lemma A.** Let a cycle of length $m$ with a chord be given, let its points be coloured red and blue, both colours being used, and let $1\le\ell\le m-1$. Then the cycle with its chord contains a path with exactly $\ell$ edges that has one red and one blue end, except in the following case: $\ell$ is even, the cycle with its chord is bipartite, and its two sides are the red and the blue points.

Let $T$ be a rooted tree that is a subgraph of $G$. A point $v$ of $G$ outside $T$ hangs at depth $h$ if it has a neighbour in $T$ at depth $h-1$. The root has depth 0.

**Lemma C.** Let $n\ge3$, let $T$ be a rooted tree in $G$, and let $F$ be a nonempty subgraph of $G$ without points in $T$ and with $e(F)\gt(n-1)(|F|-1)$. Suppose that (a) all points of $F$ hang at one depth $h$ with $1\le h\le n-1$, or (b) $F$ is bipartite, the points of one side hang at depth $h$ and those of the other side at depth $h+1$, and $1\le h\lt h+1\le n-1$. Then $G$ contains a $C_{2n}$.

**Orientations.** (Hakimi 1965.) Let $d\ge0$ be an integer and let $K$ be a graph with $e(F)\le d|F|$ for every subgraph $F$ of $K$. Then the edges of $K$ can be oriented such that every point has at most $d$ outgoing edges.

Proof. Take $d$ copies of each point, and join each edge of $K$ to the copies of its two ends. Any set $E'$ of edges has at least $|E'|$ neighbours, because the ends of its edges are at least $|E'|/d$ points. By Hall's theorem each edge can be matched to a copy of one of its ends. Orient it out of this end. ∎

## 4. Graphs of small radius

**Theorem 4.** There is an absolute constant $c_1\ge1$ such that the following holds. Let $0\lt\varepsilon\le1$ and $n\ge c_1\varepsilon^{-5}\log(2/\varepsilon)$. Let $G$ be a graph without $C_{2n}$, let $x$ be a point of $G$, and let $F$ be a subgraph of $G$ such that every point of $F$ has distance at most $n-c_1\varepsilon^{-2}$ from $x$ in $G$. Then $e(F)\le(1+\varepsilon)n|F|$.

The number of points of $G$ does not occur in the hypotheses.

### 4.1 Constants

Let

$$W=\left\lceil\frac{32}\varepsilon\right\rceil,\quad J_0=\left\lceil\frac{64W}\varepsilon\right\rceil,\quad J=2J_0+1,\quad \zeta=\frac\varepsilon{64},\quad \kappa=\frac\zeta J,\quad \theta=J+\left\lceil\frac1\kappa\log\frac{64J}\varepsilon\right\rceil .$$

So $J=O(\varepsilon^{-2})$ and $\theta=O(\varepsilon^{-3}\log(2/\varepsilon))$. We choose $c_1$ such that the hypotheses imply $n\ge3$,

$$4\theta W+1\le\frac{\varepsilon n}{16}, \qquad(4.1)$$

and that all points of $F$ have distance at most $a$ from $x$, where $a\le n-J$ is an integer.

Suppose that $e(F)\gt(1+\varepsilon)n|F|$. We shall find a $C_{2n}$ in $G$, a contradiction.

### 4.2 Windows

Let $L_i$ be the set of points at distance $i$ from $x$ in $G$. Every edge of $G$ between points of these levels joins two points of the same level or of consecutive levels. If $x$ is in $F$, delete it from $F$. This costs at most $|F|$ edges. For $r=0,\dots,W-1$ consider the edges of $F$ between $L_i$ and $L_{i+1}$ for all $i\equiv r$ modulo $W$. For one value of $r$ there are at most $e(F)/W$ of them. Delete these edges for this $r$. Then $F$ falls into parts without common points and without edges between them, and each part lies in $W$ consecutive levels $L_{c+1},\dots,L_{c+W}$ with some $c\ge0$. (The first part lies in the levels $1,\dots,r$; there we put $c=0$.) We call the parts windows.

### 4.3 One window

Let $U_1$ be a window. In steps $k=1,\dots,W$ we construct induced subgraphs $U_2,U_3,\dots$ of $U_1$ such that all points of $U_k$ lie in levels $L_j$ with $j\ge c+k$. So $U_{W+1}$ is empty.

Step $k$. For a set $A$ of points let $\mathrm{heavy}(A)$ be the set of points of the current graph that have at least $\theta$ neighbours in $A$ in the current graph. Let $S$ be the set of points of $U_k$ in $L_{c+k}$. If $S$ is empty, let $U_{k+1}=U_k$. Otherwise proceed as follows.

**Peeling.** As long as some $v$ in $S$ has fewer than $\theta$ neighbours in $\mathrm{heavy}(S)$, delete $v$ from $S$ and from the graph. We count the lost edges. The edges from $v$ to $\mathrm{heavy}(S)$ are fewer than $\theta$ for each deleted $v$. Let $u$ be a neighbour of $v$ that is not in $\mathrm{heavy}(S)$. Charge the edge $vu$ to $u$. At this moment $u$ has fewer than $\theta$ neighbours in $S$. This number never grows, and it falls by one with each charge. So $u$ gets fewer than $\theta$ charges in all. Together the peeling costs at most $2\theta|U_k|$ edges.

Let $U$ be the graph that is left, and let $S_1$ be the set that is left of $S$. If $S_1$ is empty, let $U_{k+1}=U$. Otherwise let $Q_1=S_1$ and $Q_{i+1}=\mathrm{heavy}(Q_i)$ for $i\ge1$, now always in the graph $U$. After the peeling every point of $S_1$ has at least $\theta$ neighbours in $\mathrm{heavy}(S_1)=Q_2$, so $Q_1\subseteq Q_3$. As $\mathrm{heavy}$ is monotone,

$$Q_i\subseteq Q_{i+2}\qquad\text{for all }i\ge1 . \qquad(4.2)$$

**Stopping.** The sets $Q_{t+2}\setminus Q_t$ for $t=1,3,5,\dots,2J_0-1$ have no common points, by (4.2). An edge meets at most two of them. So for one of these $J_0$ values of $t$ at most $2e(U)/J_0$ edges of $U$ meet the set $B=Q_{t+2}\setminus Q_t$. Fix this $t$ and put

$$X=Q_t,\quad Y=Q_{t+1},\quad P=X\cap Y,\quad X_0=X\setminus Y,\quad Y_0=Y\setminus(X\cup Q_{t+2}) .$$

Let $U_{k+1}$ be $U$ without the points of $X\cup Y$. As $t$ is odd, $S_1=Q_1\subseteq Q_t$ by (4.2). So all points of $U_{k+1}$ lie in levels $L_j$ with $j\ge c+k+1$.

**Classification of the edges.** Consider the edges of $U$ that are not in $U_{k+1}$, do not meet $B$, do not lie inside $P$, and do not join $X_0$ to $Y_0$. We show that there are at most $2\theta|U|$ of them. Every point of $X\cup Y$ outside $B$ lies in exactly one of the sets $P$, $X_0$, $Y_0$.

- Such an edge inside $X\cup Y$ joins a point of $X_0$ to a point of $X$, or a point of $Y_0$ to a point of $Y$. A point of $X_0$ is not in $Y=\mathrm{heavy}(X)$, so it has fewer than $\theta$ neighbours in $X$. A point of $Y_0$ is not in $Q_{t+2}=\mathrm{heavy}(Y)$, so it has fewer than $\theta$ neighbours in $Y$.
- Every other such edge joins $X\cup Y$ to a point $u$ outside $X\cup Y\cup B$. Then $u$ is not in $Y=\mathrm{heavy}(X)$. It is not in $Q_{t+2}=\mathrm{heavy}(Y)$ either, since it is neither in $Q_t$ nor in $B$. So there are fewer than $2\theta$ such edges at $u$.

In the first case we charge the edge to its end in $X_0$ or $Y_0$, in the second case to $u$. Every point gets fewer than $2\theta$ charges.

So step $k$ loses at most $4\theta|U_k|+2e(U_1)/J_0$ edges, apart from the edges of the graphs $U[P]$ and $U[X_0,Y_0]$. Here $U[P]$ is the subgraph of $U$ on $P$, and $U[X_0,Y_0]$ consists of the edges of $U$ between $X_0$ and $Y_0$.

### 4.4 A dense piece

Take all windows and all steps. The sets $P$ and $X_0\cup Y_0$ that occur have no common points, because $X\cup Y$ is removed after each step. The graphs $U[P]$ and $U[X_0,Y_0]$ together contain all edges of $F$ except at most

$$|F|+\frac{e(F)}W+4\theta W|F|+\frac{2W}{J_0}e(F)\le\frac\varepsilon{16}n|F|+\frac\varepsilon{16}e(F) .$$

Here we used (4.1), $\frac1W\le\frac\varepsilon{32}$ and $\frac{2W}{J_0}\le\frac\varepsilon{32}$. As $e(F)\gt(1+\varepsilon)n|F|$, more than

$$\left((1+\varepsilon)\left(1-\frac\varepsilon{16}\right)-\frac\varepsilon{16}\right)n|F|\ge\left(1+\frac\varepsilon2\right)n|F|$$

edges lie in these graphs. So one of them, call it $F_1$, satisfies $e(F_1)\gt(1+\frac\varepsilon2)n|F_1|$. We fix it, together with the values $c,k,t$, the graph $U$ and the sets $Q_i,P,X_0,Y_0$ of the step in which it occurs. Let $D=c+k-1$. In this step $S_1$ is not empty and lies in $L_{D+1}$. So $0\le D\le a-1$.

### 4.5 Random colours

Let $T_0$ be a breadth-first search tree of $G$ with root $x$, cut off at level $D$. It contains the points at distance at most $D$ from $x$, so it has no point in $U$. Every point of $S_1=Q_1$ has a neighbour in $T_0$ at depth $D$.

Each point of $U$ gets, independently of the others, colour $i$ with probability $\kappa$ for each $i=1,\dots,J$, and no colour with probability $1-J\kappa=1-\zeta$.

Every point of $Q_1$ is called 1-reachable. For $i\ge2$ a point $v$ of $Q_i$ is called $i$-reachable if there are points $u_1,\dots,u_{i-1}$ such that $u_j$ lies in $Q_j$ and has colour $j$ for every $j$, and $u_1,u_2,\dots,u_{i-1},v$ are consecutively adjacent in $U$. The points $u_j$ have different colours, so they are different. We shall use this notion only for points $v$ that have colour $i$ or no colour, and then $v$ differs from all $u_j$. In general a coincidence $v=u_j$ is allowed.

**Claim.** Let $1\le i\le J$ and $v\in Q_i$. Then $v$ is not $i$-reachable with probability at most $(i-1)\xi$, where $\xi=(1-\kappa)^{\theta-J}\le\frac\varepsilon{64J}$.

Proof. The bound for $\xi$ follows from $1-\kappa\le e^{-\kappa}$ and the choice of $\theta$. For a set $Z$ of points we say that $v$ is $i$-reachable avoiding $Z$ if the points $u_j$ can be chosen outside $Z$. Let $\pi_i$ be the largest probability that $v$ is not $i$-reachable avoiding $Z$, over all $v\in Q_i$ and all sets $Z$ with at most $J-i$ points. So $\pi_1=0$. We show $\pi_i\le\xi+\pi_{i-1}$ for $2\le i\le J$. This proves the claim.

Let $w_1,w_2,\dots$ be the neighbours of $v$ in $Q_{i-1}\setminus Z$, in a fixed order. As $v$ is in $Q_i=\mathrm{heavy}(Q_{i-1})$, there are at least $\theta-J$ of them. With probability at most $\xi$ none of them has colour $i-1$. Otherwise let $w_r$ be the first one that has colour $i-1$. Given this event for a fixed $r$, the colours of different points are still independent. The points $w_1,\dots,w_{r-1}$ do not have colour $i-1$, and each of the other colours has become more probable for them. The point $w_r$ has colour $i-1$. All other points are as before.

If $w_r$ is $(i-1)$-reachable avoiding $Z\cup\lbrace w_r\rbrace$, then $v$ is $i$-reachable avoiding $Z$. This sufficient event depends only on the sets of points with colour $1,2,\dots,i-2$ outside $Z\cup\lbrace w_r\rbrace$, and it is preserved when these sets grow. For each of these points the probabilities of the colours $1,\dots,i-2$ did not decrease under the condition. So we can couple the conditional colouring with an unconditional one such that these sets are at least as large, and the conditional probability that the event fails is at most its unconditional probability to fail. This is at most $\pi_{i-1}$, as $Z\cup\lbrace w_r\rbrace$ has at most $J-(i-1)$ points. ∎

### 4.6 The end of the proof

For $i=1,2,\dots,J$ in this order, place every point of $Q_i$ that has colour $i$ and is $i$-reachable at depth $D+i$. Its parent is, for $i=1$, a neighbour in $T_0$ at depth $D$, and for $i\ge2$ a neighbour in $Q_{i-1}$ that has colour $i-1$ and is $(i-1)$-reachable. This neighbour has been placed at depth $D+i-1$. A point has only one colour, so it is placed at most once. This gives a tree $T$ that contains $T_0$, and all points of $T$ outside $T_0$ have a colour. A point of $Q_i$ without colour that is $i$-reachable hangs from $T$ at depth $D+i$.

We keep an edge of $F_1$ if both its ends have no colour and, moreover,

- both ends are $t$-reachable, if $F_1=U[P]$;
- its end in $X_0$ is $t$-reachable and its end in $Y_0$ is $(t+1)$-reachable, if $F_1=U[X_0,Y_0]$.

Recall that $P\subseteq X=Q_t$, $X_0\subseteq Q_t$, $Y_0\subseteq Q_{t+1}$ and $t+1\le2J_0\lt J$. An edge is lost with probability at most $2\zeta+2J\xi\le\frac\varepsilon{32}+\frac\varepsilon{32}=\frac\varepsilon{16}$. So for some outcome of the colouring we keep more than

$$\left(1-\frac\varepsilon{16}\right)\left(1+\frac\varepsilon2\right)n|F_1|\ge n|F_1|$$

edges. Let $F_2$ be the graph of the kept edges and their ends. Then $e(F_2)\gt n|F_2|$, and $F_2$ has no point in $T$. In the first case all points of $F_2$ hang at depth $D+t$. In the second case $F_2$ is bipartite, and its sides hang at the depths $D+t$ and $D+t+1$. We have $1\le D+t$ and

$$D+t+1\le a-1+2J_0\le n-J-1+2J_0=n-2 .$$

So Lemma C gives a $C_{2n}$ in $G$. This contradiction proves Theorem 4. ∎

**Remark.** The condition on the radius cannot be dropped: the graphs of Section 10 without $C_{2n}$ have almost $2n$ edges per point. The bound $n-1$ for the depths in Lemma C, on which the proof rests, cannot be raised to $n$: take a complete graph on $2n-1$ points and a further point $x$, and join $x$ to each of the $2n-1$ points by a path of length $n$, all these paths having only $x$ in common. The $2n-1$ points hang at depth $n$, and every cycle through $x$ has length at least $2n+1$, so there is no $C_{2n}$.

## 5. Counting edges in classes

**Lemma 5.** Let $H$ be a graph with $m\ge1$ points, let $r\ge1$ be an integer, $d\ge0$ and $0\lt\beta\lt1$. Suppose that the edges of $H$ are divided into parts such that every even cycle of $H$ of length at most $2r$ lies in one part, and that the edges of each part are oriented such that every point has at most $d$ outgoing edges in this part. Then

$$(1-\beta)e(H)\le m\left(d+2\left(\frac m\beta\right)^{2/r}\right) .$$

Liu, Yu and Zeng (Lemma 22.1) have this with the same weights, for all cycles of length at most $2r$ in place of the even ones and with $\beta=\frac12$. Odd cycles are the reason for case (ii) below.

Proof. Let $q=(\beta/m)^{1/r}$, so $0\lt q\lt1$. Let $\mathrm{dist}$ be the distance in $H$, and put $q^{\infty}=0$. For points $v,t$ let

$$S(v)=\sum_tq^{\mathrm{dist}(v,t)}\ge1,\qquad w(v,t)=\frac{q^{\mathrm{dist}(v,t)}}{S(v)},\qquad\text{so}\quad\sum_tw(v,t)=1 .$$

For every point $t$, which we call a target, fix a breadth-first search tree with root $t$ of the component of $t$. An oriented edge $u\to v$ and a target $t$ with $\mathrm{dist}(u,t)\lt r$ contribute the weight $w(u,t)$. For a fixed edge the targets with $\mathrm{dist}(u,t)\ge r$ have together at most the weight $mq^r=\beta$. So every edge contributes at least $1-\beta$ in total.

We book each contribution at an end of the edge. Fix the target $t$. If $u\ne t$ and the edge from $u$ to its parent lies in the same part as $uv$, book $w(u,t)$ at $u$. Otherwise book it at $v$.

What is booked at $u$ comes from outgoing edges of $u$ in one part, the part of the edge to the parent of $u$. This is at most $dw(u,t)$.

What is booked at $v$ comes from edges $u\to v$ of two kinds.

(i) $u$ is the parent of $v$. This holds in particular if $u=t$. There is at most one such $u$.

(ii) $u$ is not the parent of $v$. Then $u\ne t$, and the edge from $u$ to its parent lies in another part than $uv$. So $v$ is not the parent of $u$, and $v\ne t$. We claim that $\mathrm{dist}(v,t)=\mathrm{dist}(u,t)$ and that there is at most one such $u$.

Let $h=\mathrm{dist}(u,t)\le r-1$. Suppose first that $\mathrm{dist}(v,t)=h\pm1$. None of $u,v$ is the parent of the other, so none is an ancestor of the other. The tree paths from $u$ and $v$ to their lowest common ancestor form, together with $uv$, a cycle. Its length is even and at most $h+(h+1)+1\le2r$. It contains $uv$ and the edge from $u$ to its parent, which lie in different parts, a contradiction. So $\mathrm{dist}(v,t)=h$. Now let $u'\ne u$ be a second point of this kind. Then $u,u',v$ have the same distance $h$ from $t$. The tree paths from $u$ and $u'$ to their lowest common ancestor do not contain $v$. Together with the edges $uv$ and $u'v$ they form a cycle, whose length is even and at most $2h+2\le2r$. It contains $uv$ and the edge from $u$ to its parent, again a contradiction.

By the triangle inequality $S(u)\ge qS(v)$ for adjacent $u,v$. So $w(u,t)\le q^{-2}w(v,t)$ in case (i), where $\mathrm{dist}(u,t)=\mathrm{dist}(v,t)-1$, and $w(u,t)\le q^{-1}w(v,t)$ in case (ii).

Altogether at most $(d+q^{-2}+q^{-1})w(v,t)\le(d+2q^{-2})w(v,t)$ is booked at the point $v$ for the target $t$. We sum over all $t$ and all $v$ and get $(1-\beta)e(H)\le m(d+2q^{-2})$. ∎

## 6. Two lemmas on detours

Let $s=2n$, $p=2\lfloor s^{1/20}\rfloor$ and $b=10^6$. So $p$ is even and $s^{1/20}\le p\le2s^{1/20}$. We consider three families of graphs.

- Family 1: the cycles of length 40.
- Family 2: the cycles of length 42.
- Family 3: the connected graphs $M$ with at least one edge and with diameter at most 40 such that every edge of $M$ lies on a cycle of $M$ whose length is even and lies in the interval from $p+2$ to $2p+38$.

We say that a graph $H$ has detours if for every edge $uv$ of $H$, every set $Z$ of at most $b$ points other than $u$ and $v$, and every $i=1,2,3$, the graph $H$ without $Z$ contains a member of family $i$ that contains the edge $uv$.

**Lemma 6.** There is an absolute constant $c_2$ such that the following holds for all $n\ge2$ and $N\ge1$. Every graph $G$ with $N$ points and without $C_{2n}$ has a subgraph $H$ on the same points that has detours and satisfies

$$e(G)\le e(H)+c_2n^{1/10}N^{1/n}N .$$

For a graph $H$ we call two edges $e,f$ related if $e=f$ or if there is a chain $e=e_0,e_1,\dots,e_j=f$ of edges in which every two consecutive edges lie on a common even cycle of $H$ of length at most $s-800$. This is an equivalence relation. We call its classes simply classes. Every even cycle of length at most $s-800$ has all its edges in one class.

**Lemma 7.** There are absolute constants $c_3$ and $n_1$ such that the following holds for all $n\ge n_1$. Let $H$ be a graph without $C_{2n}$ that has detours. Then any two different edges of one class lie on a common cycle of $H$ of length less than $c_3n^{19/20}$. In particular, every point of a class has distance less than $c_3n^{19/20}$ in $H$ from every other point of the class.

Lemmas 6 and 7 are proved in Sections 8 and 9, in [the second part](proof-cycles-middle-2.md).

## 7. Proofs of Theorems 1 and 2

**Proof of Theorem 1.** $C$ is an absolute constant that may increase during the proof. Let $c_1$ be the constant of Theorem 4 and put

$$\varepsilon=c_1\left(\frac{\log 2n}n\right)^{1/5} .$$

Choose an absolute constant $n_2\ge n_1$, $n_2\ge800$, such that for all $n\ge n_2$ we have $\varepsilon\le\frac12$ and the following inequalities, which hold for large $n$:

$$c_3n^{19/20}\le n-c_1\varepsilon^{-2},\qquad \varepsilon^{-2/(n-400)}\le2,\qquad n^{800/(n-400)}\le2 .$$

The first one is possible because $c_1\ge1$ gives $\varepsilon^{-2}\le n^{2/5}$.

Suppose first that $n\lt n_2$ or $N\gt n^n$. By (2.1), $\mathrm{ex}(N,C_{2n})\le17nN^{1/n}N$. If $n\lt n_2$, this is at most $17n_2N^{2/n}N$. If $N\gt n^n$, then $n\lt N^{1/n}$, and it is at most $17N^{2/n}N$. So Theorem 1 holds in these cases.

Now let $n\ge n_2$ and $N\le n^n$, and let $G$ be a graph with $N$ points and without $C_{2n}$. Take $H$ from Lemma 6. Since $n^{1/10}N^{1/n}\le n^{1/5}+N^{2/n}$,

$$e(G)\le e(H)+C\left(n^{1/5}+N^{2/n}\right)N . \qquad(7.1)$$

Let $K$ be a class of $H$, regarded as a graph on the ends of its edges, and let $x$ be a point of $K$. By Lemma 7 all points of $K$ have distance at most $c_3n^{19/20}\le n-c_1\varepsilon^{-2}$ from $x$ in $H$. We have $\varepsilon^{-5}\log(2/\varepsilon)\le\frac{n}{c_1^5\log 2n}\log 2n\le\frac n{c_1}$, because $2/\varepsilon\le2n^{1/5}\le2n$ and $c_1\ge1$. So Theorem 4, applied to $H$ in place of $G$, gives $e(F)\le(1+\varepsilon)n|F|$ for every subgraph $F$ of $K$. Hence $K$ has an orientation with at most $d=\lceil(1+\varepsilon)n\rceil$ outgoing edges at every point.

The classes are parts as in Lemma 5 with $r=n-400$, since $2r=s-800$. We take $\beta=\varepsilon$ and get

$$(1-\varepsilon)e(H)\le N\left((1+\varepsilon)n+1+2\left(\frac N\varepsilon\right)^{2/(n-400)}\right) .$$

Here $\varepsilon^{-2/(n-400)}\le2$. Since $\frac2{n-400}-\frac2n=\frac{800}{n(n-400)}$ and $N\le n^n$, also $N^{2/(n-400)}\le n^{800/(n-400)}N^{2/n}\le2N^{2/n}$. So the last term in the bracket is at most $8N^{2/n}$. As $\varepsilon\le\frac12$, we have $\frac1{1-\varepsilon}\le1+2\varepsilon\le2$ and $(1+2\varepsilon)(1+\varepsilon)\le1+4\varepsilon$. Therefore

$$e(H)\le N\left(n+4\varepsilon n+2+16N^{2/n}\right)=nN+\left(4c_1n^{4/5}(\log 2n)^{1/5}+2+16N^{2/n}\right)N .$$

With (7.1) this proves Theorem 1. ∎

**Proof of Theorem 2.** We may assume $\varepsilon\le1$. Let $N=\lfloor(2+\varepsilon)kn\rfloor$, and suppose that the complete graph on $N$ points has a colouring with $k$ colours and without a $C_{2n}$ of one colour. Some colour has at least $\frac{N(N-1)}{2k}$ edges. As $N-1\ge(2+\varepsilon)kn-2$, this is at least $\left((1+\frac\varepsilon2)n-1\right)N$. By Theorem 1

$$\frac\varepsilon2n\le1+C\left(n^{4/5}(\log 2n)^{1/5}+N^{2/n}\right) . \qquad(7.2)$$

Let $n\ge(2+\delta)\log k/\log\log k$ and let $k\to\infty$. Then $n\to\infty$. We have $N\le3kn$, so $N^{2/n}\le(3n)^{2/n}k^{2/n}\le6k^{2/n}$, because $(3n)^{2/n}$ decreases for $n\ge2$. Further

$$k^{2/n}=e^{2(\log k)/n}\le e^{\frac2{2+\delta}\log\log k}=(\log k)^{2/(2+\delta)} .$$

Divided by $(2+\delta)\log k/\log\log k\le n$ this tends to 0. So the right side of (7.2) is $o(n)$, uniformly in $n$. This is a contradiction for all $k\ge k_0(\varepsilon,\delta)$. ∎

**Proof of the Corollary.** Let $n\ge(2+\delta)\log N/\log\log N$. In the same way $n\to\infty$ and $N^{2/n}\le(\log N)^{2/(2+\delta)}=o(n)$ as $N\to\infty$. So the first statement follows from Theorem 1. For the second one take $\lfloor N/(2n-1)\rfloor$ disjoint complete graphs on $2n-1$ points and some isolated points. They contain no $C_{2n}$ and have $(n-1)(2n-1)\lfloor N/(2n-1)\rfloor=(1+o(1))nN$ edges if $n\to\infty$ and $n/N\to0$. ∎

[Continue with the second part.](proof-cycles-middle-2.md)
