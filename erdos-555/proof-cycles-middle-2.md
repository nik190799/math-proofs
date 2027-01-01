# Cycles of length 2n down to n of order log k / log log k: detours and the lower bound

This is the second part of the page [Cycles of length 2n down to n of order log k / log log k: the constant 2](proof-cycles-middle.md), called the first part. It contains the proofs of Lemmas 6 and 7 (Sections 8 and 9), the proof of Theorem 3 (Section 10) and a description of the program (Section 11). The theorems, the credit to earlier work, the tools (Lemmas A and C) and the definitions are in the first part.

Worked out with the help of an AI assistant. No human expert has read this proof.

For convenience: $s=2n$, $p=2\lfloor s^{1/20}\rfloor$, so $s^{1/20}\le p\le2s^{1/20}$, and $b=10^6$. Family 1 consists of the cycles of length 40, family 2 of the cycles of length 42. Family 3 consists of the connected graphs $M$ with at least one edge and with diameter at most 40 such that every edge of $M$ lies on a cycle of $M$ whose length is even and lies in the interval from $p+2$ to $2p+38$. A graph $H$ has detours if for every edge $uv$ of $H$, every set $Z$ of at most $b$ points other than $u,v$ and every $i=1,2,3$, the graph $H$ without $Z$ contains a member of family $i$ that contains the edge $uv$.

## 8. Proof of Lemma 6

Lemma 6 says: every graph $G$ with $N$ points and without $C_s$ has a subgraph $H$ on the same points that has detours and satisfies $e(G)\le e(H)+c_2n^{1/10}N^{1/n}N$.

The ideas of this section are in Liu, Yu and Zeng: 8.1 is their Lemma 21.1 with 20 layers in place of 4, 8.2 is their Lemma 12.3, 8.3 and 8.4 are their Lemma 3.3. The change is that cycles of lengths 40 and 42 replace the cycles of length 4. This makes the exponent of $n$ in the error small.

### 8.1 Small graphs

Let $Q$ be a graph with $v$ points, $1\le v\le s$, that contains no member of family $i$ for one fixed $i$. We show

$$e(Q)\le340s^{1/10}v . \qquad(8.1)$$

For families 1 and 2 this follows from (2.1) with $2h=40$ or $2h=42$ in place of $2n$: $e(Q)\le20\left(v^{1/20}+16\right)v\le340s^{1/20}v$.

Now let $i=3$. Take a bipartite subgraph of $Q$ with at least half of the edges, and in it a nonempty subgraph $Q_1$ for which $\rho=e(Q_1)/|Q_1|$ is largest. So $\rho\ge e(Q)/(2v)$. Every set $A$ of points of $Q_1$ meets at least $\rho|A|$ edges of $Q_1$, because the other edges form a graph on $|Q_1|-|A|$ points, which has at most $\rho(|Q_1|-|A|)$ edges. We claim that $\rho\le8s^{1/10}$. This gives (8.1). Assume $\rho\gt0$.

Let $L_0,L_1,\dots$ be the breadth-first search levels in $Q_1$ from some point, and let $b_j=|L_0|+\dots+|L_j|$. As $Q_1$ is bipartite, all edges join consecutive levels. Write $e(L_i,L_{i+1})$ for the number of edges between two levels. Suppose first that

$$e(L_i,L_{i+1})\le2p(|L_i|+|L_{i+1}|)\qquad\text{for }0\le i\le19 . \qquad(8.2)$$

The edges that meet $L_0\cup\dots\cup L_{j-1}$ lie between $L_i$ and $L_{i+1}$ with $i\le j-1$. So $\rho b_{j-1}\le4pb_j$ for $1\le j\le20$, and $(\rho/4p)^{20}\le b_{20}\le v\le s$. Hence $\rho\le4ps^{1/20}\le8s^{1/10}$.

Now suppose that (8.2) fails for some $i$. Then $1\le i\le19$, since the edges between $L_0$ and $L_1$ form a star. We construct a member of family 3 in $Q$, a contradiction. In the graph of the edges between $L_i$ and $L_{i+1}$ delete points of degree at most $2p$ as long as there are any. This removes at most $2p(|L_i|+|L_{i+1}|)$ edges, so a nonempty graph with all degrees at least $2p+1$ is left. In it there is a path $\Pi$ with $2p$ edges that starts in $L_i$: we can always go on to a new point. Let $x_0,x_1,\dots,x_p$ be its points in $L_i$, in this order. So $x_0$ and $x_p$ are its ends, and $x_j$ and $x_{j'}$ have distance $2|j-j'|$ on $\Pi$.

Take the breadth-first search tree of $Q_1$, and let $z$ be the lowest common ancestor of $x_0,\dots,x_p$ in it. Let $\Sigma$ be the union of the tree paths from the points $x_j$ to $z$. All points of $\Sigma$ other than the $x_j$ lie in levels below $i$, so $\Sigma$ meets $\Pi$ exactly in the points $x_j$. Let $M=\Pi\cup\Sigma$. This graph is connected. Every point of $\Pi$ is some $x_j$ or adjacent to some $x_j$, and every point of $\Sigma$ has distance at most $i\le19$ from $z$. So every point of $M$ has distance at most 20 from $z$, and the diameter is at most 40.

Every edge of $M$ lies on an even cycle as required:

- The path $\Pi$ and the tree path between $x_0$ and $x_p$ form a cycle. Its length is $2p+2h$ with $1\le h\le i\le19$. It contains all edges of $\Pi$.
- Let $f$ be an edge of $\Sigma$. Without $f$ the tree $\Sigma$ has two components. Each contains some $x_j$: the lower one because $f$ lies on a tree path from some $x_j$ to $z$, and the upper one because the points $x_j$ lie below at least two different children of $z$. If $f$ separates $x_0$ from $x_p$, the cycle above contains $f$. Otherwise some $x_j$ is separated by $f$ from both. Let $x$ be that one of $x_0,x_p$ that is farther from $x_j$ on $\Pi$. The part of $\Pi$ between $x_j$ and $x$ has between $p$ and $2p$ edges. Together with the tree path between $x_j$ and $x$, which contains $f$, it forms a cycle with length from $p+2$ to $2p+38$.

All these lengths are even since $Q_1$ is bipartite. So $M$ belongs to family 3. This proves (8.1).

### 8.2 Deleting edges without detours

Start with $G$. As long as there are an edge $e=uv$ of the current graph, a number $i$ and a set $Z_e$ of at most $b$ points other than $u,v$ such that $Z_e$ meets every member of family $i$ in the current graph that contains $e$, delete $e$ and put it in a graph $G_i$. Let $H$ be the graph that is left. By construction $H$ has detours, and $e(G)=e(H)+e(G_1)+e(G_2)+e(G_3)$.

Let $Y$ be a subgraph of $G_i$ with $1\le|Y|\le s$. Pick every point of $G$ independently with probability $\pi=\frac1{2b}$. Let $Y_1$ be the graph whose points are the picked points of $Y$ and whose edges are those edges $e$ of $Y$ for which both ends are picked and no point of $Z_e$ is picked. Then $Y_1$ contains no member of family $i$. Suppose that $M$ is one, and let $e$ be the edge of $M$ that was deleted first. Just before that, all edges of $M$ were present, so $Z_e$ meets $M$. But all points of $M$ are picked and no point of $Z_e$ is picked, a contradiction. By (8.1), $e(Y_1)\le340s^{1/10}|Y_1|$, which also holds if $Y_1$ is empty. We take expectations. As $Z_e$ does not contain the ends of $e$,

$$\pi^2(1-\pi)^be(Y)\le340s^{1/10}\pi|Y| .$$

Here $(1-\pi)^b\ge1-b\pi=\frac12$. So

$$e(Y)\le\lambda|Y|\quad\text{with}\quad\lambda=1360bs^{1/10}\qquad\text{for all }Y\subseteq G_i\text{ with }1\le|Y|\le s . \qquad(8.3)$$

### 8.3 From small to large subgraphs

Let $\lambda\ge1$, and let $Q$ be a graph that contains no cycle with a chord of length at least $s$. Suppose that $e(Y)\le\lambda|Y|$ for every subgraph $Y$ of $Q$ with $1\le|Y|\le s$. Then $e(Q)\le3\lambda|Q|$.

Proof. We remove points step by step and lose at most $3\lambda$ edges per removed point. The hypotheses remain true for the graph that is left. If some point has degree at most 2, remove it. Otherwise all degrees are at least 3. Take a longest path $v_0v_1\dots v_l$. We use rotations (Pósa). If a path with the points of the longest path starts in $v_0$ and ends in $u$, and if $uw$ is an edge, where $w$ lies on the path and is followed by $w^+\ne u$, then delete the edge $ww^+$ and insert the edge $uw$. This gives a path from $v_0$ to $w^+$ with the same points. Let $R$ be the set of all ends, other than $v_0$, of the paths that arise from the given one by repeated rotations; so $v_l\in R$. All these paths are longest paths. So all neighbours of points in $R$ lie on the path. Let $\partial R$ be the set of points outside $R$ that have a neighbour in $R$.

(i) $|\partial R|\le2|R|$. Let $w\in\partial R$ be adjacent to $u\in R$. We show that one of the neighbours of $w$ on the original path is in $R$. Suppose not. When a rotation deletes an edge, one of its ends becomes the new end of the path, and so lies in $R$. So no edge of the original path at $w$ is ever deleted. Take the path from $v_0$ to $u$ that arises by rotations. The neighbour of $w$ on it in the direction of $u$ is then one of the neighbours of $w$ on the original path. It is $u$ itself, or it becomes an end by the rotation with the edge $uw$. So it is in $R$, a contradiction. Each point of $R$ has at most two neighbours on the original path, which gives (i).

(ii) Let $v_i$ be the point of $R\cup\partial R$ with the smallest index. All paths that arise by rotations start with $v_0,v_1,\dots,v_i$. This is true at the beginning. In a rotation the point $w$ is adjacent to a point of $R$, so $w\in R\cup\partial R$. So $w$ is not one of $v_0,\dots,v_{i-1}$, and the part of the path up to $v_i$ remains. Further $v_i\notin R$: a path that starts with $v_0,\dots,v_i$ and ends in $v_i$ would have only these points, so $i=l$, but $v_l$ has neighbours with smaller index, and they are in $R\cup\partial R$. So $v_i$ is in $\partial R$ and has a neighbour $u\in R$. Take a path from $v_0$ to $u$ that arises by rotations, and close its part from $v_i$ to $u$ by the edge $uv_i$. This cycle contains all points of the path except $v_0,\dots,v_{i-1}$, so it contains $R\cup\partial R$. It contains $u$ and all neighbours of $u$, of which there are at least three. So it has a chord at $u$. By hypothesis its length is less than $s$. Hence $|R\cup\partial R|\lt s$.

All edges that meet $R$ lie in the subgraph on $R\cup\partial R$. So there are at most $\lambda|R\cup\partial R|\le3\lambda|R|$ of them. Remove $R$ and continue. ∎

### 8.4 The deleted graphs have few edges

Let $J=G_i$ for one $i$, with $e(J)\gt0$. Take a bipartite subgraph of $J$ with at least half of the edges, and in it a nonempty subgraph $J_1$ for which $\rho=e(J_1)/|J_1|$ is largest, so $\rho\ge e(J)/(2N)$. As in 8.1, every set $A$ of points of $J_1$ meets at least $\rho|A|$ edges of $J_1$. Let $L_0,L_1,\dots$ be the breadth-first search levels in $J_1$ from some point, with a breadth-first search tree, and $b_j=|L_0|+\dots+|L_j|$.

Let $0\le i\le n-1$. Then the graph of the edges between $L_i$ and $L_{i+1}$ contains no cycle with a chord of length $m\ge2n$. (This observation is due to Pikhurko.) For $i=0$ it is a star. Let $i\ge1$, and suppose that $\Gamma$ is such a cycle with a chord. Then $\Gamma$ is bipartite, and one side consists of its points in $L_i$. There are at least two of them. Let $z$ be their lowest common ancestor in the tree, and $h=i-j$, where $L_j$ is the level of $z$. So $1\le h\le i\le n-1$. Colour those points of $\Gamma$ in $L_i$ that lie below one fixed child of $z$ red and all other points of $\Gamma$ blue. We choose the child such that there is a red point. The red points are a nonempty proper subset of one side of $\Gamma$. Let $\ell=2n-2h$, so $2\le\ell\le2n-2\le m-1$, and $\ell$ is even. By Lemma A there is a path in $\Gamma$ with $\ell$ edges from a red to a blue point. Its ends are on the same side, so both are in $L_i$, and they lie below different children of $z$. The tree paths from them to $z$ have $h$ edges each and meet only in $z$, and their other points are in levels below $i$. So we get a cycle of length $\ell+2h=2n$ in $G$, a contradiction.

By (8.3) and 8.3 we get $e(L_i,L_{i+1})\le3\lambda(|L_i|+|L_{i+1}|)$ for $0\le i\le n-1$. As in 8.1, $\rho b_{j-1}\le6\lambda b_j$ for $1\le j\le n$. So $(\rho/6\lambda)^n\le b_n\le N$ and $\rho\le6\lambda N^{1/n}$. Hence $e(J)\le2\rho N\le12\lambda N^{1/n}N$. This holds for $i=1,2,3$, and $\lambda$ is a constant times $n^{1/10}$. This proves Lemma 6. ∎

## 9. Proof of Lemma 7

In this section $n$ is sufficiently large, that is, larger than an absolute constant. $H$ is a graph that has detours and contains no $C_s$. We use the constants

$$\gamma=10^{-8},\quad c_4=\frac6\gamma,\quad \sigma=c_4s^{19/20},\quad c_5=\frac9\gamma+12,\quad \omega=c_5\sigma .$$

We show that any two different edges of one class lie on a common cycle of length less than $\omega$. This is Lemma 7 with $c_3=2c_4c_5$; the last sentence of Lemma 7 follows, since two points of a class are ends of edges of the class.

Liu, Yu and Zeng treat bipartite $H$ in their Section 5 and Lemma 23.1. New here is that odd cycles are allowed in this argument: the parity types below, and Claim 10. To choose the arc of an odd cycle that gives the wanted parity, as in Claim 10, is an idea that they use in another setting (proof of their Lemma 13.1).

### 9.1 Shortest cycles can be lengthened

Let $e\ne f$ be edges of $H$. Let $\Gamma$ be a shortest cycle through $e$ and $f$, or a shortest even cycle through $e$ and $f$. Without $e$ and $f$ it consists of two paths $A=a_0a_1\dots a_m$ and $B=b_0b_1\dots b_{m'}$ with $e=a_0b_0$ and $f=a_mb_{m'}$. We call them arms and choose the names such that $m\ge m'$. So $|\Gamma|=m+m'+2$.

**Claim 8.** If $m\ge2000$, then for at least $\gamma m$ numbers $i$ with $\frac m2\le i\lt m$ there are subgraphs $D_i$ of $H$, which we call gadgets, such that different gadgets have no common point, $D_i$ meets $\Gamma$ exactly in the points $a_i$ and $a_{i+1}$, and $D_i$ contains three cycles through the edge $a_ia_{i+1}$: one of length 40, one of length 42, and one whose length is even and lies in the interval from $p+2$ to $2p+38$.

Proof. **Links.** A link is a path in $H$ between two different points of $\Gamma$ that has no inner point on $\Gamma$ and is not an edge of $\Gamma$. Let $t$ be its length. Chords of $\Gamma$ are links with $t=1$. The type of a link is the parity of $|j-i|+t$ if its ends are $a_i,a_j$ or $b_i,b_j$, and the parity of $i+j+t$ if its ends are $a_i,b_j$. We call the link even or odd accordingly.

If we replace parts of the arms by links such that a cycle through $e$ and $f$ results, and if the length changes by an even number, then the new cycle is not shorter than $\Gamma$. This holds for both meanings of $\Gamma$. It gives four inequalities.

(L1) An even link of length $t$ with ends $a_i,a_j$, $i\lt j$, satisfies $j-i\le t$. The same holds for $B$.

(L2) Let two links without common points have lengths $t,t'$ and the same type, and ends $a_i,b_j$ and $a_{i'},b_{j'}$ with $i\lt i'$ and $j\gt j'$. Then $(i'-i)+(j-j')\le t+t'$. For the new cycle runs through $a_0,\dots,a_i$, the first link, $b_j,\dots,b_{m'}$, the edge $f$, $a_m,\dots,a_{i'}$, the second link, $b_{j'},\dots,b_0$, and the edge $e$.

(L3) Let two odd links without common points have lengths $t,t'$ and ends $a_i,a_j$ and $a_{i'},a_{j'}$ with $i\lt i'\lt j\lt j'$. Then $(i'-i)+(j'-j)\le t+t'$. For we can go along $A$ from $a_0$ to $a_i$, over the first link to $a_j$, backwards along $A$ to $a_{i'}$, over the second link to $a_{j'}$, and on to $a_m$.

(L4) Let two odd links have lengths $t,t'$ and ends $a_i,a_j$ and $a_{i'},a_{j'}$ with $i\lt j\le i'\lt j'$, and no common points except $a_j$ if $j=i'$. Then $(j-i)+(j'-i')\le t+t'$. For we can replace both parts of $A$.

In each case the change of the length is the difference of the two sides of the inequality, and it is even by the assumption on the types.

**Contacts.** Let $w$ be a point of $H$. For $y\ne w$ on $\Gamma$ consider the paths from $w$ to $y$ that have no inner point on $\Gamma$ and are not an edge of $\Gamma$. If there are any, let $d_w(y)$ be the smallest length of such a path, and call $y$ a contact of $w$ at level $t$ for every $t\ge d_w(y)$. Fix a breadth-first search tree with root $w$ in the graph that arises from $H$ by deleting all points of $\Gamma$ other than $w$. For each contact $y$ we fix a shortest path as above that runs in this tree up to its last edge. It exists, since the last point before $y$ on a shortest path can be reached in the tree equally fast. We call it the path of $y$.

If $w$ is on $\Gamma$, then the contacts of $w$ fall into branches: $y$ and $y'$ are in the same branch if their paths start with the same edge to a point outside $\Gamma$. If the path of $y$ is a single edge, then $y$ forms a branch of its own. The paths of two contacts in different branches have only $w$ in common.

Let $y,y'$ be two contacts of $w$ at level $t$ on the same arm, with indices $j,j'$ such that $j+d_w(y)\equiv j'+d_w(y')$ modulo 2. Let $w$ be outside $\Gamma$, or let $w$ be on $\Gamma$ and $y,y'$ in the same branch. Then the two paths contain a path between $y$ and $y'$ with at least one inner point, without inner points on $\Gamma$, with length at most $2t$ and of the same parity as $d_w(y)+d_w(y')$. This is an even link, and (L1) gives $|j-j'|\le2t$. There are two arms and two parities. So

(9.1) a point outside $\Gamma$ has at most $4(2t+1)$ contacts at level $t$, and each branch at a point of $\Gamma$ contains at most $4(2t+1)$ contacts at level $t$.

**Exceptional points.** Let $w=a_i$. The path of a contact $y$ is a link, and the type of $y$ is the type of this link. If $y$ is an even contact at level $t$ on $A$, then by (L1) its index differs from $i$ by at most $t$. So there are at most $2t$ of them. The other contacts are of four kinds: odd contacts $a_j$ with $j\gt i$, odd contacts $a_j$ with $j\lt i$, even contacts on $B$, and odd contacts on $B$. Let $K=3000$. We call $a_i$ exceptional if for some $t$ with $1\le t\le80$ it has at least $K(t+1)$ contacts of one of these four kinds at level $t$. For each exceptional $a_i$ fix such a number $t_i$ and such a kind, and let $Y_i$ be the set of all contacts of this kind at level $t_i$.

Order $Y_i$ by the index on the arm. Let the low quarter consist of the $\lceil|Y_i|/4\rceil$ points with the smallest indices, and the high quarter of the $\lceil|Y_i|/4\rceil$ points with the largest indices. Let $\mathrm{lo}(i)$ be the largest index in the low quarter and $\mathrm{hi}(i)$ the smallest index in the high quarter. Then $\mathrm{hi}(i)-\mathrm{lo}(i)\ge\frac{|Y_i|}2-1\ge\frac K2(t_i+1)-1$. Let $I_i$ be the interval from $\mathrm{lo}(i)+t_i$ to $\mathrm{hi}(i)-t_i$. Its length is at least $\frac K2(t_i+1)-1-2t_i\ge\frac K2$.

We show that for exceptional points of one kind these intervals have no common inner points. Let $i\lt i'$ be exceptional of the same kind.

(9.2) Let $y$ be a point of $Y_i$, and let one quarter of $Y_{i'}$ be given. Then there is a point $y'\ne y$ in this quarter such that the paths of $y$ and $y'$, which start in $a_i$ and $a_{i'}$, have no common inner points.

Indeed, by (9.1) the quarter meets at least

$$\frac{K(t_{i'}+1)/4}{4(2t_{i'}+1)}\ge\frac K{32}\gt93$$

branches at $a_{i'}$. The path of $y$ has at most 79 inner points. Each of them lies on the paths of at most one branch, and $y$ belongs to at most one branch. So at least one branch that the quarter meets is different from all these, and we take $y'$ in it.

Contacts on $B$. Take $y=b_j$ in the high quarter of $Y_i$ and $y'=b_{j'}$ in the low quarter of $Y_{i'}$ as in (9.2). The two links have no common points. If $j\gt j'$, then (L2) gives $j-j'\le t_i+t_{i'}$, and this holds trivially if $j\le j'$. So $\mathrm{hi}(i)\le j\le j'+t_i+t_{i'}\le\mathrm{lo}(i')+t_i+t_{i'}$. Hence $I_i$ lies to the left of $I_{i'}$.

Odd contacts $a_j$ with larger index. Take $y=a_j$ in the low quarter of $Y_i$ and $y'=a_{j'}$ in the high quarter of $Y_{i'}$ as in (9.2). We claim $j'\le j+t_i+t_{i'}$. This is trivial for $j'\le j$. Let $j'\gt j$. If $i'\lt j$, then $i\lt i'\lt j\lt j'$, and (L3) gives the claim. If $i'\ge j$, then $i\lt j\le i'\lt j'$, the links have no common points except $a_j$ if $j=i'$, and (L4) gives $j'-i'\le t_i+t_{i'}\le160$. But all points of $Y_{i'}$ have an index larger than $i'$, and at least $\frac34|Y_{i'}|-1\gt160$ of them lie below the high quarter. So $j'-i'\gt160$, a contradiction. The claim gives $\mathrm{hi}(i')\le j'\le j+t_i+t_{i'}\le\mathrm{lo}(i)+t_i+t_{i'}$. Hence $I_{i'}$ lies to the left of $I_i$.

Odd contacts $a_j$ with smaller index. This is the previous case after the directions of both arms and the roles of $e$ and $f$ are reversed.

All intervals $I_i$ lie in the interval from 0 to $m$, because $m'\le m$. So there are at most $\frac{2m}K$ exceptional points of each kind, and at most $\frac{8m}K=\frac m{375}$ exceptional points on $A$.

**Gadgets.** There are at least $\frac m2-1$ numbers $i$ with $\frac m2\le i\lt m$. For at most $\frac{2m}{375}$ of them one of $a_i,a_{i+1}$ is exceptional. As $m\ge2000$, at least $\frac m3$ of these numbers are left. Let $i$ be one of them, $u=a_i$ and $v=a_{i+1}$. Let $Z$ be the set of those points $y$ of $\Gamma$ other than $u,v$ that can be reached from $u$ by a path of length at most 40 in $H$ all of whose inner points are outside $\Gamma$ or equal to $v$. After its last visit to $u$ or $v$ such a path is an edge of $\Gamma$ or a link. So $y$ is one of at most two neighbours of $u$ and $v$ on $\Gamma$, or a contact of $u$ or $v$ at level 40. Since $u$ and $v$ are not exceptional,

$$|Z|\le2+2(2\cdot40+4\cdot41K)=984162\le b .$$

As $H$ has detours, there are members $M_1,M_2,M_3$ of the families 1, 2, 3 that contain the edge $uv$ and have no point in $Z$. They have diameter at most 40. Suppose that one of them contains a point of $\Gamma$ other than $u,v$. Then a shortest path in it from $u$ to the set of these points has length at most 40, and its last point is in $Z$, a contradiction. So $D_i=M_1\cup M_2\cup M_3$ meets $\Gamma$ exactly in $u$ and $v$, and it contains the three cycles.

It remains to choose disjoint gadgets. Suppose that $D_i$ and $D_{i'}$ have a common point, where $i'\ge i+2$. Then there is a path of length at most 80 from $a_i$ to $a_{i'}$ in $D_i\cup D_{i'}$. This graph meets $\Gamma$ only in $a_i,a_{i+1},a_{i'},a_{i'+1}$. The path contains a part from one of $a_i,a_{i+1}$ to one of $a_{i'},a_{i'+1}$ without inner points on $\Gamma$. This is an edge of $\Gamma$, and then $i'=i+2$, or a link of length at most 80. So $i'\le i+2$, or one of $a_{i'},a_{i'+1}$ is a contact of $a_i$ or $a_{i+1}$ at level 80. These two points are not exceptional. So for each $i$ there are at most $4(2\cdot80+4\cdot81K)+2\lt4\cdot10^6$ numbers $i'\gt i$ for which $D_i$ and $D_{i'}$ have a common point. Go through the numbers $i$ in increasing order, choose the first one that is left, and discard those that are in conflict with it. This gives at least $\frac m3/(4\cdot10^6+1)\ge\gamma m$ gadgets, no two of which have a common point. ∎

**Claim 9.** Let $\Gamma'$ be an even cycle in $H$ of length at most $s-800$. Suppose that at least $2s^{19/20}$ edges $uv$ of $\Gamma'$ have gadgets, that is, subgraphs that meet $\Gamma'$ exactly in $u$ and $v$ and contain three cycles through $uv$ as in Claim 8, and that no two of these gadgets have a common point. If $n$ is large, then $H$ contains a $C_s$.

Proof. We can replace the edge $uv$ of $\Gamma'$ by the rest of a cycle of length $\ell$ through $uv$ in its gadget. This makes $\Gamma'$ longer by $\ell-2$, that is by 38, by 40, or by an even number in the interval from $p$ to $2p+36$. We can do this independently at different gadgets. Using $j$ gadgets with the numbers 38 and 40, we get every even number from $38j$ to $40j$. For $j\ge18$ we have $38(j+1)\le40j+2$, so there are no gaps between the intervals for $j$ and $j+1$. So with $g=p+40$ gadgets we get every even number from 800 to $40g$. This range has length $40g-800=40p+800\ge2p+36$. So if we add one more gadget, which can add a number $\beta$ with $p\le\beta\le2p+36$, then the range grows at its upper end by $\beta\ge p$, without gaps. For large $n$ there are at least $2s^{19/20}-g\ge s^{19/20}$ further gadgets, and $p\ge s^{1/20}$. So we get every even number from 800 to $s$. The number $s-|\Gamma'|$ is among them. ∎

**Consequence.** Let $n$ be large. Then

(9.3) for no two edges $e\ne f$ does a shortest even cycle through $e$ and $f$ have a length in the interval from $\sigma$ to $s-800$;

(9.4) for no two edges $e\ne f$ does a shortest cycle through $e$ and $f$ have an even length in the interval from $\sigma$ to $s-800$.

Indeed, such a cycle $\Gamma$ has an arm with $m\ge\frac{\sigma-2}2\ge\frac{\sigma}3\ge2000$. By Claim 8 there are at least $\gamma m\ge\frac\gamma3c_4s^{19/20}=2s^{19/20}$ gadgets without common points. By Claim 9 there is a $C_s$ in $H$, a contradiction.

### 9.2 Odd cycles

**Claim 10.** Let $n$ be large. Let the edge $e$ lie on an odd cycle $\Gamma_1$ of length less than $2\sigma$, and let $f\ne e$ be an edge. Then the length of a shortest cycle through $e$ and $f$ is not an odd number in the interval from $\omega$ to $2\omega$.

Proof. Suppose that $\Gamma$ is a shortest cycle through $e$ and $f$ and that its length is an odd number in this interval. Let $A,B$ be its arms as in 9.1, with the points $a_i$ and $b_j$ and $m\ge m'$. The edge $f$ is not on $\Gamma_1$, since $|\Gamma_1|\lt2\sigma\le \omega$. The points $a_0$ and $b_0$ are the ends of $e$, so they lie on $\Gamma_1$. Let $\alpha$ be the largest index with $a_\alpha$ on $\Gamma_1$, and $\beta$ the largest index with $b_\beta$ on $\Gamma_1$. Let $\Pi$ be the path that consists of $a_\alpha,a_{\alpha+1},\dots,a_m$, the edge $f$, and $b_{m'},\dots,b_{\beta+1},b_\beta$. Only its ends lie on $\Gamma_1$.

First, $\alpha+\beta\lt2\sigma$. The path $\Gamma_1$ without $e$ joins the points $a_0$ and $b_0$ and contains $a_\alpha$ and $b_\beta$. So it contains two paths without common points that join the points $a_0,b_0$ to the points $a_\alpha,b_\beta$, in some order. Together with $e$ and $\Pi$ they form a cycle through $e$ and $f$ of length at most $|\Gamma_1|+(m-\alpha)+1+(m'-\beta)$. It is not shorter than $|\Gamma|=m+m'+2$. So $\alpha+\beta\le|\Gamma_1|-1\lt2\sigma$.

The ends of $\Pi$ divide $\Gamma_1$ into two arcs. As $|\Gamma_1|$ is odd, the lengths of the arcs have different parity. So $\Pi$ forms an even cycle $\Gamma'$ with one of them. Its length is at most $|\Gamma|+|\Gamma_1|\le2\omega+2\sigma\le s-800$ for large $n$.

By Claim 8 for $\Gamma$ there are at least $\gamma m$ gadgets without common points at edges $a_ia_{i+1}$ with $i\ge\frac m2$. Here $m\ge\frac{\omega-2}2\ge\frac{\omega}3$, so $i\ge\frac{c_5\sigma}6\ge2\sigma\gt\alpha$. So these edges lie on $\Pi$ and on $\Gamma'$. The cycle $\Gamma_1$ has fewer than $2\sigma$ points, and each of them lies in at most one of the gadgets. Omit the gadgets that contain a point of $\Gamma_1$. The others meet $\Gamma'\subseteq\Gamma\cup\Gamma_1$ exactly in the ends of their edges. Their number is at least

$$\gamma m-2\sigma\ge\left(\frac{\gamma c_5}3-2\right)\sigma\ge \sigma\ge2s^{19/20} .$$

By Claim 9 there is a $C_s$ in $H$, a contradiction. ∎

### 9.3 End of the proof

Let $e\ne f$ be edges of one class. Take a chain $e=e_0,e_1,\dots,e_j=f$ as in the definition with the smallest possible $j$. So its edges are different. Any two consecutive edges of the chain lie on a common even cycle of length at most $s-800$. So a shortest even cycle through them has length less than $\sigma$, by (9.3).

For $1\le i\le j$ let $\mu(i)$ be the length of a shortest cycle through $e$ and $e_i$. We show that these cycles exist and that

$$\mu(1)\lt \sigma,\qquad\mu(i+1)\lt\mu(i)+\sigma . \qquad(9.5)$$

(Compare the passage on cycles through two prescribed edges in Section 5.1 of Liu, Yu and Zeng.) The first statement is clear. Let $\Gamma$ be a shortest cycle through $e$ and $e_i$, and let $\Gamma_2$ be an even cycle through $e_i$ and $e_{i+1}$ of length less than $\sigma$. If $e_{i+1}$ lies on $\Gamma$, then $\mu(i+1)\le\mu(i)$. Otherwise consider the arc of $\Gamma_2$ that contains $e_{i+1}$, has its ends on $\Gamma$ and has no inner point on $\Gamma$. It exists and has two different ends, since both ends of $e_i$ are on $\Gamma$ and on $\Gamma_2$. It does not contain $e_i$. So its length is less than $\sigma$. Its ends divide $\Gamma$ into two arcs. Replace the one that does not contain $e$ by the arc of $\Gamma_2$. This gives a cycle through $e$ and $e_{i+1}$ of length less than $\mu(i)+\sigma$.

Suppose that $\mu(i)\ge \omega$ for some $i$, and take the smallest such $i$. By (9.5), $\omega\le\mu(i)\lt \omega+\sigma\le2\omega$, and this is at most $s-800$ for large $n$. By (9.4) $\mu(i)$ is odd. Now let $i'$ be the smallest index with $\mu(i')\ge \sigma$. Then $\sigma\le\mu(i')\lt2\sigma$ by (9.5), and $\mu(i')$ is odd by (9.4). So $e$ lies on an odd cycle of length less than $2\sigma$. This contradicts Claim 10 with $f=e_i$. So $\mu(i)\lt \omega$ for all $i$, in particular for $e_j=f$. This proves Lemma 7. ∎

## 10. Proof of Theorem 3

Copies of points in graphs without short cycles were used before for this purpose, by Naor and Verstraëte (A note on bipartite graphs without 2k-cycles, Combin. Probab. Comput. 14 (2005), 845–849, Theorem 4), by He (A new upper bound on extremal number of even cycles, Electron. J. Combin. 28 (2021), introduction), and by Liu, Yu and Zeng (Lemma 10.1). The splitting in Lemma 12 is a well known idea for graphs given by equations (Lazebnik and Woldar, J. Graph Theory 38 (2001), 65–86). The use of traces in Lemma 14 goes back to Lubotzky, Phillips and Sarnak (Combinatorica 8 (1988), 261–277) and to Margulis (Combinatorica 2 (1982), 71–78). We need only a simple case and prove it.

**Systems.** Let $n\ge2$ be fixed. A system with $x$ points and $M$ lines per class is a set $X$ with $x$ elements, called points, together with two maps $F_1,F_2$ from $X$ to $\mathbb Z_M$ such that the following bipartite graph $\Lambda$ has no cycle of length at most $2n$. Its sides are $X$ and the set of the $2M$ lines $(i,l)$ with $i\in\lbrace1,2\rbrace$ and $l\in\mathbb Z_M$, and a point $P$ is joined to the two lines $(1,F_1(P))$ and $(2,F_2(P))$.

We may delete points from a system, and we may add lines without points. From $u$ disjoint copies of a system with $x$ points and $M$ lines per class we get a system with $ux$ points and $uM$ lines per class.

**Lemma 11.** Replace every line of a system by $n-1$ copies, each joined to the same points as the line. The new bipartite graph contains no $C_{2n}$.

Proof. A $C_{2n}$ consists of $n$ different points and $n$ different copies of lines, in alternating order. Replacing the copies by their lines we get a closed walk of length $2n$ in $\Lambda$, which visits each of the $n$ points once. The edges of this walk form a connected graph with at most $2n$ edges. A cycle in it would have length at most $2n$. So it is a tree. Suppose that the walk comes to some point $P$ from a line $l'$ and leaves it to a line $l\ne l'$. The rest of the walk goes from $l$ to $l'$ in the tree, so it passes through $P$ a second time, a contradiction. So the lines before and after each point are equal, and all lines on the walk are equal. But a line has only $n-1$ copies. ∎

**Lemma 12.** Let a system with $x$ points and $M$ lines per class be given, and let $Y$ be a set with $2(n-1)M$ elements. Then the complete bipartite graph with sides $X$ and $Y$ can be coloured with $M$ colours without a $C_{2n}$ of one colour.

Proof. Let $Y$ consist of the triples $(i,l,r)$ with $i\in\lbrace1,2\rbrace$, $l\in\mathbb Z_M$ and $1\le r\le n-1$. Give the edge between $P$ and $(i,l,r)$ the colour $l-F_i(P)\in\mathbb Z_M$. In colour $c$ the point $P$ is joined to the elements $(i,F_i(P)+c,r)$. After renaming $l$ as $l-c$ this is the graph of Lemma 11. ∎

**Lemma 13.** Let $g\ge2$ and $y=2(n-1)M$, and suppose that there is a system with $(g-1)y$ points and $M$ lines per class. Then the complete graph on $2gy$ points can be coloured with $(g+2)M+1$ colours without a $C_{2n}$ of one colour.

Proof. Divide the points into $g$ groups, and each group $i$ into two halves $V(i,0)$ and $V(i,1)$ with $y$ points each. Group $i$ gets $M$ colours of its own. Consider two groups $i\lt j$. The edges between $V(i,0)$ and $V(j,0)$ and those between $V(i,1)$ and $V(j,1)$ are assigned to group $i$. The edges between $V(j,0)$ and $V(i,1)$ and those between $V(j,1)$ and $V(i,0)$ are assigned to group $j$. So group $i$ has to colour all edges between $V(i,0)$ and a set $X_0$, and all edges between $V(i,1)$ and a set $X_1$. Here $X_0$ contains one half of every other group, and $X_1$ the other half. So $X_0$ and $X_1$ have $(g-1)y$ points each and no common point. Apply Lemma 12 twice, with the same $M$ colours. The two complete bipartite graphs have no common point, so there is no $C_{2n}$ of one colour.

The edges inside the groups are coloured with $2M+1$ further colours, the same ones in each group. This is possible, because a group has $2y=2(2M+1-1)(n-1)$ points, and the complete graph on $2(k'-1)(n-1)$ points has a colouring with $k'$ colours without a $C_{2n}$ of one colour for every $k'\ge2$ (Proposition 3 of [proof-cycles-long.md](proof-cycles-long.md), proved there in Section 10). ∎

**Lemma 14.** Let $q$ be a prime power and $h\ge1$ an integer with $n\lt4h$. Then there is a system with $qM$ points and $M$ lines per class for some $M\le q^{3h-1}$.

Proof. Let $\varphi$ be an irreducible polynomial of degree $h$ over the field $\mathbb F_q$, different from the polynomial $x$. (For $h=1$ take $x-1$.) Let $\mathbb K=\mathbb F_q[x]/(\varphi)$, a field with $q^h$ elements, and let $X$ be the group $\mathrm{SL}(2,\mathbb K)$. It has $q^{3h}-q^h$ elements. Consider the two subgroups

$$U_1=\left\lbrace\begin{pmatrix}1&\tau\cr0&1\end{pmatrix}:\tau\in\mathbb F_q\right\rbrace,\qquad U_2=\left\lbrace\begin{pmatrix}1&0\cr\tau x&1\end{pmatrix}:\tau\in\mathbb F_q\right\rbrace .$$

Both have $q$ elements, since $x$ is not 0 in $\mathbb K$. The lines of class $i$ are the cosets $PU_i$, and the point $P$ lies on the lines $PU_1$ and $PU_2$. So there are $M=|X|/q\le q^{3h-1}$ lines in each class.

Let $\Lambda$ contain a cycle, and let $P_1,\dots,P_j$ be its points in cyclic order, $j\ge2$. Each point lies on one line of each class. So the lines on the cycle are alternately of class 1 and of class 2, and $j$ is even. Consecutive points $P_i,P_{i+1}$ (and $P_j,P_1$) lie on a common line, so $P_{i+1}=P_iu_i$, where $u_i$ is not the unit element and lies alternately in $U_1$ and in $U_2$. It follows that $u_1u_2\cdots u_j=1$ in $X$.

Let $\tau_i\in\mathbb F_q$ be the nonzero parameter of $u_i$, and let $R$ be the product of the same matrices over the polynomial ring $\mathbb F_q[x]$. Then $\det R=1$, and $R=1+\varphi V$ with a matrix $V$ over $\mathbb F_q[x]$. So

$$1=\det R=1+\varphi\cdot\mathrm{tr}V+\varphi^2\det V,$$

hence $\mathrm{tr}V=-\varphi\det V$, and $\mathrm{tr}R-2=\varphi\cdot\mathrm{tr}V=-\varphi^2\det V$ is divisible by $\varphi^2$. On the other hand, $\mathrm{tr}R$ has degree $\frac j2$ in $x$. Indeed, only the $\frac j2$ matrices from $U_2$ contain $x$. So the degree is at most $\frac j2$, and for the coefficient of $x^{j/2}$ we have to take the entry $\tau_ix$ in each of them. In the product two such entries are only connected by the upper right entry $\tau_i$ of the matrix from $U_1$ between them. So the coefficient is $\tau_1\tau_2\cdots\tau_j\ne0$. As $\frac j2\ge1$, $\mathrm{tr}R-2$ is not 0 and has degree $\frac j2$. So $\frac j2\ge2h$, and the cycle has length $2j\ge8h\gt2n$. ∎

**Proof of Theorem 3 (a).** Let $n\ge2$, $g\ge3$ and $k\ge3g^2(4gn)^{3n/4+2}$. Let $h=\lfloor n/4\rfloor+1$, so $n\lt4h$ and $3h-1\le\frac{3n}4+2$. Let $q$ be the power of 2 with $2g(n-1)\le q\lt4g(n-1)$. Take the system of Lemma 14 with $qM_1$ points and $M_1$ lines per class. Then $M_1\le q^{3h-1}\le(4gn)^{3n/4+2}$, so $k\ge3g^2M_1$.

Let $M=\lfloor(k-1)/(g+2)\rfloor$. As $3g^2M_1\ge g(g+2)M_1+1$ for $g\ge3$, we have $M\ge gM_1$. Take $\lfloor M/M_1\rfloor$ disjoint copies of the system and add lines without points. This gives a system with $M$ lines per class and with at least

$$(M-M_1)q\ge\left(1-\frac1g\right)M\cdot2g(n-1)=(g-1)\cdot2(n-1)M$$

points. We delete points such that equality holds and apply Lemma 13. It gives a colouring of the complete graph on $4g(n-1)M$ points with $(g+2)M+1\le k$ colours and without a $C_{2n}$ of one colour. So $R_k(C_{2n})\gt4(n-1)gM$. Finally $M\ge\frac k{g+2}-1$ and $g\le\frac kg$, so

$$gM\ge\frac{gk}{g+2}-g\ge\left(1-\frac2g\right)k-\frac kg=\left(1-\frac3g\right)k .$$

∎

**Proof of Theorem 3 (b).** We may assume $\eta\le1$. For $2\le n\le\frac12\log k/\log\log k$ and large $k$ we have $R_k(C_{2n})\gt4kn$, by Proposition 12 of [proof-cycles-long.md](proof-cycles-long.md). (That proposition says: for every $c\ge1$ and every $y$ with $0\lt y\lt\frac23$ there is $k_0$ such that $R_k(C_{2n})\gt ckn$ for all $k\ge k_0$ and $2\le n\le(\frac23-y)\log k/\log\log k$. We use $c=4$ and $y=\frac16$. It also follows from Theorem 1.7 of Liu, Yu and Zeng.)

Now let $\frac12\log k/\log\log k\lt n\le(\frac43-\delta)\log k/\log\log k$. Fix an integer $g\ge24/\eta$. For large $k$ we have $n\le\log k$, so

$$\log\left(3g^2(4gn)^{3n/4+2}\right)\le\log(3g^2)+\left(\frac{3n}4+2\right)\left(\log\log k+\log4g\right) .$$

Since $\frac34\left(\frac43-\delta\right)=1-\frac{3\delta}4$, the right side is at most $\left(1-\frac{3\delta}4+o(1)\right)\log k$ for $k\to\infty$. So it is smaller than $\log k$ for large $k$, and (a) gives

$$R_k(C_{2n})\gt4\left(1-\frac3g\right)k(n-1)\ge\left(4-\frac\eta2\right)k(n-1)\ge(4-\eta)kn$$

for large $k$, because $n\to\infty$ in this range. ∎

**One graph.** In the same way the constant 1 in the Corollary of the first part is wrong for smaller $n$: let $N\to\infty$, let $n\to\infty$ and $n\le(\frac43-\delta)\log N/\log\log N$. Then $\mathrm{ex}(N,C_{2n})\ge(2-o(1))nN$. To see this, fix $g$ and take the graph of Lemma 11 for the system of Lemma 14 with $h=\lfloor n/4\rfloor+1$ and the power $q$ of 2 with $2g(n-1)\le q\lt4g(n-1)$. It has no $C_{2n}$, it has $N_1=qM+2(n-1)M\le\left(1+\frac1g\right)qM$ points, and it has $2(n-1)qM\ge2(n-1)\frac g{g+1}N_1$ edges. Moreover $N_1\le2q^{3h}\le2(4gn)^{3n/4+3}$, which is $N^{1-3\delta/4+o(1)}$ or less. So $\lfloor N/N_1\rfloor$ disjoint copies and some isolated points give the statement, since $g$ is arbitrary. For $n\le(1-\delta)\log N/\log\log N$, Theorem 1.6 of Liu, Yu and Zeng already gives more: the ratio to $nN$ tends to infinity.

## 11. What the program tests

The proof does not depend on any program. The program [code/cycles_middle.py](code/cycles_middle.py) tests the combinatorial steps on small graphs. It needs only the standard library of Python, uses fixed seeds, calculates with integers and fractions, and takes about ten seconds. It prints one line for each test and ends with `ALL TESTS PASSED`, or with `FAILED` and exit status 1. For most steps it also tests a false version, and the test fails if the false version is not caught.

1. Lemma A for all cycles with a chord on 4 to 9 points. False versions: no chord; the exception left out.
2. Theorem 4, on random and planted graphs, with small numbers $W,\theta,J_0$: the windows, the cost of the peeling, (4.2), the stopping index, the number of edges that are not classified, and the paths by which uncoloured points hang from the tree. False versions: no peeling; the edges at the set $B$ not excepted. Also the probability bound of the Claim in 4.5, as exact fractions, for graphs with 6 or 7 points, and the example in the remark of Section 4, which shows that depth $n$ is too deep for Lemma C.
3. Lemma 5 on all connected graphs with 3 to 5 points and on planted graphs: the edges of kind (ii), and the inequality. False version: parts made only from even cycles of length up to $2r-2$.
4. Sections 8.1 to 8.4: the graph $M$ made of a path and tree paths, the sampling argument, the rotations of a longest path, and cycles with a chord between two levels. Each with a false version.
5. Claim 8: the inequalities (L1) to (L4) and the spans behind (9.1), for shortest cycles and for shortest even cycles through two edges. False versions: the types ignored; nested links in (L4).
6. Claim 9 for 80 lists of gadget lengths, Claim 10 (the bound for $\alpha+\beta$ and the even cycle made from an arc), and the step (9.5).
7. The numerical constants of Sections 4, 7 and 9, where $\varepsilon$ occurs for up to 100 values of $\varepsilon$.
8. Lemma 14 for eight pairs of a prime $q$ and a polynomial, Lemma 11 for $n=3$ with two and with three copies, and Lemma 13 written out for complete graphs on 96, 288 and 480 points, with a search for a $C_{2n}$ in every colour.

The program does not test the parts of the proof that make sense only for very large $n$: the choice of the exceptional points and of disjoint gadgets in Claim 8, and Lemmas 6 and 7 and Theorem 4 as a whole.

## 12. Quoted results

The proofs use the following results without proving them here.

- Inequality (2.1), Pikhurko's theorem. It is used for cycles of lengths 40 and 42, and for $C_{2n}$ when $n$ is bounded or $N\gt n^n$. Any bound of the form $CnN^{1+1/n}$ with an absolute constant $C$ would be enough.
- Lemma A and Lemma C, and for Theorem 3 also Propositions 3 and 12, of our page [proof-cycles-long.md](proof-cycles-long.md), which are proved there. (For Proposition 12 that page quotes a theorem of Lazebnik, Ustimenko and Woldar.)
- Hall's theorem, and the existence of irreducible polynomials of every degree over finite fields.

The lower bound $R_k(C_{2n})\ge2(k-1)(n-1)+2$ of Sun, Yang, Xu and Li is used only for the statement that the value in Theorem 2 is $(2+o(1))kn$. For this, the slightly weaker Proposition 3 of [proof-cycles-long.md](proof-cycles-long.md) is enough too.

This text has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
