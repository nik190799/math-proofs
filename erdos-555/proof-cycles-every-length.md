# Cycles of length 2n for every n and N: an upper bound of order nN + sqrt(n) N^(1+1/n)

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Results

Graphs are finite and simple. $|F|$ is the number of points and $e(F)$ the number of edges of a graph $F$. $C_{2n}$ is the cycle with $2n$ edges, and $\mathrm{ex}(N,C_{2n})$ is the largest number of edges of a graph with $N$ points that contains no $C_{2n}$. $R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph on $N$ points with $k$ colours contains a $C_{2n}$ with all edges of one colour. The logarithm $\log$ is natural and $\log_2$ has base 2.

**Theorem 1.** There is an absolute constant $C$ such that for all integers $n\ge2$ and $N\ge1$

$$\mathrm{ex}(N,C_{2n})\le nN+C\left(n^{4/5}(\log 2n)^{1/5}+\sqrt n N^{1/n}\right)N .$$

In words: a graph without a cycle of length $2n$ has at most about $n$ edges per point, plus a constant times $\sqrt n N^{1/n}$ edges per point. This holds for every $n$ and every $N$, with one constant. We have not computed $C$.

**Theorem 2.** There is an absolute constant $C$ such that for all integers $n\ge2$ and $k\ge1$

$$R_k(C_{2n})\le Ck\left(n+\sqrt n k^{1/(n-1)}\right) .$$

In words: with $k$ colours, a constant times $k$ times the larger of $n$ and $\sqrt n k^{1/(n-1)}$ points are enough to force a cycle of length $2n$ in one colour. Liu, Yu and Zeng (arXiv 2612.43706, Theorem 1.7) proved the lower bound

$$R_k(C_{2n})\ge ck\max\left\lbrace n,\sqrt n k^{1/(2n-2)}\right\rbrace\qquad\text{for all }k,n\ge2$$

with an absolute constant $c\gt0$. Apart from the constants the two bounds differ only in the exponent of $k$ in the second term: $\frac1{n-1}$ above and $\frac1{2n-2}$ below.

**Theorem 3.** For every $\varepsilon\gt0$ there is a number $n_0$ such that for all $n\ge n_0$ and all $N\ge1$

$$\mathrm{ex}(N,C_{2n})\le(1+\varepsilon)nN+5\sqrt n N^{1+1/n} .$$

In words: for large $n$, uniformly in $N$, the constant before $nN$ can be taken close to 1 and at the same time the constant before $\sqrt n N^{1+1/n}$ can be taken to be 5. We do not claim that 5 is best possible.

## 2. Earlier work, and what is new here

**Order of magnitude for fixed n.** Bondy and Simonovits (Cycles of even length in graphs, J. Combin. Theory Ser. B 16 (1974), 97–105) proved that $\mathrm{ex}(N,C_{2n})$ is at most of the order $nN^{1+1/n}$. Verstraëte (On arithmetic progressions of cycle lengths in graphs, Combin. Probab. Comput. 9 (2000), 369–373) lowered the constant. Pikhurko (A note on the Turán function of even cycles, Proc. Amer. Math. Soc. 140 (2012), 3687–3692, Theorem 1.1) proved

$$\mathrm{ex}(N,C_{2n})\le(n-1)N^{1+1/n}+16(n-1)N\qquad\text{for all }n\ge2\text{ and }N\ge1 . \qquad(2.1)$$

**The factor of order sqrt(n).** Bukh and Jiang (A bound on the number of edges in graphs without an even cycle, Combin. Probab. Comput. 26 (2017), 1–15, with an erratum in the same volume, 952–953) replaced the factor $n-1$ by $80\sqrt n\log n$; in the corrected version (arXiv 1403.1601v4) the bound is $80\sqrt n\log n\cdot N^{1+1/n}+10n^2N$ for $N\ge(2n)^{8n^2}$. He (A new upper bound on extremal number of even cycles, Electron. J. Combin. 28 (2021), P2.41) has the factor $16\sqrt{5n\log n}$ when $N$ is large in terms of $n$. Two preprints of December 2026 have no logarithm. Wu and Peng (Even-cycle Turán numbers without a logarithmic factor, doi:10.5281/zenodo.25067014) have the factor $\frac45\sqrt n$ for fixed $n\ge4$ and $N\to\infty$. Korsky (Bounds for the Turán number of an even cycle, hexagonmath.org/2612.02113v1, Theorem 1.2) has

$$\mathrm{ex}(N,C_{2n})\le\frac{\sqrt{n-1}}2N^{1+1/n}+O_n(N)\qquad\text{for }n\ge17 .$$

For a fixed $n$ and large $N$ these two bounds have a better constant than Theorem 3. Their error terms depend on $n$ in a way that is not specified.

**All n and N at once.** Liu, Yu and Zeng (Forbidden cycle lengths in graphs, arXiv 2612.43706, version 1, 27 December 2026, Theorem 1.6) proved that for $2\le n\le N/2$

$$cnN\max\lbrace1,(N/n^n)^{1/(2n-1)}\rbrace\le\mathrm{ex}(N,C_{2n})\le CN\max\lbrace n,N^{2/n}\rbrace .$$

So for $N\le n^{n/2}$ the order $nN$ is theirs, and in this range Theorem 1 follows from the theorem of our earlier page that is quoted below as Theorem M1. What is new in Theorem 1 is the range $N\gt n^{n/2}$, in which the term $N^{2/n}$ is replaced by $\sqrt n N^{1/n}$, with a constant that does not depend on $n$ or $N$. For $N$ larger than an unspecified number that depends on $n$, a bound of this order also follows from the two preprints above, for $n\ge4$ (Wu and Peng) and $n\ge17$ (Korsky). New is that no such condition on $N$ is needed. In the same way Theorem 2 is new only when $\sqrt n k^{1/(n-1)}$ is larger than $n$ and, for $n\ge4$, $k$ is not larger than some unspecified number that depends on $n$.

**Tools.** Much of the proof uses ideas of Liu, Yu and Zeng: the deletion of edges without detours by sampling, the passage from small subgraphs to large ones, and the analysis of a shortest cycle through two edges. The observation on cycles with a chord between two levels is due to Pikhurko. We use these tools in the form in which they are proved on our earlier page

- [Cycles of length 2n down to n of order log k / log log k: the constant 2](proof-cycles-middle.md) and its [second part](proof-cycles-middle-2.md).

We call this page M, and write Theorem M1, Lemma M5, Claim M8 and so on for its Theorem 1, Lemma 5, Claim 8. New here are Lemma 1, which counts walks in a graph whose short cycles lie in classes of edges, the sharper bound of Lemma 6 for the edges without detours of length 4, and the way in which Lemma 7 combines these detours with the gadgets of page M. Detours that are cycles of length 4 are already used by Liu, Yu and Zeng. To bound the number of edges by a random walk without backtracking is an idea of Alon, Hoory and Linial (The Moore bound for irregular graphs, Graphs Combin. 18 (2002), 53–57); Babu and Radhakrishnan (An entropy based proof of the Moore bound for irregular graphs, arXiv 1011.1058) gave that argument in terms of entropy. If all classes are single edges, Lemma 1 is the bound of Alon, Hoory and Linial up to constants.

**Is the bound known?** We found no earlier bound of the form $C(nN+\sqrt n N^{1+1/n})$ for all $n$ and $N$, and none of the form of Theorem 2 for all $n$ and $k$. Our search was limited, and we may have missed something.

## 3. Plan

Write $s=2n$ and $X=N^{1/n}$. Let $G$ be a graph with $N$ points and without $C_{2n}$.

1. If $n$ is smaller than an absolute constant, (2.1) is enough. If $X\le\sqrt n$, Theorem M1 is enough, because then $X^2\le\sqrt n X$. So let $n$ be large and $X\gt\sqrt n$. Then $n\lt\sqrt n X$, and constant factors before $nN$ do not matter for Theorem 1.
2. Pass to a bipartite subgraph with at least half of the edges. Delete the edges that do not have detours of four kinds. At most $O(\sqrt n X)N$ edges are lost (Lemmas 4 and 6).
3. In the graph $H$ that is left, every cycle of length at most $2n$ lies in one class of edges, and the classes have small radius (Lemma 7). So the edges of each class can be oriented with out-degrees at most $2n$ (Theorem M4).
4. A random walk of length $n$ in $H$ that never stays in a class without need has large entropy. On the other hand there are few such walks with given ends. This gives $e(H)\le O(\sqrt n X+n)N$ (Lemma 1).

Section 4 contains the lemma on walks. Section 5 lists what we quote. Sections 6 and 7 treat the detours and the classes, and Section 8 contains the proofs of the theorems.

## 4. Walks in a graph with classes

**Lemma 1.** Let $H$ be a bipartite graph with $m\ge1$ points and $\rho m$ edges, and let $r\ge2$ and $d\ge1$ be integers. Let the edges of $H$ be divided into classes such that every cycle of $H$ of length at most $2r$ lies in one class, and let the edges of each class be oriented such that every point has at most $d$ outgoing edges in this class. Let $0\lt\tau\lt1$ and $\tau\rho\ge2$. Then

$$(1-\tau)\rho\le\sqrt d m^{1/r}+\left(2+\log_2\left(1+\frac2\tau\right)\right)d .$$

### 4.1 Marking

Let $\delta=\tau\rho\ge2$. We change the graph step by step, starting with $H$. In each step we do one of the following, as long as it is possible.

(i) If a point has degree at least 1 and less than $\delta$, delete all its edges.

(ii) If no point is as in (i), and if at some point $w$ a class $K$ that is not yet marked at $w$ contains more than half of the current edges at $w$, then mark $K$ at $w$, and delete those edges of $K$ that go out of $w$. These are at most $d$ edges.

Each step deletes an edge or makes a new mark, so the procedure ends. Let $H'$ be the last graph. It has three properties.

- (H1) Every point has degree 0 or at least $\delta$ in $H'$.
- (H2) If a class contains more than half of the edges of $H'$ at $w$, then it is marked at $w$.
- (H3) If $K$ is marked at $w$, then all edges of $K$ in $H'$ at $w$ are oriented towards $w$. So for an edge of $K$ in $H'$, the class $K$ is not marked at both ends.

**Cost.** Step (i) happens at most once at each point and deletes fewer than $\delta$ edges. So all steps (i) together cost at most $\delta m=\tau\rho m$ edges.

For a point $w$ let $D(w)$ be its degree in $H$. Let $K_1,\dots,K_j$ be the classes that are marked at $w$, in this order, and suppose $j\ge1$. Let $a_i$ be the number of edges of $K_i$ at $w$ just before $K_i$ is marked there. The number of edges of a class at $w$ never grows. So just before the $i$-th marking there are at least $a_i+a_{i+1}+\dots+a_j$ edges at $w$, and $a_i$ is more than half of their number. With $S_i=a_i+\dots+a_j$ this gives $S_i\gt2S_{i+1}$ for $i\lt j$. Before the last marking the degree of $w$ is at least $\delta$, so $S_j=a_j\gt\frac\delta2$. Hence

$$D(w)\ge S_1\ge2^{j-1}\cdot\frac\delta2,\qquad j\le2+\log_2\frac{D(w)}\delta\le2+\log_2\left(1+\frac{D(w)}\delta\right) .$$

The last bound holds for $j=0$ too. The mean of $D(w)$ over all points is $2\rho=\frac{2\delta}\tau$. The function $\log_2(1+x)$ is concave, so the number of all marks is at most $\nu m$ with $\nu=2+\log_2(1+\frac2\tau)$. Steps (ii) cost at most $\nu md$ edges. Therefore

$$\rho'=\frac{e(H')}m\ge(1-\tau)\rho-\nu d . \qquad(4.1)$$

If $H'$ has no edges, then (4.1) proves Lemma 1. From now on let $e(H')\gt0$. Let $m'\le m$ be the number of points with edges in $H'$, and let $D'(w)\ge\delta\ge2$ be the degree in $H'$ of such a point.

### 4.2 The random walk

**Lemma 2.** Let $w$ be a point with edges in $H'$, and let $D=D'(w)$. There are numbers $T(e,f)\ge0$ for all pairs of edges $e,f$ of $H'$ at $w$ with the following properties. All row sums $\sum_fT(e,f)$ and all column sums $\sum_eT(e,f)$ are 1. We have $T(e,f)=0$ if $e=f$, and also if $e,f$ lie in one class that is not marked at $w$. The mean over the $D$ edges $e$ of the entropy $\sum_fT(e,f)\log_2\frac1{T(e,f)}$ of the row $e$ is at least $\log_2\frac D2$.

Proof. Divide the $D$ edges into blocks: the edges of a class that is not marked at $w$ form a block, and each edge of a marked class forms a block of its own. By (H2) and since $D\ge2$, every block has at most $\frac D2$ edges. As long as there are at least four blocks, unite the two smallest ones; together they have at most $\frac D2$ edges. At the end we have at most three groups, with $P_1D,P_2D,P_3D$ edges, where $P_1+P_2+P_3=1$ and $0\le P_c\le\frac12$; we put $P_3=0$ if there are only two groups. One group alone is not possible.

Let $q_c=\frac12-P_c\ge0$. So $q_1+q_2+q_3=\frac12$, and for $\lbrace a,b,c\rbrace=\lbrace1,2,3\rbrace$ we have $q_b+q_c=1-P_b-P_c=P_a$. Let $T(e,f)=0$ if $e,f$ are in the same group. If $e$ is in group $a$ and $f$ in group $b\ne a$, and $c$ is the third number, let

$$T(e,f)=\frac{q_c}{P_aP_bD} .$$

The sum of the row $e$ is $\frac{q_c}{P_a}+\frac{q_b}{P_a}=1$, and $T$ is symmetric. So the sums are right.

For the entropy choose $e$ uniformly among the $D$ edges and then $f$ with probability $T(e,f)$. Then $f$ is uniform too. The mean in the lemma is the conditional entropy of $f$ given $e$, which is $\log_2D-I$, where $I$ is the mutual information of $e$ and $f$. If the groups of $e$ and $f$ are given, then $e$ and $f$ are independent. So $I$ is the mutual information of the two groups. The ordered pair of groups is $(a,b)$ with probability $q_c$. Let $Q_c=2q_c$, so $Q_1+Q_2+Q_3=1$ and $P_c=\frac{1-Q_c}2$. With $0\log_20=0$ the entropy of the pair is

$$-\sum_c2q_c\log_2q_c=1-\sum_cQ_c\log_2Q_c ,$$

and twice the entropy of one group is

$$-2\sum_cP_c\log_2P_c=\sum_c(1-Q_c)\left(1-\log_2(1-Q_c)\right)=2-\sum_c(1-Q_c)\log_2(1-Q_c) .$$

The difference of the second and the first number is $I=1-\sum_c\varphi(Q_c)$ with $\varphi(x)=-x\log_2x+(1-x)\log_2(1-x)$. We have to show $\sum_c\varphi(Q_c)\ge0$. The function $\varphi$ is concave on $[0,\frac12]$, because its second derivative is a positive multiple of $\frac1{1-x}-\frac1x$. Further $\varphi(0)=\varphi(\frac12)=0$ and $\varphi(1-x)=-\varphi(x)$. If all $Q_c$ are at most $\frac12$, all terms are at least 0. Otherwise let $Q_1\gt\frac12$. A concave function with value 0 at 0 satisfies $\varphi(Q_2)+\varphi(Q_3)\ge\varphi(Q_2+Q_3)=\varphi(1-Q_1)=-\varphi(Q_1)$. So $I\le1$. ∎

Now choose a random walk $u_0u_1\dots u_r$ in $H'$. The first step $u_0u_1$ is uniform among the $2e(H')$ directed edges. If the walk has come to $w=u_i$ over the edge $e=u_{i-1}u_i$, choose the next edge $f=u_iu_{i+1}$ with probability $T(e,f)$, where $T$ is the matrix of Lemma 2 for $w$. Since the column sums are 1, every step $u_iu_{i+1}$ is again uniform among the directed edges.

The entropy of the first step is $\log_2(2e(H'))$. For $1\le i\le r-1$ the edge $e=u_{i-1}u_i$ is uniform among the edges at $u_i$ if $u_i$ is given, and the next step depends on the past only through $e$. So by Lemma 2 the entropy of $u_{i+1}$, given $u_0,\dots,u_i$, is at least the mean of $\log_2\frac{D'(u_i)}2$. The point $u_i$ is $w$ with probability $\frac{D'(w)}{2e(H')}$. Let $\Delta=\frac{2e(H')}{m'}$ be the mean degree. As $x\log_2x$ is convex, $\sum_wD'(w)\log_2D'(w)\ge m'\Delta\log_2\Delta$, so the mean of $\log_2D'(u_i)$ is at least $\log_2\Delta$. Altogether the entropy of the walk is at least

$$\log_2(2e(H'))+(r-1)\log_2\frac\Delta2 .$$

Let $\mu$ be the largest number of walks of positive probability with given ends $u_0$ and $u_r$. Then the entropy of the walk is at most $2\log_2m'+\log_2\mu$. As $2e(H')=m'\Delta$, we get

$$\Delta\left(\frac\Delta2\right)^{r-1}\le m'\mu . \qquad(4.2)$$

### 4.3 Few walks with given ends

**Lemma 3.** $\mu\le d^{r/2}$.

Proof. We call a walk of length $r$ in $H'$ of positive probability good. Two consecutive edges of a good walk at a point $w$ are different, and if they lie in one class, then this class is marked at $w$.

(1) No three consecutive edges of a good walk lie in one class $K$. Otherwise $K$ is marked at both ends of the middle one, against (H3).

(2) A good walk is a path. Otherwise choose $i\lt j$ with $u_i=u_j$ and $j-i$ as small as possible. Consecutive edges are different, so $j-i\ge3$, and $u_i,\dots,u_j$ form a cycle. As $H$ is bipartite, its length is at least 4, and it is at most $r\le2r$. So it lies in one class, against (1).

(3) Let $p_0p_1\dots p_r$ and $q_0q_1\dots q_r$ be good walks with the same ends. Suppose that $p_i=q_i$ and $p_{i+1}\ne q_{i+1}$ for some $i\lt r$. Then $p_{i+2}=q_{i+2}$, and the four edges $p_ip_{i+1},p_{i+1}p_{i+2},q_iq_{i+1},q_{i+1}q_{i+2}$ lie in one class.

Indeed, let $a\gt i$ be the smallest index for which $p_a$ is one of the points $q_{i+1},\dots,q_r$. It exists, because $p_r=q_r$. Let $p_a=q_c$. By (2) the parts of the two paths from $p_i=q_i$ to $p_a=q_c$ have only their ends in common. They are not both single edges, as $p_{i+1}\ne q_{i+1}$. So together they form a cycle, of length $(a-i)+(c-i)\le2r$. It lies in one class. By (1) $a-i\le2$ and $c-i\le2$. The length of the cycle is at least 4, so $a=c=i+2$.

Now fix the ends and one good walk $p_0\dots p_r$ with these ends, if there is any. Let $I$ be the set of all $i$ with $1\le i\le r-1$ for which the edges $p_{i-1}p_i$ and $p_ip_{i+1}$ lie in one class. By (1) $I$ contains no two consecutive numbers. So $|I|\le\frac r2$.

Let $q_0\dots q_r$ be any good walk with the same ends. By (3), applied step by step from the left, $q_i=p_i$ for all $i$ outside $I$, and if $i\in I$ and $q_i\ne p_i$, then $q_{i-1}=p_{i-1}$, and $q_{i-1}q_i$ and $q_iq_{i+1}$ lie in the class $K$ of $p_{i-1}p_i$. Then $K$ is marked at $q_i$, and by (H3) the edge $p_{i-1}q_i$ goes out of $p_{i-1}$. The same holds for $p_i$ in place of $q_i$. Since $p_{i-1}$ has at most $d$ outgoing edges in $K$, there are at most $d$ possibilities for $q_i$, for each $i\in I$. So there are at most $d^{r/2}$ good walks with these ends. ∎

**End of the proof of Lemma 1.** By (4.2) and Lemma 3, $\Delta^r\le2^{r-1}m'd^{r/2}$, so $\Delta\le2\sqrt d m^{1/r}$. Since $\rho'\le\frac{e(H')}{m'}=\frac\Delta2$, we have $\rho'\le\sqrt d m^{1/r}$. With (4.1) this proves Lemma 1. ∎

## 5. What we quote from page M

As on page M let $s=2n$, $p=2\lfloor s^{1/20}\rfloor$ and $b=10^6$. Besides the three families of page M we use a further one.

- Family 0: the cycles of length 4.
- Family 1: the cycles of length 40.
- Family 2: the cycles of length 42.
- Family 3: the connected graphs $M$ with at least one edge and with diameter at most 40 such that every edge of $M$ lies on a cycle of $M$ whose length is even and lies in the interval from $p+2$ to $2p+38$.

Let $i$ be one of these numbers. We say that a graph $H$ has detours of family $i$ if for every edge $uv$ of $H$ and every set $Z$ of at most $b$ points other than $u$ and $v$, the graph $H$ without $Z$ contains a member of family $i$ that contains the edge $uv$.

A cycle with a chord is a cycle together with one edge that joins two points of the cycle which are not consecutive on it.

**Theorem M1.** There is an absolute constant $C$ such that for all $n\ge2$ and $N\ge1$

$$\mathrm{ex}(N,C_{2n})\le nN+C\left(n^{4/5}(\log 2n)^{1/5}+N^{2/n}\right)N .$$

**Theorem M4.** There is an absolute constant $c_1\ge1$ such that the following holds. Let $0\lt\varepsilon\le1$ and $n\ge c_1\varepsilon^{-5}\log(2/\varepsilon)$. Let $G$ be a graph without $C_{2n}$, let $x$ be a point of $G$, and let $F$ be a subgraph of $G$ such that every point of $F$ has distance at most $n-c_1\varepsilon^{-2}$ from $x$ in $G$. Then $e(F)\le(1+\varepsilon)n|F|$.

**Orientations** (Hakimi 1965; proved in Section 3 of page M). Let $d\ge0$ be an integer and let $K$ be a graph with $e(F)\le d|F|$ for every subgraph $F$ of $K$. Then the edges of $K$ can be oriented such that every point has at most $d$ outgoing edges.

**Lemma M5.** Let $H$ be a graph with $m\ge1$ points, let $r\ge1$ be an integer, $d\ge0$ and $0\lt\beta\lt1$. Suppose that the edges of $H$ are divided into parts such that every even cycle of $H$ of length at most $2r$ lies in one part, and that the edges of each part are oriented such that every point has at most $d$ outgoing edges in this part. Then

$$(1-\beta)e(H)\le m\left(d+\left(\frac m\beta\right)^{2/r}+\left(\frac m\beta\right)^{1/r}\right) .$$

(On page M the last two terms are replaced by the larger number $2(m/\beta)^{2/r}$. The bound given here is what the last paragraph of the proof there shows, before $q^{-1}$ is replaced by $q^{-2}$, where $q=(\beta/m)^{1/r}$.)

**Lemma M6.** There is an absolute constant $c_2$ such that for all $n\ge2$ and $N\ge1$ every graph $G$ with $N$ points and without $C_{2n}$ has a subgraph $H$ on the same points that has detours of the families 1, 2, 3 and satisfies $e(G)\le e(H)+c_2n^{1/10}N^{1/n}N$.

**From small to large subgraphs** (Section 8.3 of page M). Let $\lambda\ge1$, and let $Q$ be a graph that contains no cycle with a chord of length at least $s$. Suppose that $e(Y)\le\lambda|Y|$ for every subgraph $Y$ of $Q$ with $1\le|Y|\le s$. Then $e(Q)\le3\lambda|Q|$.

**Two levels** (Pikhurko; Section 8.4 of page M). Let $G$ be a graph without $C_{2n}$, let $J_1$ be a bipartite subgraph of $G$, and let $L_0,L_1,\dots$ be the breadth-first search levels in $J_1$ from some point of $J_1$. Let $0\le i\le n-1$. Then the graph of the edges of $J_1$ between $L_i$ and $L_{i+1}$ contains no cycle with a chord of length at least $2n$.

**Lemma M7.** Let $H$ be a graph. Call two edges $e,f$ of $H$ related if $e=f$ or if there is a chain $e=e_0,e_1,\dots,e_j=f$ of edges in which every two consecutive edges lie on a common even cycle of $H$ of length at most $s-800$. There are absolute constants $c_3$ and $n_1$ such that for all $n\ge n_1$ the following holds. If $H$ contains no $C_{2n}$ and has detours of the families 1, 2, 3, then any two different edges of one class of related edges lie on a common cycle of $H$ of length less than $c_3n^{19/20}$.

For the next two statements let $H$ be a graph without $C_s$ that has detours of the families 1, 2, 3, and let $\gamma=10^{-8}$.

**Claim M8.** Let $n$ be larger than an absolute constant. Let $e\ne f$ be edges of $H$, and let $\Gamma$ be a shortest cycle through $e$ and $f$. Without $e$ and $f$ it consists of two paths. Let $a_0a_1\dots a_m$ be the longer one, and let $m\ge2000$. Then for at least $\gamma m$ numbers $i$ with $\frac m2\le i\lt m$ there are subgraphs $D_i$ of $H$, called gadgets, such that different gadgets have no common point, $D_i$ meets $\Gamma$ exactly in the points $a_i$ and $a_{i+1}$, and $D_i$ contains three cycles through the edge $a_ia_{i+1}$: one of length 40, one of length 42, and one whose length is even and lies in the interval from $p+2$ to $2p+38$.

**Claim M9.** Let $n$ be larger than an absolute constant, and let $\Gamma'$ be an even cycle in $H$ of length at most $s-800$. Suppose that at least $2s^{19/20}$ edges $uv$ of $\Gamma'$ have gadgets, that is, subgraphs that meet $\Gamma'$ exactly in $u$ and $v$ and contain three cycles through $uv$ as in Claim M8, and that no two of these gadgets have a common point. Then $H$ contains a $C_s$.

(So no such cycle $\Gamma'$ exists if $H$ contains no $C_s$.)

## 6. Losing few edges

### 6.1 The deletion

Let $G'$ be a bipartite graph with $N$ points and without $C_{2n}$. As long as there are an edge $e=uv$ of the current graph, a number $i$ in $\lbrace0,1,2,3\rbrace$ and a set $Z(e)$ of at most $b$ points other than $u$ and $v$ that meets every member of family $i$ in the current graph that contains $e$, delete $e$ and put it in a graph $G_i$. Let $H$ be the graph that is left. Then $H$ has detours of all four families, and

$$e(G')=e(H)+e(G_0)+e(G_1)+e(G_2)+e(G_3) .$$

**Sampling.** Let $Y$ be a subgraph of $G_i$. Pick every point independently with probability $\pi=\frac1{2b}$. Let $Y_1$ be the graph whose points are the picked points of $Y$ and whose edges are those edges $e$ of $Y$ for which both ends are picked and no point of $Z(e)$ is picked. Then

$$Y_1\text{ contains no member of family }i . \qquad(6.1)$$

Otherwise let $M$ be one, and let $e$ be the edge of $M$ that was deleted first. Just before that, all edges of $M$ were present, so $Z(e)$ meets $M$. But all points of $M$ are picked and no point of $Z(e)$ is picked, a contradiction.

**Lemma 4.** There is an absolute constant $c$ such that for all $n\ge2$ and $N\ge1$

$$e(G_1)+e(G_2)+e(G_3)\le cn^{1/10}N^{1/n}N\qquad\text{and}\qquad e(G_0)\le c\sqrt n N^{1/n}N .$$

Proof. First let $i$ be 1, 2 or 3. Sections 8.1 and 8.2 of page M show that $e(Y)\le\lambda|Y|$ for every subgraph $Y$ of $G_i$ with $1\le|Y|\le s$, where $\lambda=1360bs^{1/10}$. The argument uses only (6.1). So it does not matter that we also delete edges for family 0.

Now let $i=0$. A graph with $v\ge1$ points that contains no $C_4$ has at most $v\sqrt v$ edges. For let $D$ be its mean degree. Two points have at most one common neighbour, so by convexity $v\cdot\frac{D(D-1)}2\le\frac{v(v-1)}2$. Hence $D(D-1)\le v-1$, which gives $D\le1+\sqrt v\le2\sqrt v$. So $e(Y_1)\le\sqrt s |Y_1|$ for every subgraph $Y$ of $G_0$ with $1\le|Y|\le s$. We take expectations. An edge $e$ of $Y$ is in $Y_1$ with probability at least $\pi^2(1-\pi)^b\ge\pi^2(1-b\pi)=\frac{\pi^2}2$. So $\frac{\pi^2}2e(Y)\le\sqrt s \pi|Y|$, that is, $e(Y)\le\lambda|Y|$ with $\lambda=4b\sqrt s$.

In all four cases let $J=G_i$, and suppose $e(J)\gt0$. Let $J_1$ be a nonempty subgraph of $J$ for which $\rho=e(J_1)/|J_1|$ is largest. So $\rho\ge e(J)/N$. Every set $A$ of points of $J_1$ meets at least $\rho|A|$ edges of $J_1$, because the other edges form a graph on $|J_1|-|A|$ points, which has at most $\rho(|J_1|-|A|)$ edges. Let $L_0,L_1,\dots$ be the breadth-first search levels in $J_1$ from some point, and $B_i=|L_0|+\dots+|L_i|$. By the statements on two levels and on small and large subgraphs, there are at most $3\lambda(|L_i|+|L_{i+1}|)$ edges between $L_i$ and $L_{i+1}$ for $0\le i\le n-1$. The graph $J_1$ is bipartite, so the edges that meet $L_0\cup\dots\cup L_{i-1}$ lie between consecutive levels up to $L_i$. Hence $\rho B_{i-1}\le6\lambda B_i$ for $1\le i\le n$. As $B_0=1$ and $B_n\le N$, this gives $\rho\le6\lambda N^{1/n}$ and $e(J)\le6\lambda N^{1/n}N$. ∎

Lemma 4 is enough for Theorems 1 and 2. For Theorem 3 we need a better bound for $G_0$ when $N$ is large.

### 6.2 A better bound for detours of length 4

**Lemma 5.** Let $n\ge3$ and $y\ge0$ be integers, and let $F$ be a nonempty bipartite graph with sides $W$ and $U$. Suppose that every point of $U$ has degree at least 3, that every point of $W$ has degree at least $y+n+1$, and that for every set $S\subseteq W$ with $|S|\lt n$ at most $y$ points of $U$ have all their neighbours in $S$. Then $F$ contains a cycle with a chord of length at least $2n$.

Proof. Among the paths with both ends in $W$ take a longest one, $w_0u_1w_1u_2\dots u_lw_l$ with all $w_i$ in $W$ and all $u_i$ in $U$; here $l\ge0$.

Suppose first that at least $n$ neighbours of $w_l$ lie on the path. Let $u_c$ be the one with the smallest index. Then $u_cw_cu_{c+1}\dots u_lw_l$ and the edge $w_lu_c$ form a cycle. It contains all neighbours of $w_l$ on the path, so at least $n$ points of $U$, and its length is at least $2n$. As $n\ge3$, one of the edges from $w_l$ to these points is a chord.

Otherwise more than $y$ neighbours $u$ of $w_l$ do not lie on the path. All neighbours of such a point $u$ lie on the path: if $u$ had a neighbour $w'$ outside the path, then the path could be prolonged by $u$ and $w'$. Let $S$ be the set of the last $\min(n-1,l+1)$ points of $W$ on the path. By hypothesis some such $u$ has a neighbour that is not in $S$. So $l+1\ge n$, and the neighbour $w_i$ of $u$ with the smallest index satisfies $i\le l-(n-1)$. The path from $w_i$ to $w_l$ and the edges $w_lu$ and $uw_i$ form a cycle. It contains $l-i+1\ge n$ points of $W$, so its length is at least $2n$. It contains all neighbours of $u$, and there are at least three of them. So it has a chord at $u$. ∎

**Lemma 6.** Let $n\ge3$. Then

$$e(G_0)\le\max\left\lbrace\frac{128}{15}bN^{1/n},\quad16(n^2+n+1)\right\rbrace N .$$

Proof. (a) Let $S$ be a set of fewer than $n$ points on one side of $G_0$, and let $U'$ be a set of points on the other side such that each of them has at least $8b$ neighbours in $S$ in the graph $G_0$. We show $|U'|\le n^2$.

For each $u$ in $U'$ keep exactly $8b$ edges from $u$ to $S$. Let $Y$ be the graph of these edges, and let $Y_1$ be the random graph from (6.1). It contains no $C_4$. So any two points $w,w'$ of $S$ have at most one common neighbour in $Y_1$, and they have none if they are not both picked. Hence the expected number of triples $u,\lbrace w,w'\rbrace$ with edges $uw$ and $uw'$ in $Y_1$ is at most $\pi^2\frac{|S|^2}2$.

Now fix $u$. There are $\frac{8b(8b-1)}2$ pairs $\lbrace w,w'\rbrace$ of its neighbours in $Y$. At most $8b\cdot b$ of them satisfy $w'\in Z(uw)$ or $w\in Z(uw')$. So at least $32b^2-4b-8b^2\ge16b^2$ pairs are left. For such a pair both edges $uw$ and $uw'$ are in $Y_1$ if $u,w,w'$ are picked and no point of $Z(uw)\cup Z(uw')$ is picked. None of $u,w,w'$ is in this set, and it has at most $2b$ points. So the probability is at least $\pi^3(1-\pi)^{2b}\ge\frac{\pi^3}4$, because $(1-\pi)^b\ge\frac12$. Therefore

$$|U'|\cdot16b^2\cdot\frac{\pi^3}4\le\pi^2\frac{|S|^2}2,\qquad |U'|\le\frac{|S|^2}{8b^2\pi}=\frac{|S|^2}{4b}\le n^2 .$$

(b) Suppose $e(G_0)\gt0$, and let $J_1$, $\rho\ge e(G_0)/N$, the levels $L_i$ and the numbers $B_i$ be as in the proof of Lemma 4, for $J=G_0$. Assume that $\rho\gt16(n^2+n+1)$. We show for $0\le i\le n-1$

$$e(L_i,L_{i+1})\le8b|L_{i+1}|+\frac\rho{16}|L_i| , \qquad(6.2)$$

where the left side is the number of edges of $J_1$ between the two levels. In the graph of these edges delete points of $L_{i+1}$ of degree less than $8b$ and points of $L_i$ of degree less than $\frac\rho{16}$, as long as there are any. If all edges disappear, then (6.2) holds. Otherwise a nonempty graph $F$ with sides $W\subseteq L_i$ and $U\subseteq L_{i+1}$ is left. All degrees in $U$ are at least $8b\ge3$, and all degrees in $W$ are at least $\frac\rho{16}\gt n^2+n+1$. By (a), for every $S\subseteq W$ with $|S|\lt n$ at most $n^2$ points of $U$ have all their neighbours in $S$. So Lemma 5 with $y=n^2$ gives a cycle with a chord of length at least $2n$ in $F$. This contradicts the statement on two levels.

The edges of $J_1$ that meet $L_0\cup\dots\cup L_i$ lie between consecutive levels up to $L_{i+1}$. There are at least $\rho B_i$ of them. So (6.2) gives $\rho B_i\le8bB_{i+1}+\frac\rho{16}B_i$ and

$$B_{i+1}\ge\frac{15\rho}{128b}B_i\qquad\text{for }0\le i\le n-1 .$$

Hence $N\ge B_n\ge\left(\frac{15\rho}{128b}\right)^n$, that is, $\rho\le\frac{128}{15}bN^{1/n}$. ∎

## 7. Classes when there are detours of length 4

**Lemma 7.** There are absolute constants $c_4$ and $n_2$ such that the following holds for all $n\ge n_2$. Let $H$ be a bipartite graph without $C_{2n}$ that has detours of the families 0, 1, 2, 3. Call two edges related if they are equal or joined by a chain of edges in which every two consecutive edges lie on a common cycle of $H$ of length at most $2n-2$. Then any two different edges of one class lie on a common cycle of $H$ of length less than $\sigma=c_4s^{19/20}$.

Every cycle of $H$ of length at most $2n$ has all its edges in one class, because $H$ has no cycle of length $2n$.

Proof. Let $c_4=\frac6\gamma$ with $\gamma=10^{-8}$. In this proof $n$ is larger than a suitable absolute constant; in particular $2\sigma\le s-800$.

**Gadgets with a cycle of length 4.** In Claim M8 we may require that every gadget $D_i$ also contains a cycle of length 4 through $a_ia_{i+1}$. In its proof the gadget $D_i$ is the union of members $M_1,M_2,M_3$ of the families 1, 2, 3 that contain the edge $uv=a_ia_{i+1}$ and avoid a certain set $Z$ with at most $b$ points. This set does not depend on the members. We add a member $M_0$ of family 0 that contains $uv$ and avoids $Z$. The rest of the proof uses only that each of these members contains $uv$, avoids $Z$ and has diameter at most 40. This is true for $M_0$, whose diameter is 2. So the same numbers $i$ can be chosen, with the same count.

**Lengthening.** Let $\Gamma$ be a cycle in $H$ of length at most $s-2$, and suppose that at least $2s^{19/20}$ edges $uv$ of $\Gamma$ have gadgets which meet $\Gamma$ exactly in $u$ and $v$, contain the four cycles through $uv$, and have pairwise no common points. Then $H$ contains a $C_s$. If $|\Gamma|\le s-800$, this is Claim M9. Otherwise $s-|\Gamma|$ is an even number between 2 and 798. Take $\frac{s-|\Gamma|}2\le399$ of the gadgets, and in each of them replace the edge $uv$ by the other three edges of the cycle of length 4. Each replacement makes the cycle longer by 2. So we get a $C_s$.

**No shortest cycle of middle length.** For no two edges $e\ne f$ does a shortest cycle $\Gamma$ through $e$ and $f$ have a length in the interval from $\sigma$ to $s-2$. For otherwise the longer one of its two paths has $m\ge\frac{\sigma-2}2\ge\frac\sigma3\ge2000$ edges. By Claim M8 there are at least $\gamma m\ge\frac{\gamma c_4}3s^{19/20}=2s^{19/20}$ gadgets without common points. So $H$ contains a $C_s$, a contradiction.

**The chain.** Let $e\ne f$ be edges of one class. Take a chain $e=e_0,e_1,\dots,e_j=f$ as in the definition with the smallest possible $j$. So its edges are different. Two consecutive edges of the chain lie on a common cycle of length at most $s-2$, so a shortest cycle through them has length less than $\sigma$.

We show by induction that $e$ and $e_i$ lie on a common cycle of length less than $\sigma$ for $1\le i\le j$. This is true for $i=1$. Let it be true for $i\lt j$, and let $\Gamma$ be such a cycle through $e$ and $e_i$. Let $\Gamma_2$ be a cycle through $e_i$ and $e_{i+1}$ of length less than $\sigma$. If $e_{i+1}$ lies on $\Gamma$, we are done. Otherwise consider the part of $\Gamma_2$ that contains $e_{i+1}$, has its ends on $\Gamma$ and has no inner point on $\Gamma$. It is a path with two different ends, since both ends of $e_i$ lie on $\Gamma$ and on $\Gamma_2$. Its length is less than $\sigma$. Its ends divide $\Gamma$ into two arcs. Replace the arc that does not contain $e$ by this path. This gives a cycle through $e$ and $e_{i+1}$ of length less than $2\sigma\le s-2$. So a shortest cycle through $e$ and $e_{i+1}$ has length at most $s-2$, and then less than $\sigma$ by the previous step. ∎

(The step with $\Gamma_2$ is the one of Section 9.3 of page M, which refers to Section 5.1 of Liu, Yu and Zeng. As $H$ is bipartite, no odd cycles have to be treated here.)

## 8. Proofs of the theorems

Let $X=N^{1/n}\ge1$.

### 8.1 Theorem 1

Which proof covers which $n$ and $N$:

| range | proof |
|---|---|
| $n\lt n_3$, where $n_3$ is an absolute constant | Pikhurko's bound (2.1) |
| $n\ge n_3$ and $N\le n^{n/2}$ | Theorem M1 |
| $n\ge n_3$ and $N\gt n^{n/2}$ | Lemmas 1, 4 and 7 |

We choose $n_3\ge3$ such that for $n\ge n_3$ Lemma 7 holds, and $n\ge c_1\log2$ and $\sigma\le n-c_1$, with $c_1$ from Theorem M4 and $\sigma$ from Lemma 7. This is possible since $\sigma$ is a constant times $n^{19/20}$.

**Small n.** Let $n\lt n_3$. By (2.1) $\mathrm{ex}(N,C_{2n})\le17nXN\le17n_3\sqrt n XN$.

**Small N.** Let $n\ge n_3$ and $X\le\sqrt n$. Then $N^{2/n}=X^2\le\sqrt n X$, and Theorem M1 gives the claim.

**Large n and N.** Let $n\ge n_3$ and $X\gt\sqrt n$. Let $G$ be a graph with $N$ points and without $C_{2n}$. We show that $e(G)\le C\sqrt n XN$.

Let $G'$ be a bipartite subgraph of $G$ on the same points with $e(G)\le2e(G')$. Take $H$ from Section 6.1. By Lemma 4

$$e(G)\le2e(H)+C\sqrt n XN . \qquad(8.1)$$

Take the classes of Lemma 7. Let $K$ be a class, regarded as a graph on the ends of its edges, and let $x$ be a point of $K$. By Lemma 7 all points of $K$ have distance at most $\sigma\le n-c_1$ from $x$ in $H$. So Theorem M4 with $\varepsilon=1$, applied to $H$ in place of $G$, gives $e(F)\le2n|F|$ for every subgraph $F$ of $K$. Hence $K$ has an orientation with at most $d=2n$ outgoing edges at every point.

Every cycle of $H$ of length at most $2n$ lies in one class. So we can apply Lemma 1 with $r=n$, $d=2n$, $m=N$ and $\tau=\frac14$. Here $\log_2(1+\frac2\tau)=\log_29\lt3.2$. With $e(H)=\rho N$ we get $\rho\lt8$ or

$$\frac34\rho\le\sqrt{2n} X+5.2\cdot2n .$$

Since $n\lt\sqrt n X$, in both cases $e(H)\le C\sqrt n XN$. With (8.1) this proves Theorem 1. ∎

### 8.2 Theorem 2

As $\log2n\le n$, Theorem 1 implies that there is an absolute constant $A\ge1$ with

$$\mathrm{ex}(N,C_{2n})\le A\left(n+\sqrt n N^{1/n}\right)N\qquad\text{for all }n\ge2, N\ge1 . \qquad(8.2)$$

Let $N=R_k(C_{2n})-1$. We may assume $N\ge2$. The complete graph on $N$ points has a colouring with $k$ colours and without a $C_{2n}$ of one colour. Some colour has at least $\frac{N(N-1)}{2k}$ edges. So (8.2) gives $N-1\le2Ak(n+\sqrt n N^{1/n})$.

If $n\ge\sqrt n N^{1/n}$, then $N\le4Akn+1$. Otherwise $N\le2(N-1)\le8Ak\sqrt n N^{1/n}$, so

$$N\le\left(8Ak\sqrt n\right)^{n/(n-1)}=8Ak\sqrt n\cdot(8A)^{1/(n-1)}k^{1/(n-1)}n^{1/(2(n-1))}\le64\sqrt2A^2 k\sqrt n k^{1/(n-1)} ,$$

because $n^{1/(n-1)}\le2$ for $n\ge2$. In both cases $R_k(C_{2n})=N+1\le Ck(n+\sqrt n k^{1/(n-1)})$. ∎

### 8.3 Theorem 3

Let $x=X/\sqrt n$. In this proof $o(1)$ is a quantity that tends to 0 as $n\to\infty$, uniformly in $N$. We show

$$\mathrm{ex}(N,C_{2n})\le(1+o(1))nN+(4.92+o(1))\sqrt n XN . \qquad(8.3)$$

This implies Theorem 3. Let $G$ be a graph with $N$ points and without $C_{2n}$.

**First case:** $x\le4.92$. Here we do not pass to a bipartite graph. Take $H$ from Lemma M6. The lost edges are at most $c_2n^{1/10}XN=O(n^{3/5})N=o(1)nN$. Let $0\lt\varepsilon\lt1$ be fixed. Take the classes of Lemma M7. For large $n$ all points of a class have distance at most $c_3n^{19/20}\le n-c_1\varepsilon^{-2}$ from each other in $H$. By Theorem M4 each class can be oriented with out-degrees at most $d=\lceil(1+\varepsilon)n\rceil$. Lemma M5 with $r=n-400$, $m=N$ and $\beta=\varepsilon$ gives

$$(1-\varepsilon)e(H)\le N\left((1+\varepsilon)n+1+X'^2+X'\right),\qquad X'=\left(\frac N\varepsilon\right)^{1/(n-400)}=\varepsilon^{-1/(n-400)}X^{400/(n-400)}X .$$

Since $1\le X\le4.92\sqrt n$, we have $X'=(1+o(1))X$ for fixed $\varepsilon$. So $X'^2+X'\le X^2+o(1)n=(x^2+o(1))n$. As $\varepsilon$ is arbitrary, we get

$$e(G)\le(1+x^2+o(1))nN\le(1+4.92x+o(1))nN ,$$

and $xn=\sqrt n X$. This is (8.3).

**Second case:** $x\gt4.92$. Let $G'$ be a bipartite subgraph of $G$ on the same points with $e(G)\le2e(G')$. We choose a subgraph $H$ of $G'$, an integer $r$ and classes such that

$$e(G')\le e(H)+o(1)\sqrt n XN,\qquad N^{1/r}=(1+o(1))X, \qquad(8.4)$$

every cycle of $H$ of length at most $2r$ lies in one class, and the classes can be oriented with out-degrees at most $d=(1+o(1))n$.

- If $X\le n^2$, take $H$ from Lemma M6 for $G'$, the classes of Lemma M7, and $r=n-400$. The lost edges are at most $c_2n^{1/10}XN$, and $N^{1/r}=X^{400/(n-400)}X$ with $1\le X^{400/(n-400)}\le n^{800/(n-400)}=1+o(1)$.
- If $X\gt n^2$, take $H$ from Section 6.1, the classes of Lemma 7, and $r=n$. By Lemma 4 the graphs $G_1,G_2,G_3$ have at most $cn^{1/10}XN$ edges together. By Lemma 6 the graph $G_0$ has at most $(9b+48)XN$ edges, because $n^2+n+1\le3n^2\lt3X$.

In both cases the distances within a class are $O(n^{19/20})$. So Theorem M4 gives the orientation, with $d=\lceil(1+\varepsilon)n\rceil$ for every fixed $\varepsilon\gt0$ and all $n$ larger than a number that depends on $\varepsilon$.

Let $e(H)=\rho N$. We apply Lemma 1 with $\tau=\frac18$. If $\rho\lt16$, then $e(G)\le32N+o(1)\sqrt n XN$, and (8.3) holds. Otherwise, as $\log_2(1+\frac2\tau)=\log_217\lt4.0875$,

$$\frac78\rho\le\sqrt d N^{1/r}+6.0875d\le(1+o(1))n(x+6.0875) .$$

Here $\frac{16}7\lt2.2858$ and $\frac{16}7\cdot6.0875\lt13.915$, so $2\rho\le(1+o(1))n(2.2858x+13.915)$. For $x\gt4.92$ we have $12.915\lt2.63x$. So

$$2\rho\le(1+o(1))n(1+4.92x),\qquad e(G)\le2\rho N+o(1)\sqrt n XN\le(1+o(1))nN+(4.92+o(1))\sqrt n XN .$$

This is (8.3) and proves Theorem 3. ∎

## 9. What the program tests

The proof does not depend on any program. The program [code/cycles_every_length.py](code/cycles_every_length.py) tests the combinatorial steps on small graphs. It needs only the standard library of Python, uses fixed seeds, and takes about ten seconds. It prints one line for each test and ends with `ALL TESTS PASSED`, or with `FAILED` and exit status 1. Most tests also contain false versions, and the test fails if a false version is not caught.

1. Section 4.1: the properties (H1), (H2), (H3), the number of marks at a point, and the cost, on random graphs with classes. False versions: no deletion of outgoing edges; a smaller number of marks.
2. Lemma 2: the matrix, with exact fractions, and its entropy, for all ways to divide up to 11 edges into blocks that are not too large. False version: the bound $\log_2(D/1.9)$.
3. Lemma 3: that good walks are paths, step (3), and the number of good walks with given ends. False versions: no deletion of outgoing edges; the exponent $\frac{r-1}2$ for even $r$; classes that do not contain all cycles of length up to $2r$.
4. Inequality (4.2) and Lemma 1 as a whole, for graphs made from projective planes by taking copies of the lines. False version: half of the right side of (4.2).
5. Lemma 5 on random graphs. False version: no condition on the sets $S$.
6. The sampling (6.1) for all sets of picked points, the count in part (a) of Lemma 6 with $b=1$, and the bound for graphs without $C_4$. False versions: $Z(e)$ ignored; $Z(e)$ taken from the graph after the deletion of a further edge.
7. Lengthening by gadgets in Lemma 7, and the step with $\Gamma_2$. False version: no cycles of length 4.
8. The numerical constants of Sections 6 and 8.

The program does not test Lemmas 4, 6 and 7 as a whole, because they make sense only for very large graphs.

## 10. Quoted results

- Pikhurko's theorem (2.1). It is used for small $n$, and in page M. Any bound of the form $C(n)N^{1+1/n}$ is enough for small $n$.
- From page M ([first part](proof-cycles-middle.md), [second part](proof-cycles-middle-2.md)): Theorems M1 and M4, Lemmas M5, M6 and M7, Claims M8 and M9, and Sections 8.1 to 8.4, as stated in Section 5. They are proved there.
- Standard facts on entropy.

The lower bound of Liu, Yu and Zeng is used only for the comparison after Theorem 2.

This text has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
