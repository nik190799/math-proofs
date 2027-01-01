# Lower bounds for Ramsey numbers of short even cycles in many colours

Worked out with the help of an AI assistant. No human expert has read this proof.

**Status.** Not peer reviewed. The graphs behind the first theorem are due to Korsky (December 2026); the order of growth for several fixed cycle lengths was known or follows from published decompositions (Section 1). Some of the preprints we build on or compare with are themselves not refereed.

## 0. Results

$`R_k(C_{2n})`$ is the least *N* such that every colouring of the edges of the complete graph $`K_N`$ with *k* colours contains a cycle of length $2n$ in one colour. Throughout *n* ≥ 3 and *k* ≥ 1 are integers, $\log$ is the natural logarithm, and

```math
d = 2\lfloor n/2\rfloor+\lfloor n/3\rfloor ,\qquad D = \lceil 3(n-1)/2\rceil .
```

Always $d-1 \le (4n-3)/3$, and $D = 3\lfloor n/2\rfloor$ for odd *n*, $D = 3\lfloor n/2\rfloor-1$ for even *n*.

**Theorem 1.** (a) For all *n* ≥ 3 and *k* ≥ 1

```math
R_k(C_{2n}) \ge 0.16\, k^{1+1/(d-1)} ,
```

and for *n* ≥ 6 the constant 0.16 may be replaced by 0.28. In particular $`R_k(C_{2n}) \ge 0.16\, k^{1+3/(4n-3)}`$.

(b) $`R_k(C_{2n}) \ge (1/2-o(1))\, k^{1+1/(d-1)}`$, uniformly as $n \to \infty$ and $k^{1/n} \to \infty$.

(c) $`R_k(C_{2n}) \ge (2-o(1))\, k^{1+1/(D-1)}`$, uniformly as $n \to \infty$ and $k^{1/n} \to \infty$.

"Uniformly" means: for every $`\varepsilon > 0`$ there is a *C* such that the bound with $\varepsilon$ in place of $o(1)$ holds whenever $n \ge C$ and $k^{1/n} \ge C$. In (c) the exponent is smaller than in (b) and the constant is larger.

**Theorem 2.** Let $e = 5n/2-1$ for even *n*, and for odd *n* let $e = 5(n-1)/2$ or $e = 5(n-1)/2+1$, according as $(n-1)/2$ is even or odd.

(a) For every prime power *q* and every *n* ≥ 3 there is a bipartite graph without cycles of length at most $2n$, with classes of $q^e$ and $q^{e-1}$ vertices; the vertices of the first class have degree *q*, those of the second class have degree $q^2$.

(b) For all *n* ≥ 3 and *k* ≥ 1

```math
R_k(C_{2n}) \ge \frac{1}{44}\, k\, \min\left( k^{4/(5n-6)},\ n\, k^{2/(5n-6)} \right).
```

**Theorem 3.** Let *n* be fixed and $k \to \infty$.

(a) For *n* ≥ 3

```math
\liminf_{k\to\infty} \frac{R_k(C_{2n})}{k^{D/(D-1)}} \ge n\left(\frac{2(n-1)}{n^2}\right)^{D/(D-1)} .
```

(b) For *n* ≥ 4

```math
\limsup_{k\to\infty} \frac{R_k(C_{2n})}{k^{d/(d-1)}} \ge 2^{-1/(d-1)} ,\qquad
\liminf_{k\to\infty} \frac{R_k(C_{2n})}{k^{d/(d-1)}} \ge (1-2^{-d})\,2^{-d/(d-1)} .
```

The cases in which this gives something for short cycles (decimals rounded down):

| cycle | power of *k* | liminf at least | limsup at least | from |
|---|---|---|---|---|
| $`C_8`$ | $k^{5/4}$ | 1.1738 | 1.1738 | (a) |
| $`C_{12}`$ | $k^{8/7}$ | 1.3879 | 1.3879 | (a) |
| $`C_{14}`$ | $k^{8/7}$ | 0.4510 (but see below) | 0.9057 | (b) |
| $`C_{16}`$ | $k^{10/9}$ | 0.4624 | 0.9258 | (b) |

For $`C_{14}`$ the liminf in the table is not the best one: an older graph with repeated halving gives about 0.81 (Section 1). Only the limsup is a gain there. For $`C_6`$ part (a) gives 8/9, which we had [before](proof-cycles-6-10.md), and for $`C_{10}`$ Theorem 3 is weaker than what we had before.

**Lengths that grow with the number of colours.** Let $n = (\alpha+o(1))\log k/\log\log k$ with a fixed $`\alpha > 0`$. Each bound then has the form $`R_k(C_{2n}) \ge k(\log k)^{\gamma-o(1)}`$, and the table shows $\gamma$.

| range of $\alpha$ | $\gamma$ before | $\gamma$ now | from | gain |
|---|---|---|---|---|
| $\alpha \le 1/3$ | $2/(3\alpha)$ | $3/(4\alpha)$ | Theorem 1 | $1/(12\alpha)$ |
| $1/3$ to $7/20$ | $1/2+1/(2\alpha)$ | $3/(4\alpha)$ | Theorem 1 | $1/(4\alpha)-1/2$ |
| $7/20$ to $2/5$ | $1/2+1/(2\alpha)$ | $1+2/(5\alpha)$ | Theorem 2 | $1/2-1/(10\alpha)$ |
| $2/5$ to $3/5$ | $1/2+1/(2\alpha)$ | $4/(5\alpha)$ | Theorem 2 | $3/(10\alpha)-1/2$ |
| $3/5$ to 1 | $1/2+1/(2\alpha)$ | the same | Liu, Yu and Zeng | none |
| $\alpha \ge 1$ | 1 | the same | known | none |

For example, at $\alpha = 1/2$ the exponent goes from 1.5 to 1.6. What stands under "before" is explained in Section 7. Nothing is gained for $\alpha \ge 3/5$, and for fixed *n* Theorem 2 is much weaker than Theorem 1.

## 1. Credit, and what is new

**Korsky's graphs.** Korsky, [hexagonmath 2612.02113](https://hexagonmath.org/2612.02113v1) (14 December 2026), constructs for *n* ≥ 7 and every power *q* of 2 a *q*-regular bipartite graph with $2q^d$ vertices and without $`C_{2n}`$. These are the graphs behind Theorem 1(a), (b) and Theorem 3(b), and the exponent $1/(d-1)$ is due to them. The proof is repeated here in Section 3, in our words, because it is short, because we also need $3 \le n \le 6$, and because we need the group and not only the graph.

**Earlier graphs and decompositions.**
- F. Lazebnik, V. A. Ustimenko and A. J. Woldar, *A new series of dense graphs of high girth*, Bull. Amer. Math. Soc. 32 (1995) 73–79, give graphs without cycles of length at most $2n$ which correspond to the exponent $1/(D-1)$.
- F. Lazebnik and A. J. Woldar, *General properties of some families of graphs defined by systems of equations*, J. Graph Theory 38 (2001) 65–86, decompose complete bipartite graphs into copies of graphs given by equations, and note that this bounds Ramsey numbers. Lemma 1 below is a version of this. With the graphs just named, and halving of the vertex set as in Y. Li and K.-W. Lih, *Multi-color Ramsey numbers of even cycles*, European J. Combin. 30 (2009) 114–118, this already gives the orders $k^{5/4}$ for $`C_8`$ and $k^{8/7}$ for $`C_{12}`$ without logarithms. The graphs of T. A. Terlep and J. Williford, *Graphs from generalized Kac–Moody algebras*, SIAM J. Discrete Math. 26 (2012) 1112–1120, give the order $k^{8/7}$ for $`C_{14}`$ in the same way. We did not find these three orders stated, but they follow in a few lines. So for $`C_8`$, $`C_{12}`$, $`C_{14}`$ we add only constants. By summing over all halvings the older graphs give about 0.69 for $`C_8`$ and 0.81 for $`C_{12}`$ and $`C_{14}`$, all as liminf.
- Quintero, [hexagonmath 2612.05600](https://hexagonmath.org/2612.05600v1) (21 December 2026), uses a group of matrices over truncated polynomials and the degree of a trace to forbid all short even cycles, with the exponent $1/(D-1)$, for Ramsey numbers of suspensions of even cycles. The group in Section 4 is of the same kind.
- Taking copies of the vertices of one class is an older idea; see Lazebnik, Ustimenko and Woldar, *Properties of certain families of 2k-cycle-free graphs*, J. Combin. Theory Ser. B 60 (1994) 293–298.

**Long cycles.** Liu, Yu and Zeng, [arXiv 2612.43706](https://arxiv.org/abs/2612.43706) (27 December 2026), prove for all $k, n \ge 2$, with an absolute constant $`c > 0`$ that is not computed,

```math
R_k(C_{2n}) \ge c\,k\,\max\left( n,\ \sqrt{n}\;k^{1/(2n-2)} \right).
```

This is the bound to beat in the second table, and it remains the best one for $`3/5 < \alpha < 1`$.

**Bipartite graphs with two degrees.** Z. Füredi, F. Lazebnik, Á. Seress, V. A. Ustimenko and A. J. Woldar, *Graphs of prescribed girth and bi-degree*, J. Combin. Theory Ser. B 64 (1995) 228–239, construct graphs with two given degrees and large girth. As quoted in later papers, their bound for degrees *q*, $q^2$ and girth $2n+2$ is of order $q^{4n-6}$, while Theorem 2(a) has order $q^{e}$ with $e \le (5n-2)/2$. For small *n* there are smaller classical graphs, with degrees $q+1$ and $q^2+1$: the generalised quadrangles for *n* = 3, and for *n* = 6, 7 and odd powers *q* of 2 the generalised octagons. For *n* ≥ 4 we have $`e < 4n-6`$.

**What we believe to be new.** As far as we found: the explicit constants in Theorem 1, valid for all *k* and *n*, and with them the gain for growing *n* up to $\alpha = 7/20$; the graphs in Theorem 2(a) and the gain for $`7/20 < \alpha < 3/5`$; the constants in Theorem 3, except the liminf for $`C_{14}`$; and for $`C_{16}`$ and longer fixed cycles the bound of Theorem 1 with a stated constant and no logarithm. Our search was limited: we did not reach MathSciNet or Google Scholar, and we read several older papers only as quoted in later ones.

## 2. Tools

$`f(N) = f_{2n}(N)`$ is the least number of colours in a colouring of the edges of $`K_N`$ without a one-coloured $`C_{2n}`$; $f(1) = 0$. It is nondecreasing, and $f(N) \le k$ implies $`R_k(C_{2n}) > N`$. "$`K_{X,Y}`$ splits into *M* classes" means that the edges of the complete bipartite graph with classes *X*, *Y* can be coloured with *M* colours without a one-coloured $`C_{2n}`$. Then the same holds for subsets of *X* and *Y*. Since a cycle is connected, colours may be used again on vertex-disjoint parts.

A *system* consists of a set *X* of points and maps $`F_1,\dots,F_a : X \to \mathbb{Z}_M`$. Its graph $\Gamma$ is bipartite, with the classes *X* and $`\lbrace 1,\dots,a\rbrace \times \mathbb{Z}_M`$; the elements of the second class are called lines, and *p* is joined to the lines $`(i,F_i(p))`$, $1 \le i \le a$. We write $\Gamma^{(s)}$ for the graph in which every line is replaced by *s* copies with the same neighbours. Taking *t* disjoint copies of a system multiplies the number of points and the number *M* by *t*, and keeps *a*.

**Lemma 1 (splitting).** For a system and *s* ≥ 1 let $`Y = \lbrace 1,\dots,a\rbrace \times \mathbb{Z}_M \times \lbrace 1,\dots,s\rbrace`$. The edges of $`K_{X,Y}`$ can be coloured with *M* colours so that every class is isomorphic to $\Gamma^{(s)}$.

*Proof.* Give the edge between *p* and $(i,m,c)$ the colour $`m-F_i(p)`$. In the class of colour *z* the point *p* is joined to $`(i,F_i(p)+z,c)`$ for all *i*, *c*. Renaming the lines $(i,m,c)$ as $(i,m-z,c)$ gives $\Gamma^{(s)}$. ∎

**Lemma 2 (copies of lines).** Let $\Gamma$ be a bipartite graph with classes *P*, *L* and without cycles of length at most $2n$. Let *G* be a bipartite graph with classes *X*, *Y*, and let $\varphi$ map *X* injectively into *P*, map *Y* into *L* so that every line is the image of at most $n-1$ elements of *Y*, and map edges to edges. Then *G* has no $`C_{2n}`$. In particular $\Gamma^{(s)}$ has no $`C_{2n}`$ for $s \le n-1$.

*Proof.* This is [Lemma 3 of an earlier page](proof-cycles-6-10.md) with $c = n$. We repeat the argument. A $`C_{2n}`$ in *G* goes to a closed walk of length $2n$ in $\Gamma$ through *n* different points. Its edges form a connected graph with at most $2n$ edges and without cycles, that is, a tree. A closed walk uses each edge of a tree an even number of times, so the tree has at most *n* edges and at most $n+1$ vertices. As *n* of them are points, there is only one line. All *n* vertices of the cycle in *Y* are mapped to it, a contradiction. ∎

**Lemma 3 (rounds).** Let $`K_{X,Y}`$ with $|X| = |Y| = m$ split into *M* classes, and let *g* be even. Then $f(gm) \le (g-1)M+f(m)$.

*Proof.* Take *g* groups of *m* points. The pairs of groups split into $g-1$ perfect matchings of $`K_g`$. For each matching use *M* new colours, the same for all its pairs of groups. Inside all groups use the same $f(m)$ colours. ∎

**Lemma 4 (stars).** Let *g* ≥ 2 and let $`K_{X,Y}`$ with $|X| = h$, $|Y| = (g-1)h$ split into *C* classes. Then $f(2gh) \le gC+f(2h)$.

*Proof.* Take *g* groups, each consisting of two halves $`A_i`$, $`B_i`$ of *h* points, $1 \le i \le g$. Group *i* has *C* colours of its own. For $`i < j`$ the pairs between $`A_i`$ and $`A_j`$ and the pairs between $`B_i`$ and $`B_j`$ are coloured by group *i*; the pairs between $`A_j`$ and $`B_i`$ and between $`B_j`$ and $`A_i`$ by group *j*. So group *i* has to colour all pairs between $`A_i`$ and the union of the $`A_j`$, $`j > i`$, and the $`B_j`$, $`j < i`$; and all pairs between $`B_i`$ and the union of the $`B_j`$, $`j > i`$, and the $`A_j`$, $`j < i`$. These are two complete bipartite graphs with classes of *h* and $(g-1)h$ points and without a common vertex, so the same *C* colours do for both. Inside the groups use $f(2h)$ further colours. ∎

**Lemma 5 (recursion).** Let $\delta \ge 3$ be an integer and suppose that for every power $q = 2^i$, *i* ≥ 1, a complete bipartite graph with two classes of $q^{\delta}$ points splits into $q^{\delta-1}$ classes. Put

```math
A = A_\delta = \frac{2^{\delta}-1}{2^{\delta-1}-1} = 2+\frac{1}{2^{\delta-1}-1} \le \frac73 .
```

Then for every power *q* of 2, including *q* = 1,

(2.1) $f(q^{\delta}) \le A(q^{\delta-1}-1)$, and $f(gq^{\delta}) \le (g-1)q^{\delta-1}+A(q^{\delta-1}-1)$ for *g* = 1 and for all even *g*.

Moreover $f(N) \le 2^{\delta+1}N^{(\delta-1)/\delta}$ for all *N* ≥ 1.

*Proof.* For *q* = 1 the first claim is $f(1) = 0$. If it holds for *q*, Lemma 3 with $g = 2^{\delta}$ gives $f((2q)^{\delta}) \le (2^{\delta}-1)q^{\delta-1}+A(q^{\delta-1}-1)$, and this equals $A((2q)^{\delta-1}-1)$ because $2^{\delta}-1 = A(2^{\delta-1}-1)$. (For *q* = 1 the two classes in Lemma 3 are single points, and one colour is enough.) The second claim is Lemma 3 once more. For the last claim let *q* be the least power of 2 with $q^{\delta} \ge N$. Then $`q < 2N^{1/\delta}`$ and $f(N) \le \frac73 q^{\delta-1} \le \frac73 2^{\delta-1}N^{(\delta-1)/\delta}$. ∎

**Lemma 6 (groups).** Let *P* be a finite group and let $`U_y`$, $y \in Y$, be *a* subgroups of the same order *b*. Let the points be the elements of *P*, and let the lines be the pairs $`(y,gU_y)`$; the point *p* is on the lines $`(y,pU_y)`$. This is a system with *a* maps, $M = |P|/b$, and *b* points on every line. If its graph contains a cycle of length $2j$, *j* ≥ 2, there are $`y_1,\dots,y_j \in Y`$ with $`y_i \ne y_{i+1}`$ for $1 \le i \le j$ ($`y_{j+1} = y_1`$) and $`h_i \in U_{y_i}`$, $`h_i \ne 1`$, with $`h_1h_2\cdots h_j = 1`$.

*Proof.* Number the cosets of each $`U_y`$ by $`\mathbb{Z}_M`$; this gives the maps. Let $`p_0,l_1,p_1,\dots,l_j,p_j = p_0`$ be the cycle and $`y_i`$ the direction of $`l_i`$. Then $`p_i = p_{i-1}h_i`$ with $`h_i \in U_{y_i}`$, and $`h_i \ne 1`$ as the points differ. The lines $`l_i`$ and $`l_{i+1}`$ are different and both contain $`p_i`$, so they have different directions. The product of the $`h_i`$ is $`p_0^{-1}p_0 = 1`$. ∎

We use Lemma 6 for a quotient $P = G/H$, where *H* is a normal subgroup that meets each $`U_y \subset G`$ only in 1. The images of the $`U_y`$ in *P* still have order *b*, and a cycle of length $2j$ gives a product $`h_1\cdots h_j \in H`$ with $`h_i`$ as in the lemma.

We call $`y_1,\dots,y_j`$ with $`y_i \ne y_{i+1}`$ for all *i*, cyclically, a *proper* sequence.

## 3. Theorem 1(a) and (b): Korsky's graphs

### 3.1 The group

Let *n* ≥ 3, $q = 2^i$ with *i* ≥ 1, $`F = \mathbb{F}_q`$, $r = \lfloor n/2\rfloor$. Let *G* be the group of all $2\times 2$ matrices *g* over $F[t]/(t^{r+1})$ with $\det g = 1$ and $g \equiv 1 \bmod t$. The entries $`g_{11}`$, $`g_{12}`$, $`g_{21}`$ may be prescribed (with constant terms 1, 0, 0) and determine $`g_{22}`$, so $|G| = q^{3r}$. For $y \in F$ put

```math
N_y = \begin{pmatrix} y & 1\\ y^2 & y\end{pmatrix} = \begin{pmatrix} 1\\ y\end{pmatrix}\begin{pmatrix} y & 1\end{pmatrix},\qquad U_y = \lbrace 1+btN_y : b \in F\rbrace .
```

In characteristic 2 we have $`N_y^2 = 0`$ and $`\det N_y = \mathrm{tr}\,N_y = 0`$, so $`U_y`$ is a subgroup of *G* of order *q*. Since the row $(z, 1)$ times the column with entries 1, *y* is $z+y$,

(3.1) $`\mathrm{tr}(N_{y_1}N_{y_2}\cdots N_{y_j}) = \prod_{i=1}^{j}(y_i+y_{i+1})`$, with $`y_{j+1} = y_1`$,

which is not zero for a proper sequence.

Let $`E_{12}`$ be the matrix with a single 1 in the upper right corner. Let *H* be the set of all elements $`(1+u)I+\beta t^rE_{12}`$, where $`u = \sum u_jt^j`$ runs over the polynomials with $`n/3 < j < n/2`$ in all terms, and $\beta \in F$, with $\beta = 0$ for odd *n*.

- All *j* that occur in *u* satisfy $`2j > 2n/3 > r`$. So a product of two such polynomials is $0 \bmod t^{r+1}$; in particular $\det = (1+u)^2 = 1+u^2 = 1$, and *H* is a subgroup of *G*. It is central, because *I* is, and because $`t^rE_{12}`$ commutes with every $g \equiv 1 \bmod t$.
- For odd *n* there are $r-\lfloor n/3\rfloor$ coefficients $`u_j`$. For even *n* there are $r-1-\lfloor n/3\rfloor$ of them, and $\beta$. So $|H| = q^{r-\lfloor n/3\rfloor}$ and $P = G/H$ has order $q^{d}$.
- *H* meets $`U_y`$ only in 1. For *n* = 3 we have *H* = 1. For *n* ≥ 4 we have *r* ≥ 2, and $`j > n/3 > 1`$ for all *j* in *u*; so the elements of *H* have no term with $t^1$.

**Lemma 7 (Korsky).** If $`y_1,\dots,y_j`$ is a proper sequence, $2 \le j \le n$, $`h_i \in U_{y_i}`$, $`h_i \ne 1`$ and $`h_1\cdots h_j \in H`$, then *j* is even and $`2n/3 < j < n`$. In particular the system of Lemma 6 for *P* has no $`C_{2n}`$.

*Proof.* Let $`h_i = 1+b_itN_{y_i}`$, $`b_i \ne 0`$, and let *W* be the product of these matrices over $F[t]$, without reduction. Then $\det W = 1$, and $`W = (1+u)I+\beta t^rE_{12}+t^{r+1}V`$ for some matrix *V* over $F[t]$. Hence

```math
\det(W-(1+u)I) = \det(\beta t^rE_{12}+t^{r+1}V) = t^{2r+2}\det V-\beta t^{2r+1}V_{21} .
```

This is $0 \bmod t^{n+1}$: for even $n = 2r$ clearly, and for $n = 2r+1$ because then $\beta = 0$. On the other hand the determinant is $`(1+u)^2+(1+u)\,\mathrm{tr}\,W+1 = u^2+(1+u)\,\mathrm{tr}\,W`$ in characteristic 2. So $`(1+u)\,\mathrm{tr}\,W \equiv u^2 \bmod t^{n+1}`$. As $`3j' > n`$ for all exponents $`j'`$ in *u*, we have $u^3 \equiv 0 \bmod t^{n+1}$. Multiplying by $1+u+u^2$ (note $(1+u)(1+u+u^2) = 1+u^3$) we get

(3.2) $`\mathrm{tr}\,W \equiv u^2 \bmod t^{n+1}`$.

By (3.1) the coefficient of $t^j$ in $`\mathrm{tr}\,W`$ is $`\prod b_i\prod(y_i+y_{i+1}) \ne 0`$. Since $j \le n$, the polynomial $`u^2 = \sum u_i^2t^{2i}`$ has a term with $t^j$. So $j = 2i$ with $`n/3 < i < n/2`$. ∎

So by Lemma 1 with *s* = 1 the complete bipartite graph with two classes of $q^{d}$ points splits into $q^{d-1}$ classes (here $a = b = q$, and the number of lines is $q\cdot q^{d-1}$). This is the hypothesis of Lemma 5 with $\delta = d$; note *d* ≥ 3.

### 3.2 The constant in Theorem 1(a)

Let $`A = A_d`$, and let *q* be the largest power of 2 (possibly 1) with $A(q^{d-1}-1) \le k$. Put $Q = q^{d-1}$. Let *g* be the largest number among 1, 2, 4, 6, … with $(g-1)Q+A(Q-1) \le k$. By (2.1) $`R_k(C_{2n}) > gq^d = gqQ`$.

By the choice of *q* we have $`k < A(2^{d-1}Q-1)`$. If *g* = 1, then $`k < Q+A(Q-1) < (1+A)Q`$. If *g* ≥ 2, then $`k < (g+1)Q+A(Q-1) < (g+1+A)Q`$. In this case also $`(g-1)Q+A(Q-1) < A(2^{d-1}Q-1)`$, so $`g-1 < A(2^{d-1}-1) = 2^d-1`$, and as *g* is even, $2 \le g \le 2^d-2$. Since $Q^{d/(d-1)} = qQ$,

(3.3) $`R_k(C_{2n})\,k^{-d/(d-1)} > g\,B^{-d/(d-1)}`$, with $B = 1+A$ for *g* = 1 and $B = g+1+A$ for *g* ≥ 2.

As a function of a real variable *g*, $g(g+1+A)^{-d/(d-1)}$ increases up to $g = (d-1)(1+A)$ and then decreases. So the right side of (3.3) is at least the least of three numbers, belonging to *g* = 1, *g* = 2 and $g = 2^d-2$; in the last case $B = 2^d-1+A = 2^{d-1}A$.

| *d* | *g* = 1 | *g* = 2 | $g = 2^d-2$ |
|---|---|---|---|
| 3 (*n* = 3) | 0.1643 | 0.1623 | 0.2104 |
| 5 (*n* = 4, 5) | 0.2464 | 0.2630 | 0.3783 |
| at least 8 (*n* ≥ 6) | at least 0.2840 | at least 0.3172 | at least 0.44 |

For the last row: $d/(d-1) \le 8/7$ and $`A \le A_8 = 255/127 < 2.0079`$. So the first entry is at least $`3.0079^{-8/7} > 0.2840`$, and the second at least $`2\cdot 5.0079^{-8/7} > 0.3172`$. For the third, $2^{d-1}A = 2^d(1-2^{-d})/(1-2^{1-d}) \le 1.004\cdot 2^d$, and $(2^d)^{d/(d-1)} = 2^d\cdot 2^{d/(d-1)}$; so the entry is at least $`(1-2^{1-d})\,1.004^{-8/7}\,2^{-8/7} > 0.44`$. This proves Theorem 1(a); the last sentence there follows from $d-1 \le (4n-3)/3$. ∎

### 3.3 Theorem 1(b)

Let *q*, *Q*, *A* be as in 3.2 and $\kappa = k/Q$. We may assume $k^{1/n} \ge 4$; then $k \ge 2^d-1 = A(2^{d-1}-1)$ because $d \le 4n/3$, and so *q* ≥ 2. For a power $`q'`$ of 2 let $`Q' = q'^{\,d-1}`$ and $`\kappa' = k/Q'`$. If $`\kappa' \ge 8`$, let *g* be the largest even number with $`(g-1)Q'+A(Q'-1) \le k`$; then $`(g+1+A)Q' > k`$, so $`g > \kappa'-4`$ and by (2.1)

(3.4) $`R_k(C_{2n}) > gq'Q' > (1-4/\kappa')\,q'k`$.

*Case* $\kappa \ge n$. Use (3.4) with $`q' = q`$. By the choice of *q*, $`k < 2^{d-1}AQ`$, so $`k^{1/(d-1)} < 2A^{1/(d-1)}q = (2+o(1))q`$, and $`R_k(C_{2n}) \ge (1/2-o(1))k^{1+1/(d-1)}`$.

*Case* $`\kappa < n`$. Use (3.4) with $`q' = q/2`$. Here $`\kappa' = 2^{d-1}\kappa \ge 2^{d-1}A(1-1/Q) \ge 2^{d-1}`$ tends to infinity, and $k^{1/(d-1)} = q\kappa^{1/(d-1)} \le n^{1/(d-1)}q = (1+o(1))q$. So again $`R_k(C_{2n}) \ge (1-o(1))\,(q/2)\,k \ge (1/2-o(1))k^{1+1/(d-1)}`$. ∎

*Remark.* Copies of lines do not help in this section. For *n* = 7 the graph has cycles of length 12 in the cases we computed, and with two copies of every line a $`C_{14}`$ appears (Section 8).

## 4. Theorem 1(c): a smaller subgroup, and copies of lines

### 4.1 The graph

Let *q* be any prime power, *n* ≥ 3, $r = \lfloor n/2\rfloor$, and *G* as in 3.1 over $`F = \mathbb{F}_q`$. Now put

```math
N_y = \begin{pmatrix} y & 1\\ -y^2 & -y\end{pmatrix} = \begin{pmatrix} 1\\ -y\end{pmatrix}\begin{pmatrix} y & 1\end{pmatrix},\qquad U_y = \lbrace 1+btN_y : b \in F\rbrace .
```

Again $`N_y^2 = 0`$ and $`\det N_y = \mathrm{tr}\,N_y = 0`$, and for a proper sequence

(4.1) $`\mathrm{tr}(N_{y_1}\cdots N_{y_j}) = \prod_{i=1}^{j}(y_i-y_{i+1}) \ne 0`$.

Let $`H = \lbrace 1+\beta t^rE_{12} : \beta \in F\rbrace`$ for even *n* and *H* = 1 for odd *n*. As before *H* is central and meets $`U_y`$ only in 1 (for even *n* we have *r* ≥ 2). The order of $P = G/H$ is $q^D$.

**Lemma 8.** The graph of Lemma 6 for this *P* has no cycle of length at most $2n$.

*Proof.* Let *W* be the product over $F[t]$ of *j* factors $`1+b_itN_{y_i}`$, $`b_i \ne 0`$, for a proper sequence, $2 \le j \le n$, and suppose that it reduces to an element of *H*. Then $`W-1 = \beta t^rE_{12}+t^{r+1}V`$, and as in Lemma 7 $\det(W-1) \equiv 0 \bmod t^{n+1}$. But $\det W = 1$, so $`\det(W-1) = 2-\mathrm{tr}\,W`$. By (4.1) the coefficient of $t^j$ in $`\mathrm{tr}\,W`$ is not zero, although $1 \le j \le n$. Contradiction. ∎

Put $M = q^{D-1}$. By Lemmas 1, 2 and 8, *t* disjoint copies of the system and $s \le n-1$ copies of the lines give:

(4.2) For all *t* ≥ 1 and $1 \le s \le n-1$, the complete bipartite graph with classes of $tq^D$ and $stq^D$ points splits into $tM$ classes.

### 4.2 The colouring

*First step.* $f(q^D) \le 6M$. By (4.2) with $s = t = 1$ for powers of 2, Lemma 5 applies with $\delta = D \ge 3$. Let $`q_1`$ be the largest power of 2 with $`q_1 \le q`$, so $`q < 2q_1`$. Let *g* be the least even number with $`gq_1^D \ge q^D`$; then $`g-1 < (q/q_1)^D+1`$. By (2.1)

```math
f(q^D) \le \left(\frac{q^D}{q_1^D}+1\right)q_1^{D-1}+\frac73 q_1^{D-1} \le 2q^{D-1}+q^{D-1}+\frac73 q^{D-1} < 6M .
```

*Second step.* $f(2tq^D) \le (2t-1)M+6M = (2t+5)M$, by Lemma 3 with $2t$ groups of $q^D$ points and (4.2) with $s = t = 1$.

*Third step.* By (4.2) with $s = n-1$ and Lemma 4 with $g = n$, $h = tq^D$, $C = tM$,

(4.3) $f(2ntq^D) \le ntM+(2t+5)M$ for every prime power *q* and every *t* ≥ 1.

### 4.3 End of the proof

Let *q* be the largest prime with $(n^2+2n+5)q^{D-1} \le k$, and let *t* be the largest integer with $(nt+2t+5)M \le k$, $M = q^{D-1}$. Then $t \ge n$, and $`k < (n(t+1)+2(t+1)+5)M`$. By (4.3) $`R_k(C_{2n}) > 2ntq^D = 2ntqM`$, so

```math
\frac{R_k(C_{2n})}{2qk} > \frac{nt}{nt+2t+n+7} \ge \left(1+\frac3n+\frac7{n^2}\right)^{-1} \to 1 .
```

It remains to compare *q* with $k^{1/(D-1)}$. If $q^{+}$ is the next prime, then $`q^{+} > (k/(n^2+2n+5))^{1/(D-1)} = (1-o(1))k^{1/(D-1)}`$, because $D-1 \ge (3n-5)/2$ and so $(n^2+2n+5)^{1/(D-1)} \to 1$. As $k^{1/n} \to \infty$ and $D-1 \le 3n/2$, also $k^{1/(D-1)} \to \infty$. Hence $q \to \infty$, and $q/q^{+} \to 1$ by the prime number theorem (in the form: the ratio of consecutive primes tends to 1). So $q \ge (1-o(1))k^{1/(D-1)}$, which proves Theorem 1(c). ∎

The free number *t* of disjoint copies is needed here: with *t* = 1 the colouring would serve only values of *k* close to $(n+7)q^{D-1}$, and between consecutive primes $q^{D-1}$ can grow by an unbounded factor when $n \to \infty$.

## 5. Theorem 2: degrees *q* and $q^2$

### 5.1 The group

Let *q* be a prime power, $`F = \mathbb{F}_{q^2}`$ and $\bar c = c^q$ for $c \in F$; the fixed elements of this automorphism form $`\mathbb{F}_q`$. Let $\Lambda$ be the ring of polynomials $`\sum c_iw^i`$, $`c_i \in F`$, with the rule $wc = \bar cw$. The elements of $\Lambda$ that are divisible by $w^m$ form a two-sided ideal. Let *n* ≥ 3, $r = \lfloor n/2\rfloor$, $m = r+1$, and $`\Lambda_m = \Lambda/(w^m)`$.

For $`y \in \mathbb{F}_q`$ let $`N_y`$ be as in 4.1. Its entries lie in $`\mathbb{F}_q`$ and commute with everything in $\Lambda$. So $`(cwN_y)(c'wN_y) = cw\,c'w\,N_y^2 = 0`$, and

```math
U_y = \lbrace 1+cwN_y : c \in F\rbrace
```

is a group of order $q^2$.

*An involution.* Write $\sigma(c) = \bar c$; then $cw = w\sigma(c)$. Put $`(\sum c_iw^i)^{\ast} = \sum w^i\sigma(c_i)`$. This map is additive, and it reverses products: $`(cw^i\cdot c'w^j)^{\ast} = (c\,\sigma^i(c')w^{i+j})^{\ast} = w^{i+j}\sigma(c)\sigma^{i+1}(c')`$, and $`(c'w^j)^{\ast}(cw^i)^{\ast} = w^j\sigma(c')w^i\sigma(c) = w^{i+j}\sigma^{i+1}(c')\sigma(c)`$. Moreover $(cw)^{\ast} = w\bar c = cw$. It acts on $`\Lambda_m`$ as well. For a $2\times 2$ matrix *g* over $\Lambda$ or $`\Lambda_m`$ let

```math
g^{+} = J^{-1}(g^{\ast})^{T}J,\qquad J = \begin{pmatrix} 0 & 1\\ -1 & 0\end{pmatrix},
```

where $\ast$ is applied to every entry. Then $(gh)^{+} = h^{+}g^{+}$. A direct calculation gives

(5.1) $`N_y^TJ = -JN_y`$.

The entries of $`cwN_y`$ are fixed by $\ast$, so $`(1+cwN_y)^{+} = 1-cwN_y = (1+cwN_y)^{-1}`$.

Let $`P_0`$ be the set of all $2\times 2$ matrices *g* over $`\Lambda_m`$ with $g \equiv 1 \bmod w$ and $g^{+}g = 1$. Such *g* are invertible, and $`P_0`$ is a finite group, whose order is a power of the prime dividing *q*. It contains all $`U_y`$.

**Lemma 9.** $`|P_0| \le q^{5r}`$ for even *r* and $`|P_0| \le q^{5r+1}`$ for odd *r*.

*Proof.* For $1 \le i \le r+1$ let $`P_0(i)`$ be the subgroup of the elements that are $1 \bmod w^i$. For $i \le r$ the map that sends $1+Xw^i+\cdots$ to the matrix *X* over *F* is a homomorphism from $`P_0(i)`$ to an additive group, with kernel $`P_0(i+1)`$. As $(xw^i)^{\ast} = w^i\bar x = \sigma^{i+1}(x)w^i$, the coefficient of $w^i$ in $g^{+}g = 1$ gives $`J^{-1}X'^{T}J+X = 0`$, where $`X' = X`$ for odd *i* and $`X' = \bar X`$ (entry by entry) for even *i*. For a matrix *X* with rows $`(x_1,x_2)`$, $`(x_3,x_4)`$ the matrix $J^{-1}X^TJ$ has the rows $`(x_4,-x_2)`$, $`(-x_3,x_1)`$. So for odd *i* the condition is $`x_4 = -x_1`$, which leaves $q^6$ matrices. For even *i* it is $`\bar x_4 = -x_1`$, $`\bar x_2 = x_2`$, $`\bar x_3 = x_3`$, which leaves $q^2\cdot q\cdot q = q^4$ matrices. Among $1,\dots,r$ there are $\lceil r/2\rceil$ odd and $\lfloor r/2\rfloor$ even numbers, and $6\lceil r/2\rceil+4\lfloor r/2\rfloor$ is $5r$ or $5r+1$. ∎

For odd *n* let *H* = 1. For even *n* let *H* be the set of all $`1+\beta w^rE_{12}`$, with $\beta \in F$ if *r* is odd and $`\beta \in \mathbb{F}_q`$ if *r* is even. By the calculation just made these elements lie in $`P_0`$ (products of two terms with $w^r$ vanish). *H* is a subgroup of order $q^2$ or *q*, and it is central, since $w^r$ times any multiple of *w* is 0. It meets $`U_y`$ only in 1, as *r* ≥ 2 for even *n*. Let $`P = P_0/H`$. In all cases

(5.2) $|P| \le q^e$,

with *e* as in Theorem 2: for even *n* the exponent is $5r+1-2$ or $5r-1$, which is $5n/2-1$ both times.

### 5.2 There are no short cycles

**Lemma 10.** If $`y_1,\dots,y_j \in \mathbb{F}_q`$ is a proper sequence, $2 \le j \le n$, and $`h_i \in U_{y_i}`$, $`h_i \ne 1`$, then $`h_1\cdots h_j \notin H`$.

*Proof.* Suppose the product lies in *H*. Let $`h_i = 1+c_iwN_{y_i}`$, $`c_i \ne 0`$.

*Ordinary polynomials.* Let *K* be the $2\times 2$ matrix with rows (0, 1), (1, 0). Sending $c \in F$ to the diagonal matrix with entries *c*, $\bar c$, and *w* to $sK$, defines a ring homomorphism from $\Lambda$ to the $2\times 2$ matrices over the commutative polynomial ring $F[s]$, because $`K\,\mathrm{diag}(c,\bar c) = \mathrm{diag}(\bar c,c)\,K`$. Multiples of $w^i$ go to multiples of $s^i$. The element $cw$ goes to $`sC_c`$, where $`C_c`$ has the rows $(0,c)$, $(\bar c,0)$; so $`\det C_c = -c\bar c \ne 0`$ for $c \ne 0$.

Let *W* be the image of the product of the elements $`1+c_iwN_{y_i}`$ over $\Lambda$, without reduction mod $w^m$. It is a $4\times 4$ matrix over $F[s]$,

```math
W = \prod_{i=1}^{j}(1+sA_i),\qquad A_i = N_{y_i}\otimes C_{c_i} .
```

*The matrix is symplectic.* Let $\Omega = J\otimes K$. Then $\Omega^T = -\Omega$ and $\Omega$ has zero diagonal, so $\Omega$ is alternating, in characteristic 2 also; and it is invertible. A direct calculation gives $`C_c^TK = KC_c`$ (both are diagonal with entries $\bar c$, *c*). With (5.1)

(5.3) $`A_i^T\Omega = -\Omega A_i`$, and $`A_i^2 = N_{y_i}^2\otimes C_{c_i}^2 = 0`$.

Hence $`(1+sA_i)^T\Omega(1+sA_i) = \Omega-s^2\Omega A_i^2 = \Omega`$, and so $W^T\Omega W = \Omega$. We call such matrices symplectic. Also $\det W = 1$, since each $`A_i`$ is nilpotent.

*Two coefficients.* Let $`x^4-e_1x^3+e_2x^2-e_3x+1`$ be the characteristic polynomial of *W*. As $W^{-1} = \Omega^{-1}W^T\Omega$, the matrices *W* and $W^{-1}$ have the same characteristic polynomial, and therefore $`e_3 = e_1`$. Here $`e_1 = \mathrm{tr}\,W`$, and $`e_2`$ is the sum of the principal $2\times 2$ minors. So $`\deg e_1 \le j`$ and $`\deg e_2 \le 2j`$. The coefficient of $s^{2j}$ in $`e_2`$ is the corresponding coefficient for the matrix $`A_1\cdots A_j = N\otimes C`$, $`N = N_{y_1}\cdots N_{y_j}`$, $`C = C_{c_1}\cdots C_{c_j}`$. The matrix *N* has determinant 0 and trace $`\tau = \prod(y_i-y_{i+1}) \ne 0`$ by (4.1). If $`\eta_1,\eta_2`$ are the eigenvalues of *C*, those of $N\otimes C$ are $`\tau\eta_1,\tau\eta_2,0,0`$. So the coefficient is $`\tau^2\eta_1\eta_2 = \tau^2\det C \ne 0`$, and

(5.4) $`\deg e_2 = 2j`$ exactly.

*Traces near 1.* If $g = 1+s^{\mu}V$ is symplectic, with $\mu \ge 1$ and *V* a $4\times 4$ matrix over $F[s]$, then

(5.5) $`\mathrm{tr}\,g \equiv 4 \bmod s^{2\mu}`$.

Indeed $g^T\Omega g = \Omega$ gives $\Omega V+V^T\Omega = -s^{\mu}V^T\Omega V$. Put $S = \Omega V$; then $S-S^T = \Omega V+V^T\Omega$ is divisible by $s^{\mu}$. The inverse $\Omega^{-1} = -J\otimes K$ is alternating too, with entries $`\omega_{ab}`$, say. So

```math
\mathrm{tr}\,V = \mathrm{tr}(\Omega^{-1}S) = \sum_{a \lt b}\omega_{ab}(S_{ba}-S_{ab})
```

is divisible by $s^{\mu}$, and $`\mathrm{tr}\,g = 4+s^{\mu}\,\mathrm{tr}\,V`$.

*The case of odd* *n*. Here $n = 2r+1 = 2m-1$, and *H* = 1 means $W = 1+s^mV$. By (5.5) $`e_1 \equiv 4 \bmod s^{2m}`$, and $`\deg e_1 \le j < 2m`$; so $`e_1 = 4`$. The value of the characteristic polynomial at 1 is $`\det(1-W) = 2-2e_1+e_2 = e_2-6`$. It is divisible by $s^{4m}$, because all entries of $1-W$ are divisible by $s^m$. But its degree is at most $2j \le 4m-2$. So $`e_2 = 6`$ is constant, which contradicts (5.4).

*The case of even* *n*. Here $n = 2r$ and $m = r+1$, and $`W \equiv 1+s^rX_0 \bmod s^{r+1}`$ with $`X_0 = E_{12}\otimes B`$, where $B = \mathrm{diag}(\beta,\bar\beta)K^r$. We have $`E_{12}^TJ = -JE_{12}`$. Also $B^TK = KB$: for odd *r* we have $`B = C_\beta`$, and for even *r* the matrix *B* is $`\beta \in \mathbb{F}_q`$ times the unit matrix. So $`X_0^T\Omega = -\Omega X_0`$, and $`X_0^2 = 0`$; as above $`1+s^rX_0`$ is symplectic. Hence $`g = (1+s^rX_0)^{-1}W = (1-s^rX_0)W`$ is symplectic and $\equiv 1 \bmod s^m$. Write $g = 1+s^mV$. Then

```math
\mathrm{tr}\,W = \mathrm{tr}\big((1+s^rX_0)(1+s^mV)\big) = 4+s^m\,\mathrm{tr}\,V+s^{r+m}\,\mathrm{tr}(X_0V),
```

as $`\mathrm{tr}\,X_0 = 0`$. By (5.5) $`s^m\,\mathrm{tr}\,V`$ is divisible by $s^{2m} = s^{2r+2}$, and $r+m = 2r+1$. So $`e_1 \equiv 4 \bmod s^{2r+1}`$, and $`\deg e_1 \le j \le 2r`$ gives $`e_1 = 4`$. Again $`\det(1-W) = e_2-6`$. Now $`W-1 = s^r(X_0+sY)`$ with a matrix *Y* over $F[s]$. Since $`X_0`$ has rank at most 2, $`\det(X_0+sY)`$ is divisible by $s^2$: after a change of basis over *F* two rows of $`X_0`$ are zero. So $`e_2-6`$ is divisible by $s^{4r+2}$, but its degree is at most $2j \le 4r$. Hence $`e_2`$ is constant, which contradicts (5.4). ∎

*Proof of Theorem 2(a).* By Lemmas 6 and 10 the graph for the group *P* has no cycle of length at most $2n$. There are *q* directions, $|P|$ points, $q^2$ points on every line, and $|P|/q^2$ lines in every direction. By (5.2), and as $|P|$ and $q^e$ are powers of the same prime, $q^e/|P|$ is an integer. That many disjoint copies give a system with

(5.6) $a = q$, $q^e$ points, $M = q^{e-2}$, and $q\cdot q^{e-2} = q^{e-1}$ lines. ∎

If $q \le n-1$, we can take *q* copies of every line. By Lemma 2 this gives a $q^2$-regular bipartite graph with $q^e$ vertices in each class and without $`C_{2n}`$.

### 5.3 Proof of Theorem 2(b)

We show

(5.7) $`R_k(C_{2n}) \ge \frac{1}{44}\,k\,\min(k^{2/(e-2)},\ nk^{1/(e-2)})`$.

This is enough, because $e-2 \le (5n-6)/2$. (For even *n* there is equality, and for odd *n* we have $e-2 \le (5n-7)/2$.) We also note *e* ≥ 6 for all *n* ≥ 3.

*The splitting.* Let *q* be a power of 2, *q* = 1 allowed. Let $`s_q`$ be the smaller of *q* and the largest power of 2 that is at most $n-1$; the latter is at least $n/2$. Put $`m_q = s_qq^{e-1}`$ and $`M_q = q^{e-2}`$. For *q* ≥ 2 take the system (5.6) with $`s_q`$ copies of every line: there are $`m_q`$ lines and $`q^e \ge m_q`$ points. By Lemmas 1 and 2 the complete bipartite graph with two classes of $`m_q`$ points splits into $`M_q`$ classes. For *q* = 1 this is trivial, as $`m_1 = M_1 = 1`$.

*Claim:* $`f(m_q) \le \frac{17}{4}M_q`$. For *q* = 1 this holds since $f(1) = 0$. Suppose it holds for *q*. The quotient $`m_{2q}/m_q = 2^{e-1}s_{2q}/s_q`$ is an even integer. By Lemma 3

```math
f(m_{2q}) \le \frac{m_{2q}}{m_q}M_q+\left(\frac{17}{4}-1\right)M_q .
```

The first term is $`m_{2q}/(s_qq) = 2(s_{2q}/s_q)M_{2q} \le 4M_{2q}`$. And $`M_q = 2^{2-e}M_{2q} \le M_{2q}/16`$, so the second term is less than $`\frac14M_{2q}`$. This proves the claim.

*End.* If $k \le 4$, the right side of (5.7) is at most $`\frac{4}{44}\cdot 4^{1/2} < 1`$, and there is nothing to prove. Let *k* ≥ 5. Let *q* be the largest power of 2 with $`\frac{17}{4}M_q \le k`$, and then *g* the largest power of 2 (1 allowed) with $`(g+\frac{13}{4})M_q \le k`$. By the claim and Lemma 3 $`f(gm_q) \le (g-1)M_q+\frac{17}{4}M_q \le k`$. So

(5.8) $`R_k(C_{2n}) > gm_q = gM_q\cdot s_qq > \frac{4}{21}\,k\,s_qq`$,

because $`k < (2g+\frac{13}{4})M_q \le \frac{21}{4}gM_q`$. By the choice of *q*, $`\frac{17}{4}(2q)^{e-2} > k`$. As $e-2 \ge 4$ and $`(17/4)^{1/4} < 1.44`$, this gives $`q > k^{1/(e-2)}/2.88`$. Finally

```math
s_qq \ge \min(q^2, nq/2) \ge \frac{1}{8.3}\min(k^{2/(e-2)},\ nk^{1/(e-2)}),
```

since $`2.88^2 < 8.3`$ and $`2\cdot 2.88 < 8.3`$. As $`\frac{21}{4}\cdot 8.3 < 44`$, (5.7) follows from (5.8). ∎

## 6. Theorem 3: nearly perfect packings

### 6.1 What is quoted

**Lemma 11 (covering; [Lemma 1 of the earlier page](proof-cycles-6-10.md)).** For every integer *h* ≥ 2 and $\alpha \in (0,1)$ there are $\gamma = \gamma(h,\alpha) \in (0,1/20]$ and $`\nu_0 = \nu_0(h,\alpha)`$ such that the following holds. Let *V* be a set of $`\nu \ge \nu_0`$ points, $\mathcal F$ a nonempty finite family of *h*-element subsets of *V* (repetitions allowed), and $`\Delta > 0`$, with
- (C1) every point lies in at least $(1-\gamma)\Delta$ and at most $(1+\gamma)\Delta$ members of $\mathcal F$;
- (C2) every two points lie together in at most $\nu^{-1/5}\Delta$ members of $\mathcal F$.

Then at most $(1+\alpha)\nu/h$ members of $\mathcal F$ cover *V*.

It is proved there from a theorem of Kahn, which is quoted in this form: "For every $`k, \varepsilon > 0`$, there exists $`\delta > 0`$ such that the following holds. If *H* is a *k*-bounded hypergraph of maximum degree at most *D* and codegree at most $\delta D$, then $`\chi'_\ell(H) \le (1+\varepsilon)D`$." (Kang, Kelly, Kühn, Methuku and Osthus, arXiv 2106.13733, Theorem 2.4; J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A 73 (1996) 1–59. The letters in the quotation have nothing to do with ours.) The other lemmas of that page do not fit here, because our labels lie in a group; so the remaining steps are written out.

We also use McDiarmid's inequality: if *Z* is a function of independent variables $`Z_1,\dots,Z_N`$, and changing $`Z_i`$ alone changes *Z* by at most $`L_i`$, then the probability of $|Z-\mathbb{E}Z| \ge x$ is at most $`2\exp(-2x^2/\sum L_i^2)`$.

### 6.2 The two cases, and coordinates

- *Case (E).* *n* ≥ 3, *q* is a prime, $P = G/H$ and $`U_y`$ are as in Section 4, $\delta = D$, and $s = n-1$.
- *Case (K).* *n* ≥ 4, *q* is a power of 2, $P = G/H$ and $`U_y`$ are as in Section 3, $\delta = d$, and *s* = 1.

In both cases $|P| = q^{\delta}$, $\delta \ge 3$, and $`(N_y)_{12} = 1`$, $`(N_y)_{11} = y`$. Let $\Gamma$ be the graph of Lemma 6. Then:

(6.1) Let $`G'`$ be a bipartite graph with classes *X*, *Y*, and let a map to $\Gamma$ take *X* injectively to points, *Y* to lines with at most *s* preimages for every line, and edges to edges. Then $`G'`$ has no $`C_{2n}`$.

In case (E) this is Lemma 2 with Lemma 8. In case (K) *s* = 1, so $`G'`$ is isomorphic to a subgraph of $\Gamma$, and Lemma 7 applies.

For $g \in P$ let $`g_{11}`$, $`g_{12}`$, $`g_{21}`$ now denote the coefficients of *t* in the three entries of *g*. They are well defined on *P*, because either *H* = 1 or all elements of *H* are $1 \bmod t^2$. The map $`g \mapsto (g_{11},g_{12},g_{21})`$ is a homomorphism from *P* onto the additive group $`\mathbb{F}_q^3`$. So each triple has $q^{\delta-3}$ preimages.

Let *T* be the set of all $g \in P$ with $`g_{12} = 0`$. This is a normal subgroup of order $q^{\delta-1}$. As $`(1+btN_y)_{12} = b`$, every coset $`gU_y`$ contains exactly one element of *T*. So the lines of direction *y* are the cosets $`\tau U_y`$, $\tau \in T$, each once.

*Blocks.* Let *w* ≥ 2 be an integer, $w \le q$; in case (K) let *w* be a power of 2. We choose a set $`I \subset \mathbb{F}_q`$ and elements $`\zeta_0,\dots,\zeta_{w-1} \in \mathbb{F}_q`$ so that the sets $`I+\zeta_i`$ are pairwise disjoint: in case (E) $v = \lfloor q/w\rfloor$, $I = \lbrace 0,\dots,v-1\rbrace$, $`\zeta_i = iv`$; in case (K) *I* is an additive subgroup of order $v = q/w$ and the $`\zeta_i`$ represent its cosets. Let

```math
\mathfrak B = \mathbb{F}_q\times\mathbb{F}_q\times I\times\lbrace 1,\dots,q^{\delta-3}\rbrace ,\qquad |\mathfrak B| = vq^{\delta-1} .
```

By the count of preimages we can choose two injective maps:
- $x \mapsto p(x) \in P$ with $`p(x)_{12} = x_1`$, $`p(x)_{11} = x_2`$, $`p(x)_{21} = x_3`$;
- for fixed $`z_1`$, $z \mapsto \tau(z) \in T$ with $`\tau(z)_{11} = -z_2`$, $`\tau(z)_{21} = z_3`$.

The line $`l(z) = \tau(z)U_{z_1}`$ has direction $`z_1`$; so $z \mapsto l(z)$ is injective too.

*Labels.* For $x, z \in \mathfrak B$ there is exactly one $\lambda \in T$ with $\lambda p(x) \in l(z)$; we call it $\lambda(x,z)$. Indeed, the condition says that $\lambda^{-1}\tau(z)$ is the element of *T* in the coset $`p(x)U_{z_1}`$. That element is $`p(x)(1-x_1tN_{z_1})`$, whose coefficient with index 11 is $`x_2-x_1z_1`$. So

(6.2) $`\lambda(x,z)_{11} = x_1z_1-x_2-z_2`$.

We call this number the *key* of the pair. It is symmetric in *x* and *z*, and this is what makes the packing possible.

### 6.3 Placements

Let $`\rho_1,\dots,\rho_j \in (0,1]`$ be such that all $`\rho_iw`$ are integers. Put

```math
\mu = (1+s)\,w\sum_i\rho_i ,\qquad h = s\,w^2\sum_i\rho_i^2 .
```

The vertex set is $\lbrace 1,\dots,\mu\rbrace\times\mathfrak B$; we call $\lbrace a\rbrace\times\mathfrak B$ the block *a*. An *arrangement* divides the $\mu$ blocks into *j* parts; part *i* consists of a set $`P_i`$ of $`\rho_iw`$ *point blocks* and a set $`L_i`$ of $`s\rho_iw`$ *line blocks*. It also gives every block *a* a number $\zeta(a)$ among the first $`\rho_iw`$ of the elements $`\zeta_0,\zeta_1,\dots`$, where *i* is its part: different blocks of $`P_i`$ have different numbers, and in $`L_i`$ each of these numbers is used exactly *s* times.

A *placement* $\pi$ consists of an arrangement, an element $`\omega \in \mathbb{F}_q`$, and elements $`\theta_a \in T`$ for all blocks *a*, such that $`(\theta_a)_{21} = \zeta(a)`$ for point blocks and $`(\theta_a)_{21} = \zeta(a)+\omega`$ for line blocks; otherwise the $`\theta_a`$ are free. Let $E(\pi)$ be the set of all ordered pairs $(a,b)$ with $`a \in P_i`$ and $`b \in L_i`$ for the same *i*. So $|E(\pi)| = h$. The graph $G(\pi)$ has the edges between $(a,x)$ and $(b,z)$ for all $(a,b) \in E(\pi)$ with $`\theta_ap(x) \in \theta_bl(z)`$. By the definition of labels this condition is

(6.3) $`\lambda(x,z) = \Lambda_{ab}(\pi)`$, where $`\Lambda_{ab}(\pi) = \theta_b^{-1}\theta_a \in T`$.

**Lemma 12.** $G(\pi)$ has no $`C_{2n}`$.

*Proof.* Different parts have no common vertex, so consider one part *i*. We map $(a,x)$ to the point $`\theta_ap(x)`$ and $(b,z)$ to the line $`\theta_bl(z)`$, and use (6.1). The coefficient of $`\theta_ap(x)`$ with index 21 is $`\zeta(a)+x_3 \in \zeta(a)+I`$. So it determines *a*, and then *x* is determined; the map is injective on point blocks. The element of *T* on the line $`\theta_bl(z)`$ is $`\theta_b\tau(z)`$, and its coefficient with index 21, minus $\omega$, is $`\zeta(b)+z_3 \in \zeta(b)+I`$. So the line determines $\zeta(b)$, which leaves *s* blocks *b*, and for each of them at most one *z*. ∎

### 6.4 Counting

Let *V* be the set of all pairs $(\lbrace a,b\rbrace,\lambda)$ of an unordered pair of different blocks and a $\lambda \in T$. So $|V| = \binom{\mu}{2}q^{\delta-1}$. We say that $\pi$ *meets* $(\lbrace a,b\rbrace,\lambda)$ *in direction* $(a,b)$ if $(a,b) \in E(\pi)$ and $`\Lambda_{ab}(\pi) = \lambda`$. Let $`\sigma_0`$ be the number of arrangements, and $`\sigma_1`$ the number of those in which *a* is a point block and *b* a line block of the same part. By symmetry $`\sigma_1`$ does not depend on the pair $(a,b)$, $a \ne b$, and $`\sigma_1 > 0`$. These numbers, $\mu$ and *h* do not depend on *q*.

(H1) Every element of *V* is met in each of its two directions by exactly $`\Delta_0 = \sigma_1q^{(\delta-2)(\mu-1)}`$ placements.

To see this, fix the element, the direction $(a,b)$, and one of the $`\sigma_1`$ arrangements. The coefficient with index 21 in $`\theta_b^{-1}\theta_a = \lambda`$ is $`\zeta(a)-\zeta(b)-\omega = \lambda_{21}`$ and determines $\omega$. Then $`\theta_b`$ has $q^{\delta-2}$ possible values, and $`\theta_a = \theta_b\lambda`$ is determined and has the right coefficient. Each of the other $\mu-2$ blocks has $q^{\delta-2}$ possible values.

(H2) Let $`\lbrace a',b'\rbrace \ne \lbrace a,b\rbrace`$ and $`\kappa \in \mathbb{F}_q`$. At most $`\Delta_0/q`$ of the placements in (H1) have $`(a',b')`$ or $`(b',a')`$ in $E(\pi)$ with a label whose key is $\kappa$.

For each arrangement in question the coefficients $`(\theta_c)_{11}`$ of the blocks *c* are, over the placements counted in (H1), uniformly distributed on the solutions of the linear equation $`(\theta_a)_{11}-(\theta_b)_{11} = \lambda_{11}`$. (The map $`T \to \mathbb{F}_q^2`$, $`\theta \mapsto (\theta_{11},\theta_{21})`$, is a homomorphism onto.) The new condition prescribes $`(\theta_{a'})_{11}-(\theta_{b'})_{11}`$, up to sign. This linear form is not a multiple of the first one, so the condition holds for exactly one *q*-th of the placements.

(H3) Two different elements of *V* are met together, in whatever directions, by at most $`\sigma_0q^{(\delta-2)(\mu-2)} = (\sigma_0/\sigma_1)\Delta_0q^{-(\delta-2)}`$ placements.

If they belong to the same pair of blocks, no placement meets both. Otherwise fix an arrangement. The first label determines $\omega$. The two pairs of blocks form a graph with two edges and no cycle; so all $`\theta_c`$ are determined by those of $\mu-2$ suitable blocks, and each of these has at most $q^{\delta-2}$ values.

*Choosing directions.* For every pair $\lbrace a,b\rbrace$ of blocks and every $`\kappa \in \mathbb{F}_q`$ choose one of the blocks *a*, *b*, and call it $\mathrm{dir}(\lbrace a,b\rbrace,\kappa)$. Call $\pi$ *good* if $\mathrm{dir}(\lbrace a,b\rbrace,\kappa) = a$ for all $(a,b) \in E(\pi)$, where $\kappa$ is the key of $`\Lambda_{ab}(\pi)`$. For a good $\pi$ let $e(\pi)$ be the set of the *h* elements $`(\lbrace a,b\rbrace,\Lambda_{ab}(\pi))`$ of *V*, $(a,b) \in E(\pi)$, and let $\mathcal F$ be the family of all these sets. Put $`\Delta = 2^{-(h-1)}\Delta_0`$.

**Lemma 13.** For every $`\gamma > 0`$ and all sufficiently large *q* there is a choice of directions for which every point of *V* lies in at least $(1-\gamma)\Delta$ and at most $(1+\gamma)\Delta$ members of $\mathcal F$.

*Proof.* Choose the directions independently, with probability $1/2$ each. Fix a point $(\lbrace a,b\rbrace,\lambda)$ of *V* and the value of $`\mathrm{dir}(\lbrace a,b\rbrace,\lambda_{11})`$, say *a*. The sets that contain the point come from the placements that meet it in direction $(a,b)$ and satisfy the other $h-1$ conditions for being good. These conditions concern $h-1$ different pairs of blocks, all different from $\lbrace a,b\rbrace$. So each placement in (H1) is good with probability $2^{-(h-1)}$, and the expected degree of the point is $\Delta$. The degree is a function of fewer than $\binom{\mu}{2}q$ independent choices, and by (H2) each of them changes it by at most $`\Delta_0/q`$. McDiarmid's inequality bounds the probability of a deviation of at least $\gamma\Delta$ by

```math
2\exp\left(-\frac{2\gamma^2\Delta^2q^2}{\binom{\mu}{2}q\,\Delta_0^2}\right) = 2\exp\left(-\frac{2\gamma^2\,4^{-(h-1)}}{\binom{\mu}{2}}\,q\right).
```

Multiplied by $|V| = \binom{\mu}{2}q^{\delta-1}$ this tends to 0 as $q \to \infty$. ∎

### 6.5 The colouring

**Proposition 14.** Let $`\rho_1,\dots,\rho_j \in (0,1]`$ be rational numbers, in case (K) with powers of 2 as denominators. Put

```math
\nu = (1+s)\sum_i\rho_i ,\qquad \kappa = \frac{(1+s)^2(\sum_i\rho_i)^2}{2s\sum_i\rho_i^2} .
```

For every $\varepsilon \in (0,1)$ and every sufficiently large *q* (a prime in case (E), a power of 2 in case (K)) there is an $N \ge (1-\varepsilon)\nu q^{\delta}$ with $f(N) \le (1+\varepsilon)\kappa q^{\delta-1}$.

*Proof.* Choose *w* so that all $`\rho_iw`$ are integers, and *w* is a power of 2 in case (K); it will be large. Let $\alpha \in (0,1)$, and let $\gamma$ be as in Lemma 11 for *h* and $\alpha$ (note *h* ≥ 2 for large *w*). For large *q* take directions as in Lemma 13. Then (C1) holds. By (H3) two points of *V* lie together in at most $`2^{h-1}(\sigma_0/\sigma_1)q^{-(\delta-2)}\Delta`$ members of $\mathcal F$. Since $|V|^{-1/5}$ is a constant times $q^{-(\delta-1)/5}$, and $`(\delta-1)/5 < \delta-2`$ for $\delta \ge 3$, (C2) holds for large *q*. So there are at most $(1+\alpha)|V|/h$ good placements whose sets $e(\pi)$ cover *V*.

*Pairs in different blocks.* Consider the edge between $(a,x)$ and $(b,z)$, $a \ne b$. Its key $`x_1z_1-x_2-z_2`$ does not depend on which of the two blocks is regarded as the point block. Let the block chosen by $\mathrm{dir}$ for this pair of blocks and this key be the point block, say *a*. The element $(\lbrace a,b\rbrace,\lambda(x,z))$ of *V* lies in $e(\pi)$ for one of the chosen placements $\pi$. Since $\pi$ is good, it meets this element in direction $(a,b)$, and by (6.3) the edge belongs to $G(\pi)$. Give it the colour $\pi$. By Lemma 12 no colour contains a $`C_{2n}`$. The number of these colours is at most

```math
(1+\alpha)\binom{\mu}{2}\frac{q^{\delta-1}}{h} \le (1+\alpha)\frac{\mu^2}{2h}q^{\delta-1} = (1+\alpha)\kappa q^{\delta-1} .
```

*Pairs in the same block.* A block has at most $q^{\delta}/w$ points. Lemma 5 applies with our $\delta$, by Section 3 and by (4.2). So $2^{\delta+1}w^{-(\delta-1)/\delta}q^{\delta-1}$ new colours, the same for all blocks, are enough.

If *w* is large and $\alpha$ small, the total is at most $(1+\varepsilon)\kappa q^{\delta-1}$, as $\kappa$ does not depend on *w*. The number of vertices is $N = \mu vq^{\delta-1} \ge (\mu/w)(q-w)q^{\delta-1} = \nu(1-w/q)q^{\delta}$, which is at least $(1-\varepsilon)\nu q^{\delta}$ for large *q*. ∎

### 6.6 Proof of Theorem 3

*Part (a).* Case (E) with *j* = 1, $`\rho_1 = 1`$, $s = n-1$ gives $\nu = n$ and $\kappa = n^2/(2(n-1))$. For large *k* let *q* be the largest prime with $(1+\varepsilon)\kappa q^{D-1} \le k$. Then $q \to \infty$, and $q \ge (1-\varepsilon)(k/((1+\varepsilon)\kappa))^{1/(D-1)}$ for large *k* by the prime number theorem. So $`R_k(C_{2n}) > N \ge (1-\varepsilon)\nu q^D`$, and

```math
\liminf_{k\to\infty}\frac{R_k(C_{2n})}{k^{D/(D-1)}} \ge (1-\varepsilon)^{D+1}\,\nu\,((1+\varepsilon)\kappa)^{-D/(D-1)} .
```

Let $\varepsilon \to 0$. For *n* = 4, *D* = 5 the value is $`4\,(3/8)^{5/4} = 1.17381\ldots`$, and for *n* = 6, *D* = 8 it is $`6\,(5/18)^{8/7} = 1.38796\ldots`$

*Part (b), limsup.* Case (K) with *j* = 1, $`\rho_1 = 1`$, *s* = 1 gives $\nu = \kappa = 2$. For $k = \lfloor 2(1+\varepsilon)q^{d-1}\rfloor$, *q* a large power of 2, we get $`R_k(C_{2n}) > (1-\varepsilon)2q^d \ge 2(1-\varepsilon)(k/(2(1+\varepsilon)))^{d/(d-1)}`$. With $\varepsilon \to 0$ the constant is $2\cdot 2^{-d/(d-1)} = 2^{-1/(d-1)}$. For *n* = 7, *d* = 8 it is $0.90572\ldots$, and for *n* = 8, *d* = 10 it is $0.92587\ldots$

*Part (b), liminf.* Put $J = 2^{d-1}-1$. For $1 \le j \le J$ and $\rho \in [0,1]$ consider the list $1,\dots,1,\rho$ with *j* ones (without the last entry if $\rho = 0$). Here

```math
\nu = 2(j+\rho),\qquad \kappa = \frac{2(j+\rho)^2}{j+\rho^2} .
```

As $\rho$ goes from 0 to 1, $\kappa$ changes continuously from $2j$ to $2j+2$. So the values of $\kappa$ for all *j* fill the interval from 2 to $2J+2 = 2^d$. By continuity there is, for given $\varepsilon \in (0,1)$, a finite set of pairs $(j,\rho)$, all $\rho$ having powers of 2 as denominators, such that the values of $\kappa$ include 2 and $2^d$, and neighbouring values have a quotient of at most $1+\varepsilon$. Proposition 14 holds for all these pairs as soon as *q* is large.

Given a large *k*, let *q* be the largest power of 2 with $2(1+\varepsilon)q^{d-1} \le k$, and $`\kappa_0 = k/((1+\varepsilon)q^{d-1})`$. Then $`2 \le \kappa_0 < 2^d`$. Take the pair from the finite set with the largest $`\kappa \le \kappa_0`$; so $`\kappa_0 \le (1+\varepsilon)\kappa`$. Since $(1+\varepsilon)\kappa q^{d-1} \le k$, Proposition 14 gives $`R_k(C_{2n}) > (1-\varepsilon)\nu q^d`$. Also $k \le (1+\varepsilon)^2\kappa q^{d-1}$ and $d/(d-1) \le 2$, so

(6.4) $`R_k(C_{2n})\,k^{-d/(d-1)} \ge (1-\varepsilon)(1+\varepsilon)^{-4}\,\dfrac{\nu}{\kappa}\,\kappa^{-1/(d-1)}`$.

We have $\nu/\kappa = (j+\rho^2)/(j+\rho) \ge 1-1/(4j)$, because

```math
j+\rho^2-\left(1-\frac{1}{4j}\right)(j+\rho) = \left(\rho-\frac12\right)^2+\frac{\rho}{4j} \ge 0 .
```

And $\kappa \le 2(j+1)$, because $(j+\rho)^2 \le (j+1)(j+\rho^2)$. So $\nu\kappa^{-d/(d-1)} \ge \Phi(j)$ with $\Phi(j) = (1-\frac{1}{4j})(2j+2)^{-1/(d-1)}$.

It remains to find the least value of $\Phi$ on $1 \le j \le J$. Let *j* be a real variable and $y = \log(2j+2)$, so $dj/dy = j+1$. The derivative of $\log(1-\frac{1}{4j})$ with respect to *y* is $(j+1)/(j(4j-1))$, which decreases in *j*. So $\log\Phi$ is a concave function of *y* minus a linear one, hence concave, and its least value is at an end of the range. At $j = J$

```math
\Phi(J) = \left(1-\frac{1}{2^{d+1}-4}\right)2^{-d/(d-1)} \ge (1-2^{-d})\,2^{-d/(d-1)} .
```

At *j* = 1 the value is $\frac34\cdot 2^{-2/(d-1)}$, and this is larger than $2^{-d/(d-1)} = \frac12\cdot 2^{-1/(d-1)}$, as $`2^{1/(d-1)} < \frac32`$ for *d* ≥ 3. Now let $\varepsilon \to 0$ in (6.4). This proves the last claim. For *d* = 8 the value is $0.45109\ldots$, and for *d* = 10 it is $0.46248\ldots$ ∎

## 7. Comparison for growing *n*

Let $n = (\alpha+o(1))\log k/\log\log k$, so that $k^{1/n} = (\log k)^{1/\alpha+o(1)}$ and $n = (\log k)^{1+o(1)}$.

*Now.* By Theorem 1(a) $\gamma \ge 3/(4\alpha)$. By Theorem 2(b) $\gamma \ge \min(4/(5\alpha),\ 1+2/(5\alpha))$; the first number is the smaller one exactly for $\alpha \ge 2/5$. We have $3/(4\alpha) \ge 1+2/(5\alpha)$ exactly for $\alpha \le 7/20$, and $4/(5\alpha) \ge 1/2+1/(2\alpha)$ exactly for $\alpha \le 3/5$. This gives the second table in Section 0.

*Before.* The bound of Liu, Yu and Zeng gives $\gamma \ge \max(1,\ 1/2+1/(2\alpha))$. The value $2/(3\alpha)$ belongs to the exponent $1+1/(D-1)$. It is what the older graphs give if the constants are followed for growing *n*; we had worked it out earlier, without publishing it, and it also follows from Theorem 1(c). It is larger than $1/2+1/(2\alpha)$ for $`\alpha < 1/3`$.

*Remarks.*
- Random shifts of Korsky's graph give $\gamma \ge 3/(4\alpha)-1$ with little effort, because they lose only a factor of order $\log k$. For $`\alpha < 1/12`$ this is better than $2/(3\alpha)$. Measured against this bound the gain in the first line of the table is at most 1, that is, one factor $\log k$.
- For $\alpha \ge 3/5$ nothing is gained in the power of $\log k$. For $\alpha \ge 1$ the older bound $`R_k(C_{2n}) \ge 2(k-1)(n-1)+2`$ (Sun, Yang, Xu and Li, Graphs Combin. 22 (2006) 283–288) is better than ours.
- For fixed *n* and large *k* Theorem 2(b) is much weaker than Theorem 1, as for $k \ge n^{(5n-6)/2}$ the minimum in Theorem 2(b) is $n\,k^{2/(5n-6)}$, and $`2/(5n-6) < 3/(4n-3) \le 1/(d-1)`$ for all *n* ≥ 3.
- None of the bounds with $`\alpha < 1`$ in the table has a matching upper bound as far as we know; we do not discuss upper bounds here.

## 8. Verification by computer

The proofs above do not depend on a computation. The program [code/cycles_short_lower.py](code/cycles_short_lower.py) (Python 3, standard library, one core, about 15 seconds, deterministic) checks small cases. It ends with exit code 1 if a check fails or a planted error is not found. All checks passed.

- *Whole colourings of complete graphs.* Every pair has exactly one colour, the number of colours is the one in the table (in the rows for Sections 4 and 6 the pairs inside each set of 27 points are coloured with 27 colours in the trivial way, and the row for Section 6 has *w* = 1), and every class is searched exhaustively for a cycle of length exactly $2n$; none was found.

| construction | graph | colours | cycle |
|---|---|---|---|
| Section 3, *q* = 2 | $`K_{16}`$ | 11 | $`C_6`$ |
| Section 3, *q* = 4 | $`K_{128}`$ | 51 | $`C_6`$ |
| Section 3, *q* = 2 | $`K_{64}`$ | 47 | $`C_8`$ |
| Section 3, *q* = 2 | $`K_{64}`$ | 47 | $`C_{10}`$ |
| Section 3, *q* = 2 | $`K_{512}`$ | 383 | $`C_{12}`$ |
| Section 3, *q* = 2 | $`K_{512}`$ | 383 | $`C_{14}`$ |
| Section 4, *q* = 3, one copy | $`K_{162}`$ | 63 | $`C_6`$ |
| Section 4, *q* = 3, two disjoint copies | $`K_{324}`$ | 108 | $`C_6`$ |
| Section 5, *q* = 2, two copies of lines | $`K_{128}`$ | 79 | $`C_6`$ |
| Section 6, *q* = 3, 18 placements | $`K_{81}`$ | 45 | $`C_6`$ |

Also searched: all 128 classes of $`K_{512,512}`$ for Section 5 with *n* = 4, *q* = 2 and two copies of lines; no $`C_8`$.

- *Single graphs*, larger *q*, partly by a search through one point, which is enough because the group acts transitively on the points: Section 3 for $(n,q) = (4,4)$, (5, 4), (6, 4), (7, 4), (8, 4), (5, 8); Section 4 for (4, 2), (4, 3), (5, 2) with $n-1$ copies of lines, and (4, 5), (5, 4), (6, 3) for all lengths up to $2n$; Section 5 for (3, 3), (4, 3), (5, 3), (3, 4) for all lengths up to $2n$.
- *Section 5.* For 75 random words with *q* = 2, 3, 4: *W* is symplectic, $`\deg e_1 \le j`$, $`\deg e_2 = 2j`$.
- *Section 6.* The label is unique and has the key (6.2), for random pairs; placements for *n* = 3, 4 have no $`C_{2n}`$; for *n* = 3, *q* = 3, *w* = 1 the counts in (H1) and (H2) are exact.
- *Constants* of Theorem 1(a) for $`n < 90`$ and of the first table in Section 0, in exact arithmetic; Theorems 1(a) and 2(b) against the recursions behind them for $n \le 12$ and 400 values of *k*; the second table of Section 0.
- *Planted errors, all found:* three copies of a line for *n* = 3; *r* too small by one (Sections 4 and 5); a central subgroup that is too large (Section 3, *n* = 6); two copies of lines in Section 3 for *n* = 7; one pair recoloured; one pair without a colour.

These finite checks say nothing about large *q*. The constants of Theorem 3 are limits and are not visible at these sizes.
