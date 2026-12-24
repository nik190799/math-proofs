# Lists of 2 colours against five lists of b colours

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

A complete bipartite graph with $`M`$ vertices on one side and $`N`$ on the other is $`(2,b)`$-choosable if it has a proper colouring from the lists whenever each of the $`M`$ vertices has a list of 2 colours and each of the $`N`$ vertices a list of $`b`$ colours.

**Theorem.** For every $`b\ge1`$, the complete bipartite graph $`K_{M,5}`$ is $`(2,b)`$-choosable if and only if

```math
M \lt \frac{b^2}{2} .
```

So the least $`M`$ for which it fails is $`\lceil b^2/2\rceil`$. The proof is by hand up to a finite search, which is done by the program [search.cpp](search.cpp) with exact integer checks.

**Relation to earlier results.** For $`N`$ long lists let $`m(N,b)`$ be the least such $`M`$. For $`N=2`$ and $`N=4`$ the general inequality $`M\log_2N\ge b^2`$ of [proof.md](../proof.md), together with the examples there and in Section 2, gives $`m(2,b)=b^2`$ and $`m(4,b)=\lceil b^2/2\rceil`$. For $`N=3`$, Alon, Cambie and Kang [ACK, Section 7] give the answer, about $`\tfrac34b^2`$. For $`N=5`$ the general inequality gives only $`M\ge0.43\,b^2`$. The theorem says that a fifth long list does not help: $`m(5,b)=m(4,b)`$ for every $`b`$. I know of no earlier statement of this.

## 2. Jams

Let $`G`$ be a finite graph and $`S_1,\dots,S_N`$ sets of vertices. This is a *jam* if every independent set of $`G`$ is disjoint from at least one $`S_i`$. By Lemma 3 of [proof.md](../proof.md), $`K_{M,N}`$ is not $`(2,b)`$-choosable if and only if there is a jam with at most $`M`$ edges and $`N`$ sets of $`b`$ vertices. (The vertices of $`G`$ are the colours, the edges are the lists of size 2.) So the theorem says that the least number of edges of a jam with five sets of size $`b`$ is $`\lceil b^2/2\rceil`$.

**Upper bound.** Let $`t=\lceil b/2\rceil`$, $`s=\lfloor b/2\rfloor`$ and let $`G`$ be the disjoint union of $`K_{t,t}`$ with sides $`P,P'`$ and $`K_{s,s}`$ with sides $`R,R'`$. Take the sets $`P\cup R`$, $`P\cup R'`$, $`P'\cup R`$, $`P'\cup R'`$ and any fifth set of $`b`$ vertices. An independent set misses $`P`$ or $`P'`$, and misses $`R`$ or $`R'`$, so it misses one of the first four sets. The number of edges is $`t^2+s^2=\lceil b^2/2\rceil`$.

**Lower bound.** The number of edges is an integer, so it is enough to show that it is at least $`b^2/2`$.

## 3. Weighted jams

The *type* of a vertex $`v`$ is $`A_v=\{i:v\in S_i\}`$. A graph with types is a jam exactly when

```math
\text{no independent set } I \text{ has } \bigcup_{v\in I}A_v=\{1,\dots,N\}. \tag{J}
```

A *weighted jam* is a graph with types satisfying (J) and weights $`x_v\ge0`$ such that $`w(S_i):=\sum_{v:\,i\in A_v}x_v=1`$ for all $`i`$. Let $`Q(x)=\sum_{uv\in E}x_ux_v`$. A jam with $`|S_i|=b`$ and weights $`1/b`$ has $`Q=|E(G)|/b^2`$. So it is enough to prove $`Q\ge\tfrac12`$ for all weighted jams with $`N=5`$.

**Lemma 1.** For each weighted jam there is one with the same or smaller $`Q`$ in which the types are distinct, nonempty and different from $`\{1,\dots,N\}`$, and all weights are positive.

*Proof.* Deleting a vertex keeps (J). Vertices of weight 0 or of empty type may be deleted. A vertex of type $`\{1,\dots,N\}`$ alone violates (J). Let $`u,v`$ have the same type. Moving weight from $`u`$ to $`v`$ changes no $`w(S_i)`$, and along this line $`Q`$ is linear if $`u,v`$ are not adjacent and has second-order coefficient $`-1`$ if they are. So $`Q`$ is concave, and on the segment where both weights are $`\ge0`$ it is least at an end, where one of the two weights is 0. Delete that vertex. The number of vertices drops, so this stops. ∎

**Lemma 2.** The infimum $`Q^*`$ of $`Q`$ over all weighted jams is attained. Moreover $`Q(x)\ge Q^*`$ whenever (J) holds, $`x\ge0`$ and $`w(S_i)\ge1`$ for all $`i`$.

*Proof.* By Lemma 1 only finitely many graphs with types matter. For each of them the weights form a compact set, as $`x_v\le1`$ for a nonempty type. For the second claim let $`w(S_i)>1`$, and take $`v`$ with $`i\in A_v`$ and $`x_v>0`$. Split $`v`$ into two non-adjacent copies with the neighbours of $`v`$ and total weight $`x_v`$, one of type $`A_v`$ and one of type $`A_v\setminus\{i\}`$. This does not change $`Q`$. An independent set of the new graph projects to an independent set of the old one whose union of types is at least as large, so (J) holds. Finitely many such steps give $`w(S_i)=1`$ and leave the other $`w(S_j)`$ as they are. ∎

Now fix, among all weighted jams with $`Q=Q^*`$, one with the fewest vertices and, by Lemma 1, with distinct nonempty types different from $`\{1,\dots,N\}`$ and positive weights. Let $`P`$ be its set of types; we identify vertices with their types.

**Lemma 3.** If $`z\in\mathbb R^P`$ is nonzero and $`\sum_{A\ni i}z_A=0`$ for all $`i`$, then $`Q(z)=\sum_{AB\in E}z_Az_B>0`$.

*Proof.* All $`x+sz`$ have $`w(S_i)=1`$. As all $`x_A>0`$, the point $`s=0`$ is an interior minimum, so $`Q(x+sz)=Q^*+s^2Q(z)`$ and $`Q(z)\ge0`$. If $`Q(z)=0`$, then $`Q`$ is constant on the line. The types are nonempty, so $`z`$ has a positive and a negative entry, and at some $`s`$ one weight reaches 0 while the others are still $`\ge0`$. Deleting that vertex gives a minimiser with fewer vertices, a contradiction. ∎

**Lemma 4.** There is $`\lambda\in\mathbb R^N`$ with $`\lambda\ge0`$, $`\sum_i\lambda_i=2Q^*`$, and for every $`A\in P`$

```math
\sum_{B\sim A}x_B=\lambda(A):=\sum_{i\in A}\lambda_i .
```

*Proof.* By Lemma 2, $`x`$ minimises $`Q`$ on the polyhedron $`\{x\ge0,\ w(S_i)\ge1\}`$. The Karush–Kuhn–Tucker conditions give $`\sum_{B\sim A}x_B=\lambda(A)+\mu_A`$ with $`\lambda,\mu\ge0`$ and $`\mu_Ax_A=0`$, so $`\mu_A=0`$. Then $`2Q^*=\sum_Ax_A\sum_{B\sim A}x_B=\sum_Ax_A\lambda(A)=\sum_i\lambda_iw(S_i)=\sum_i\lambda_i`$. ∎

**Lemma 5** (optional in the search). If $`A,B\in P`$ are disjoint and not adjacent, they have no common neighbour.

*Proof.* Add a vertex $`c`$ of type $`A\cup B`$ whose neighbours are those of $`A`$ and those of $`B`$. If $`I`$ is independent and contains $`c`$, then $`(I\setminus\{c\})\cup\{A,B\}`$ is independent in $`G`$ with the same union of types, so (J) holds. Give $`c`$ the weight $`s`$ and lower the weights of $`A`$ and $`B`$ by $`s`$. No $`w(S_i)`$ changes, and $`Q`$ changes by $`-s\,w(N(A)\cap N(B))+O(s^2)`$. This cannot be negative for small $`s>0`$, and all weights are positive, so $`N(A)\cap N(B)=\emptyset`$. ∎

For a set $`P'\subseteq P`$ with the induced graph the following hold as well: (H1) no independent set has union $`\{1,\dots,N\}`$; (H2) the form is positive definite on the relations of Lemma 3, since these can be extended by 0; (H3) the statement of Lemma 5.

## 4. The search

Suppose $`Q^*\lt\frac12`$ for $`N=5`$. A *state* consists of a set $`P'`$ of types, a graph on $`P'`$ with (H1) and (H2), and a set $`X`$ of excluded types disjoint from $`P'`$. The minimiser *extends* the state if, up to a permutation of $`\{1,\dots,N\}`$, $`P'\subseteq P`$, the graph on $`P'`$ is the induced one, and $`P\cap X=\emptyset`$. It extends the empty state.

**Closing a state.** An *admissible extension* of a state is a pair $`(T,S)`$: a type $`T`$ outside $`P'\cup X`$, nonempty and not $`\{1,\dots,N\}`$, and a set $`S\subseteq P'`$ such that $`P'\cup\{T\}`$, with $`T`$ adjacent to exactly the types in $`S`$, satisfies (H1) and (H2) (and (H3), if Lemma 5 is used). If the minimiser extends the state, each $`T\in P\setminus P'`$ gives the admissible extension $`(T,N(T)\cap P')`$. Put $`y_{(T,S)}=x_T`$ for these pairs and $`y=0`$ for the others. Then $`x,y,\lambda\ge0`$ and

```math
\sum_{A\in P',\,i\in A}x_A+\sum_{(T,S),\,i\in T}y_{(T,S)}=1\quad(1\le i\le N),\qquad
\sum_{B\in P',\,B\sim A}x_B+\sum_{(T,S),\,A\in S}y_{(T,S)}=\lambda(A)\quad(A\in P').
```

Edges between two vertices outside $`P'`$ do not occur in these equations, so they hold for any number of further vertices and any edges among them. If the equations force $`\sum_i\lambda_i\ge1`$, then $`2Q^*\ge1`$, a contradiction, and the state is closed. The certificate is a rational vector $`(p,q)`$, indexed by $`\{1,\dots,N\}`$ and $`P'`$, with

- $`\sum_ip_i\ge1`$,
- $`\sum_{A\in P',\,i\in A}q_A\ge-1`$ for each $`i`$,
- $`\sum_{i\in T}p_i+\sum_{A\in S}q_A\le0`$ for each admissible extension $`(T,S)`$ and for each pair $`(A,N(A)\cap P')`$ with $`A\in P'`$.

Multiplying the equations by $`p`$ and $`q`$ and adding gives $`\sum_ip_i\le\sum_i\lambda_i`$. The program checks these conditions in integers.

**Branching.** Let $`H`$ be the group of permutations of $`\{1,\dots,N\}`$ that preserve $`P'`$, its graph and $`X`$, and let $`T`$ be a type that occurs in an admissible extension. Either no type of the orbit $`H\cdot T`$ lies in $`P`$, and the orbit is added to $`X`$. Or, after a permutation in $`H`$, $`T\in P`$, and $`P'\cup\{T\}`$ with one of its admissible sets $`S`$ is a state that the minimiser extends. This covers all cases. As $`|P'|+|X|`$ grows, the search is finite.

**Result.** For $`N=5`$ every branch ends in a closed state. This contradicts $`Q^*\lt\frac12`$, so $`Q\ge\frac12`$ for all weighted jams with $`N=5`$, and the theorem follows. ∎

## 5. The program

```
g++ -O2 -std=c++17 -pthread search.cpp -o search
./search 5 1 1        # N = 5, 2Q >= 1; about a minute on 4 cores; last line: CLOSED
./search 5 1 1 1      # the same with Lemma 5; a few seconds
./search 3 3 2        # N = 3, Q >= 3/4
./search 4 1 1        # N = 4, Q >= 1/2
```

The run for $`N=5`$ without Lemma 5 has about 340000 states. The exact number depends on the compiler, because floating point is used to propose a certificate and a branching type. It is never used to accept a certificate: each one is recomputed and checked in exact integers, and positive definiteness is decided in exact integers. With a threshold that is too large, for example `./search 3 31 20`, the program ends with open states and NOT PROVED.

## 6. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. For $`N\ge6`$ the least number of edges is not determined here, except for the cases covered by [proof.md](../proof.md).

## References

- [ACK] N. Alon, S. Cambie, R. J. Kang, *Asymmetric list sizes in bipartite graphs*, Annals of Combinatorics 25 (2021), arXiv:2004.07457.
