# Lists of 2 colours against seven lists of b colours

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

As in [six-lists.md](../six-lists/six-lists.md), let $`m(N,b)`$ be the least $`M`$ for which the complete bipartite graph $`K_{M,N}`$ is not $`(2,b)`$-choosable, with lists of 2 colours on the side with $`M`$ vertices.

**Theorem 1.** For every $`b\ge1`$

```math
0.38\,b^2\ \le\ m(7,b)\ \le\ \frac{5b^2+7k^2}{12},
```

where $`k\in\{0,1,2,3\}`$ is the distance from $`b`$ to the nearest multiple of 6.

So $`m(7,b)/b^2`$ tends to a limit between $`0.38`$ and $`5/12=0.4166\ldots`$ The exact value is open. The upper bound is by hand. The lower bound uses the computer-assisted bounds for five and six long lists and one new certificate, which a program checks in exact arithmetic.

**Relation to earlier results.** The inequality $`M\log_2N\ge b^2`$ of [proof.md](../proof.md) gives $`0.356\,b^2`$ for $`N=7`$. Since $`3/7>5/12`$, a seventh long list does help for large $`b`$, unlike a fifth. I know of no earlier statement of the case $`N=7`$.

**Upper bound.** Let $`s`$ be an integer nearest to $`b/6`$, rounded down for $`b\equiv3`$ modulo 6; then $`4s\le b`$. (For $`b\le3`$ we have $`s=0`$; empty sets and equal members are allowed.) Take disjoint sets $`P_0,\dots,P_6`$ of sizes $`s,\,s,\,2s,\,2s,\,2s,\,b-3s,\,b-4s`$, and join all of $`P_i`$ to all of $`P_j`$ for the pairs $`01,\,02,\,12,\,34,\,56`$. The seven members are the unions of the $`P_i`$ with $`i`$ in

```math
\{0,3,5\},\ \{0,4,5\},\ \{2,3,6\},\ \{2,4,6\},\ \{1,2,5\},\ \{0,1,3,6\},\ \{0,1,4,6\}.
```

Each has $`b`$ elements. An independent set meets at most one of $`P_0,P_1,P_2`$, at most one of $`P_3,P_4`$ and at most one of $`P_5,P_6`$. Suppose it does not meet $`P_6`$. If it does not meet $`P_2`$, it misses $`\{2,3,6\}`$ or $`\{2,4,6\}`$; if it meets $`P_2`$, it misses $`\{0,1,3,6\}`$ or $`\{0,1,4,6\}`$. Suppose it meets $`P_6`$, so not $`P_5`$. If it does not meet $`P_0`$, it misses $`\{0,3,5\}`$ or $`\{0,4,5\}`$; if it meets $`P_0`$, it misses $`\{1,2,5\}`$. By Lemma 3 of [proof.md](../proof.md), $`m(7,b)`$ is at most the number of edges, which is

```math
s^2+2s^2+2s^2+4s^2+(b-3s)(b-4s)=\frac{5b^2}{12}+21\Big(s-\frac b6\Big)^2=\frac{5b^2+7k^2}{12}.
```

**The limit.** With $`f(N)`$ as below, $`m(N,b)\ge f(N)b^2`$. Conversely $`f(N)`$ is attained by a weighted jam, and blowing up its vertices $`v`$ to independent sets of $`\lceil x_vb\rceil`$ elements, and then shrinking each member to $`b`$ elements, which keeps a jam, gives $`m(N,b)\le f(N)b^2+O(b)`$. So the limit is $`f(7)`$.

## 2. What is taken over from six-lists.md

We use the words and notation of Sections 2 and 3 of [six-lists.md](../six-lists/six-lists.md): jam, type, condition (J), $`w`$, $`Q`$, $`N(\cdot)`$, $`d_v`$, and $`f(N)`$, the least $`Q`$ of a weighted jam with $`N`$ members. We have to prove $`f(7)\ge\theta:=\tfrac{19}{50}`$. The known bounds are

```math
f(2)\ge1,\quad f(3)\ge\tfrac34,\quad f(4)\ge\tfrac12,\quad f(5)\ge\tfrac12,\quad f(6)\ge\tfrac37 .
```

The first three are Lemma 5 there, the last is proved in its Section 5, and $`f(5)\ge\frac12`$ is proved in [five-lists.md](../five-lists/five-lists.md) by a finite search. Lemmas 1 to 4 there hold as they stand.

Suppose $`q:=f(7)\lt\theta`$. Lemmas 6 and 7 and their proofs hold with 7 in place of 6. This gives a minimiser $`G`$ with positive weights and distinct types, in which vertices with disjoint types are adjacent, and one $`\lambda\ge0`$ with $`\sum_i\lambda_i=2q`$, $`d_T=\lambda(T)`$, and $`w(N(T)\cap N(U))\le\lambda(T\cap U)`$ for distinct non-adjacent $`T,U`$. A vertex is named by its type. Lemma 8 becomes: $`1\le|T|\le5`$; $`d_T\le2q\lt1`$; and if $`T\ne U`$ are not adjacent and $`a=7-|T\cup U|`$, then $`w(N(T)\cup N(U))\ge c_a`$ with $`c_1=1`$, $`c_2=\tfrac{49}{128}`$, $`c_3=\tfrac{295}{1024}`$, $`c_4=c_5=\tfrac{131}{1024}`$. The proof is the same, as $`\varphi_a(1-c_a)^2\ge\theta`$ for $`2\le a\le5`$, where $`\varphi_a`$ is the bound for $`f(a)`$ above.

## 3. Four members outside a type of size 3

**Lemma 1.** Let (J) hold for a graph with 4 members and weights $`\ge0`$, and put $`m_i=w(S_i)`$, arbitrary. There is a graph with (J), the same $`m_i`$ and $`Q`$ not larger, with positive weights and distinct types, nonempty and not $`[4]`$, in which vertices with disjoint types are adjacent.

*Proof.* Only finitely many typed graphs have distinct types, and for each of them the weights with $`w(S_i)=m_i`$ and $`Q`$ at most the given value form a compact set (empty types excluded). By Lemma 1 of six-lists.md this family is not empty. Take one with the largest $`\sum_vx_v|A_v|^2`$, and delete vertices of weight 0. If two vertices $`T,U`$ with disjoint types were not adjacent, the step in the proof of Lemma 6 of six-lists.md would give a graph with (J), the same $`m_i`$, $`Q`$ not larger and a larger $`\sum_vx_v|A_v|^2`$. If the new vertex has the type of an old one, merge the two as in Lemma 1 there; this does not change that sum. The type of the new vertex is not $`[4]`$ by (J). This is a contradiction. ∎

Now let $`T`$ be a vertex of the minimiser with $`|T|=3`$, say $`T=\{5,6,7\}`$, so that $`1,2,3,4`$ are the members outside $`T`$. For a nonempty set $`A\subseteq[4]`$ let $`z_A`$ be the weight of the neighbours $`V`$ of $`T`$ with $`V\setminus T=A`$. Neighbours contained in $`T`$ play no part. Then

```math
m_i:=w(S_i\setminus N(T))=1-\sum_{A\ni i}z_A\qquad(i\in[4]).
```

**Lemma 2.** There are numbers $`y_A\ge0`$, for $`A\subset[4]`$ of size 1 to 3, with $`\sum_{A\ni i}y_A=m_i`$ for $`i\in[4]`$ and

```math
Q(G-N(T))\ \ge\ \sum_{\{A,B\}:\ A\cap B=\emptyset\ \text{or}\ A\cup B=[4]}y_Ay_B\ +\ \sum_{i=1}^4e_i ,
```

where $`e_i`$ is the product of the two smaller ones of the three numbers $`y_{\{i,j\}}`$, $`j\ne i`$.

*Proof.* By Lemma 3 of six-lists.md, $`G-N(T)`$ with the four members $`S_i\setminus N(T)`$ satisfies (J). Apply Lemma 1 and let $`y_A`$ be the weight of the vertex of type $`A`$, or 0. Two different types that are disjoint are adjacent, and two with union $`[4]`$ are adjacent by (J). The three types $`\{i,j\}`$ have union $`[4]`$. So if all three occur, two of them are adjacent, and this edge has weight at least $`e_i`$; otherwise $`e_i=0`$. These edges are different for different $`i`$, and they are not among the pairs in the first sum. ∎

## 4. The linear system

The monomials, the impossible patterns and the averages $`y(m)`$ are defined as in Section 4 of [six-lists.md](../six-lists/six-lists.md), with the 119 types of size 1 to 5 and the 5040 permutations of the members. There are 2135 orbits of possible monomials. We use the same rows and the same kinds of squares, with these changes.

- **sum, mass, degree, common** as there, with $`\theta=\tfrac{19}{50}`$; **union** with the $`c_a`$ of Section 2.
- **paint** with $`a=7-|T|\in\{2,\dots,6\}`$ and the bounds $`\varphi_a`$ of Section 2. **paint3** for $`|T|=4`$.
- **Squares:** $`r=1`$ (order 127), $`r=x_T`$ for one $`T`$ of each size 1 to 5 (orders 183, 214, 227, 228, 217) and $`r=\lambda_1`$ (order 120).

**The virtual rows.** Consider one of the 5040 copies of the minimiser. If the type $`T=\{5,6,7\}`$ occurs in it, take $`y`$ from Lemma 2. (This choice does not change the minimiser, so all other rows stay valid.) For $`i\in[4]`$ let $`h(i)`$ be a $`j\ne i`$ with the largest $`y_{\{i,j\}}`$; ties are broken in any way. Renumber $`1,2,3,4`$ so that $`y_{\{1,2\}}`$ is the largest of the six pair weights. Then we may take $`h(1)=2`$ and $`h(2)=1`$. Of the nine possibilities for $`(h(3),h(4))`$ four remain up to the exchange of 1 and 2 and, independently, of 3 and 4:

```math
(h(3),h(4))\in\{(4,3),\ (4,1),\ (1,1),\ (1,2)\}.
```

So every copy that contains $`T`$ is put, after a renumbering of $`1,\dots,4`$, into one case $`g\in\{1,2,3,4\}`$. Let $`u=(1;\,y_A;\,z_A)\in\mathbb R^{30}`$ be the vector of the 14 numbers $`y_A`$ and the 15 numbers $`z_A`$ after the renumbering, and let $`M_g`$ be the sum of $`x_T\,uu^{\mathsf T}`$ over the copies in case $`g`$, divided by 5040. Then $`M_g`$ is positive semidefinite with entries $`\ge0`$. This gives $`4\cdot465=1860`$ more variables, and the following rows.

- **vsplit:** for two entries $`p,p'`$ of the part $`(1;z)`$, the sum of $`M_1+M_2+M_3+M_4`$ over the orbit $`O`$ of the pair $`\{p,p'\}`$ under the 24 permutations of $`[4]`$ equals $`|O|`$ times the average of $`x_Tpp'`$. The latter is a sum of values $`y(m)`$.
- **vmass:** $`M_g\bigl(\sum_{A\ni i}(y_A+z_A)-1,\ p\bigr)=0`$ for $`i\in[4]`$ and each entry $`p`$ of $`u`$.
- **vord:** $`M_g(y_B-y_{B'},\,p)\ge0`$ for each entry $`p`$, where $`B=\{1,2\}`$ and $`B'`$ is any other pair, or $`B=\{i,h(i)\}`$ and $`B'\ni i`$ is another pair.
- **vedge:** the average of $`x_TQ(G-N(T))`$ minus the sum over $`g`$ of $`\sum_{\{A,B\}}M_g(y_A,y_B)`$ is $`\ge0`$. Here $`\{A,B\}`$ runs through the pairs in Lemma 2, disjoint or with union $`[4]`$, and through the four pairs $`\{i,j\},\{i,j'\}`$ with $`\{j,j'\}=[4]\setminus\{i,h(i)\}`$.

Here $`M_g(\cdot,\cdot)`$ is the bilinear form of $`M_g`$. All rows follow from Lemma 2 and the choice of the renumbering.

## 5. The certificate

The file [cert7.json](cert7.json) has a form similar to the one in Section 5 of six-lists.md, without the matrices $`B_k`$: rational multipliers for 2089 rows and a positive definite rational matrix $`Z_k`$ for each of the 11 squares (7 of the old kind and $`M_1,\dots,M_4`$). The program [verify7.py](verify7.py) checks in integers and fractions that the multipliers of inequalities are $`\ge0`$, that the row $`2\theta-\sum\lambda_i\ge0`$ has a positive multiplier, that every $`Z_k`$ is positive definite, that $`2\theta\lt1`$ and $`\varphi_a(1-c_a)^2\ge\theta`$, and that in

```math
\sum_R\mu_RL_R+\sum_k\langle Z_k,M_k\rangle
```

all 3995 variables have coefficients $`\le0`$.

*End of the proof.* For the minimiser all rows hold, the matrices $`M_k`$ are positive semidefinite and all variables are $`\ge0`$. As $`q\lt\theta`$, the row $`2\theta-\sum\lambda_i=2(\theta-q)`$ is strictly positive. So the expression is positive on one side and $`\le0`$ on the other. This contradiction proves $`f(7)\ge\tfrac{19}{50}`$. ∎

Run `python3 verify7.py cert7.json` (Python 3, standard library only, about 4 minutes). The last line must be `VERIFIED: Q >= 19/50 for N = 7`. In the program the members are numbered from 0, $`T=\{0,1,2\}`$, and the numbers $`1,2,3,4`$ above are the members $`3,4,5,6`$.

## 6. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. The lower bound depends on the finite search of [five-lists.md](../five-lists/five-lists.md) and the certificate of [six-lists.md](../six-lists/six-lists.md). I know of no weighted jam with 7 members and $`Q\lt5/12`$.
