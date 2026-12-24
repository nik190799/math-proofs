# Lists of 3 colours against five lists of b colours

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

Let $`m`$ be the least $`M`$ for which the complete bipartite graph $`K_{M,5}`$ is not $`(3,b)`$-choosable: it cannot always be coloured from lists of 3 colours on the side with $`M`$ vertices and lists of $`b`$ colours on the side with 5 vertices. Write $`m=m_3(5,b)`$.

**Theorem.** For every $`b\ge1`$

```math
\frac{13\,b^3}{27}\ \le\ m_3(5,b)\ \le\ \frac{13\,b^3+6b\,r^2+8\,r^3}{27},
```

where $`r\in\{0,1,-1\}`$ and $`b\equiv r`$ modulo 3. The lower bound is attained exactly when $`3\mid b`$. So $`m_3(5,3k)=13k^3`$ for every $`k`$.

The upper bound is by hand. The lower bound is by hand up to 14 polynomial inequalities, for which a program checks exact certificates; the statement on equality also uses a rank computed by the program. As $`m_3(5,b)`$ is an integer, the theorem also gives $`m_3(5,b)=1,4,13,61`$ for $`b=1,2,3,5`$.

**Relation to earlier results.** N. Alon, S. Cambie and R. J. Kang [ACK, Section 7] study the numbers $`m_a(N,b)`$ for lists of $`a`$ colours against $`N`$ lists of $`b`$ colours and settle $`N=a+1`$ for $`a\le3`$ and all $`b\ge2`$, and for $`a\ge4`$ when $`b`$ is much larger than $`a`$. For equal list sizes the value $`m_3(5,3)=13`$ is in *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs* [T], which treats $`N=a+2`$ and more when $`a=b`$. The construction in Section 2 below, with its count $`b(x^2+y^2+z^2)+4xyz`$ and the constant $`13/27`$, is that of [T, Corollary 4.4], stated there for $`a=b`$; the lower bound over all families of lists is what is new here. I found no earlier statement for $`N=a+2`$ with $`3\le a\ne b`$.

## 2. Translation and upper bound

If five lists $`S_1,\dots,S_5`$ of $`b`$ colours (the *members*) and a family $`E`$ of 3-sets of colours (the *edges*) are given, a colouring exists if and only if some set of colours that meets every member contains no edge. (Such a set $`H`$ colours the five vertices from $`H`$ and the others from outside $`H`$. Conversely take for $`H`$ the colours used on the five vertices.) Call a set that meets every member a *hitting set*. So $`m_3(5,b)`$ is the least $`|E|`$ for which every hitting set contains an edge.

**Upper bound** (the construction of [T, Corollary 4.4]). Let $`b=x+y+z`$ with $`x,y,z\ge0`$. Take disjoint sets $`P_{ij}`$ for $`1\le i\lt j\le4`$ with $`|P_{12}|=|P_{34}|=x`$, $`|P_{13}|=|P_{24}|=y`$, $`|P_{14}|=|P_{23}|=z`$. For $`i\le4`$ let $`S_i`$ be the union of the three sets $`P_{ij}`$, and let $`S_5`$ consist of $`b`$ new colours. The edges are

- one colour from each of $`P_{12},P_{34}`$, or $`P_{13},P_{24}`$, or $`P_{14},P_{23}`$, and one from $`S_5`$: $`b(x^2+y^2+z^2)`$ edges;
- one colour from each of the three sets $`P_{ij}`$ at $`i`$, for $`i=1,2,3,4`$: $`4xyz`$ edges.

A hitting set contains a colour of $`S_5`$, and the pairs $`ij`$ of its other colours cover $`\{1,2,3,4\}`$. If two of these pairs are disjoint, there is an edge of the first kind. Otherwise the pairs form a star or a triangle, and as they cover all of $`\{1,2,3,4\}`$ they form a star with three pairs, which gives an edge of the second kind. With $`x,y,z`$ as equal as possible, that is $`\tfrac{b-r}3,\tfrac{b-r}3,\tfrac{b+2r}3`$, the number of edges is

```math
b(x^2+y^2+z^2)+4xyz=\frac{13b^3+6br^2+8r^3}{27}.
```

## 3. Types

The *type* of a colour is the set of members that contain it, a nonempty subset of $`\{1,\dots,5\}`$; we write 12 for $`\{1,2\}`$. Colours in no member can be dropped. Suppose every hitting set contains an edge.

**Lemma 1.** If $`\mathcal S`$ is a nonempty set of types with at least 2 elements that occur, then $`|\bigcup\mathcal S|-|\mathcal S|\le2`$.

*Proof.* One colour of each type in $`\mathcal S`$ and one from each of the $`5-|\bigcup\mathcal S|`$ remaining members form a hitting set. It contains an edge, so it has at least 3 elements. ∎

So types have at most 3 elements, a type with 3 elements meets every type with 2 elements that occurs, and two types with 3 elements share 2 members. For $`|\mathcal S|\ge3`$ the lemma says nothing. Sets of 3 elements that pairwise share 2 elements either lie in a set of 4 elements or all contain the same pair. Hence, up to renaming the members, the types with 3 elements that occur are contained in the list below, and the pairs that occur meet all types that are listed:

$`F_0`$: none; $`F_1`$: 123; $`F_2`$: 123, 124; $`F_3`$: 123, 124, 125; $`F_4`$: 123, 124, 134; $`F_5`$: 123, 124, 134, 234.

More precisely, a family of types that occur, with exactly these types of 3 elements, is contained in the family $`F_k`$ that consists of the five singles, these types and all pairs that meet each of them.

**Lemma 2.** Hitting sets with 3 elements are edges, and their three types are distinct. A minimal hitting set with more than 3 elements has 4 or 5 elements, of distinct types with 1 or 2 elements. For 4 elements the types are, for some member $`e`$, one of $`\{i\},\{e,i\}`$ for each $`i\ne e`$, and not all four are $`\{i\}`$. For 5 elements they are the five singles.

*Proof.* A hitting set contains an edge, so a hitting set with 3 elements is one. If two of its colours had the same type, two colours would be enough, which is impossible. In a minimal hitting set each colour has a private member, met by no other colour of the set. So there are at most 5 colours, with distinct types. With 5 colours all members are private, so all types are singles. With 4 colours choose a private member $`i`$ for each. Exactly one member $`e`$ is not chosen, and each type is $`\{i\}`$ or $`\{e,i\}`$. As $`e`$ is met, not all are $`\{i\}`$. ∎

There are 65 sets of 4 types of this kind. Write $`\mathcal Q`$ for these 65 sets and the set of the five singles.

## 4. A lower bound for the number of edges

For a type $`A`$ let $`x_A`$ be the number of colours of type $`A`$ divided by $`b`$. So $`x_A\ge0`$ and $`\sum_{A\ni i}x_A=1`$ for each member $`i`$. For a set $`P`$ of types let $`N_P=\prod_{A\in P}x_A`$. Let $`H(x)`$ be the sum of $`N_P`$ over all sets $`P`$ of three types with union $`\{1,\dots,5\}`$.

**Lemma 3.** Let $`\mu_Q\ge0`$ for $`Q\in\mathcal Q`$ be numbers with

```math
\sum_{Q\in\mathcal Q,\ Q\supset P}\mu_Q\prod_{A\in Q\setminus P}x_A\ \le\ 1 \tag{1}
```

for every set $`P`$ of three types that is contained in some $`Q\in\mathcal Q`$. Then

```math
\frac{|E|}{b^3}\ \ge\ H(x)+\sum_{Q\in\mathcal Q}\mu_QN_Q .
```

*Proof.* For a set $`P`$ of three types with $`N_P>0`$ let $`y_P`$ be the fraction of edges among the $`N_Pb^3`$ triples with one colour of each type in $`P`$. By Lemma 2, $`y_P=1`$ if the union of $`P`$ is $`\{1,\dots,5\}`$. Let $`Q\in\mathcal Q`$ with $`N_Q>0`$. Every set with one colour of each type in $`Q`$ is a hitting set, so it contains an edge. Averaging over these sets gives $`\sum_{P\subset Q}y_P\ge1`$. The sets $`P\subset Q`$ of three types are not hitting, because $`Q`$ is minimal. So, with sums over the $`P`$ in (1) that have $`N_P>0`$,

```math
\frac{|E|}{b^3}\ge H(x)+\sum_Py_PN_P\ge H(x)+\sum_Py_PN_P\sum_{Q\supset P}\mu_Q\frac{N_Q}{N_P}=H(x)+\sum_Q\mu_QN_Q\sum_{P\subset Q}y_P\ge H(x)+\sum_Q\mu_QN_Q .\ ∎
```

We use one choice of $`\mu_Q`$ for all $`x`$: polynomials $`\mu_Q(x)`$ of degree at most 2 in the numbers $`x_A`$, $`|A|\le2`$. They are given in [certs/mu.json](certs/mu.json) for one $`Q`$ of each of the 5 orbits under renaming the members, and are carried over to the others by renaming; the program checks that this is well defined. For the five singles $`\mu_Q=\tfrac{3801}{4096}`$.

## 5. The inequalities

The following 14 inequalities are needed. They are named as in the program.

- On the region $`x_A\ge0`$ $`(|A|\le2)`$, $`\sum_{A\ni i,\,|A|\le2}x_A\le1`$ for all $`i`$:
  - $`\mu_Q\ge0`$ for one $`Q`$ of each remaining orbit: $`Q=\{12,3,4,5\}`$, $`\{12,13,4,5\}`$, $`\{12,13,14,5\}`$, $`\{12,13,14,15\}`$ (`mu5` to `mu8`);
  - (1) for one $`P`$ of each orbit: $`P=\{1,2,3\}`$, $`\{45,1,2\}`$, $`\{12,13,4\}`$, $`\{12,13,14\}`$ (`load0` to `load3`). These are all orbits: three types out of some $`Q\in\mathcal Q`$ are three singles, or contain 1, 2 or 3 pairs, which share the member $`e`$ if there are several, and the private members are distinct.
- For each of the families $`F_0,\dots,F_5`$, on the polytope of its weights $`x`$:

```math
f(x)=H(x)+\sum_{Q\in\mathcal Q}\mu_Q(x)N_Q(x)-\tfrac{13}{27}\ \ge\ 0 .
```

Here $`x_A=0`$ for types outside the family. The weights of every family lie in the region above. So by Lemma 3 these inequalities give $`|E|\ge\tfrac{13}{27}b^3`$.

**Certificates.** Each target polynomial $`t`$ (for the families after eliminating the weights of the singles by $`x_{\{i\}}=1-\sum`$) is written in the form

```math
t=\frac1{|G|}\sum_{g\in G}g\cdot\Bigl(\sum_jc_j\,v_j^{\mathsf T}B_jv_j\Bigr),
```

where $`G`$ is a group of renamings of the members that preserves $`t`$ and the region, each $`c_j`$ is 1 or a product of at most two of the constraints that are $`\ge0`$ on the region, $`v_j`$ is a vector of polynomials with integer coefficients, and $`B_j`$ is a positive definite rational matrix. This shows $`t\ge0`$ on the region.

The program [check.py](check.py) builds the families, the set $`\mathcal Q`$, the targets and the constraints from the definitions. It compares all coefficients in the identity exactly. For positive definiteness the file contains lower triangular integer matrices $`L_j`$, and the program checks in integers that $`2^{80}B_j-L_jL_j^{\mathsf T}`$, with rounding errors allowed for, is strictly diagonally dominant with positive diagonal.

## 6. Equality

For $`3\mid b`$ the upper bound equals $`13b^3/27`$. Conversely take lists and edges with $`|E|=\tfrac{13}{27}b^3`$, and let $`x`$ be the weights. After renaming, the types lie in some $`F_k`$, and $`f(x)=0`$ there. So for each $`j`$ with $`c_j=1`$ and each $`g\in G`$ all entries of $`g\cdot v_j`$ vanish at $`x`$, because $`B_j`$ is positive definite. The program checks that these entries span all polynomials of degree at most 3 that vanish at the following points of the family: $`x_{ij}=\tfrac13`$ for the six pairs in a set of four members, and the weight of the fifth member entirely on its single. (These points number 5, 2, 1, 0, 1, 1 for $`F_0,\dots,F_5`$. The rank is computed modulo the prime $`2^{61}-1`$, which can only make it smaller.) These points are affinely independent. So for any other $`x`$ some polynomial of degree at most 2 vanishes at all of them but not at $`x`$. Hence $`x`$ is one of them; for $`F_3`$ there is none, and equality is impossible. Then $`b/3`$ is a number of colours, so $`3\mid b`$. ∎

## 7. The program

Run `python3 check.py` (Python 3.9 or later, standard library only, about 15 seconds). It prints one line for each of the 14 inequalities, and the last line must begin with `ALL OK`.

## 8. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. A second program (not included here), which builds the targets from the statements above and tests positive definiteness by determinants, confirmed all 14 certificates.

## References

- [ACK] N. Alon, S. Cambie, R. J. Kang, *Asymmetric list sizes in bipartite graphs*, Annals of Combinatorics 25 (2021), arXiv:2004.07457.
- [T] J. Allagan, B. Bobga, K. Pereyra, F. F. Ngwane, S. Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, arXiv:2612.00371 (2026).
