# Lists of 4 colours against six lists of b colours

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

Let $`m_4(6,b)`$ be the least $`M`$ for which the complete bipartite graph $`K_{M,6}`$ is not $`(4,b)`$-choosable: it cannot always be coloured from lists of 4 colours on the side with $`M`$ vertices and lists of $`b`$ colours on the side with 6 vertices. Let

```math
\varphi(p,q)=1-6p+33p^2-86p^3+81p^4-12pq+24pq^2-12pq^3+36p^2q-36p^2q^2-12p^3q .
```

**Theorem.** Let $`e_4=0.465433647666759782976\ldots`$ be the minimum of $`\varphi`$ over the points with $`6(p-p_0)^2+4(q-q_0)^2\le0.024^2`$, where $`p_0=0.2071759`$ and $`q_0=0.193658`$. Then

1. $`m_4(6,b)\ge e_4\,b^4`$ for every $`b\ge1`$,
2. $`m_4(6,b)=e_4\,b^4+O(b^2)`$,
3. $`m_4(6,5)=291`$.

The minimum is attained at one point, $`p^*=0.2071758790\ldots`$, $`q^*=0.1936580432\ldots`$.

**Relation to earlier results.** For equal list sizes the numbers with $`N=a+2`$ lists on the small side are studied in [T], with $`m_4(6,4)=122`$, and later in [L] and [C]. From [L, Theorem 1.1] and the counting argument of [T, Theorem 2.2] one gets $`m_4(6,b)\ge(1-1/e)^2b^4`$, with $`(1-1/e)^2=0.3995\ldots`$; this is not stated there for unequal sizes. N. Alon, S. Cambie and R. J. Kang [ACK, Section 7] treat unequal sizes for $`N=a+1`$. I found no earlier value for $`N=a+2`$, $`a=4\ne b`$. The case $`a=3`$ is in [lists-3-against-five](../lists-3-against-five/note.md).

## 2. Translation

Let $`S_1,\dots,S_6`$ be lists of $`b`$ colours (the *members*) and $`E`$ a family of 4-sets of colours (the *edges*). A set of colours that meets every member is a *hitting set*. A colouring exists if and only if some hitting set contains no edge. So $`m_4(6,b)`$ is the least $`|E|`$ for which every hitting set contains an edge. From now on assume that every hitting set contains an edge. Then every hitting set has at least 4 elements.

The *type* of a colour is the set of members that contain it. Colours in no member can be ignored, together with the edges that contain them. We write 12 for $`\{1,2\}`$. A type *occurs* if some colour has it.

**Lemma 1.** If $`\mathcal S`$ is a nonempty set of types with at least 2 elements that occur, then $`|\bigcup\mathcal S|-|\mathcal S|\le2`$.

*Proof.* One colour of each type in $`\mathcal S`$ and one colour of each of the $`6-|\bigcup\mathcal S|`$ remaining members form a hitting set, so $`|\mathcal S|+6-|\bigcup\mathcal S|\ge4`$. ∎

So types have at most 3 elements. For $`|\mathcal S|\ge4`$ the lemma says nothing. The program lists all maximal families of types with 2 or 3 elements for which every nonempty subset satisfies this inequality. There are 346, and up to renaming the members these 7:

- $`F_0`$: all pairs in $`\{1,\dots,5\}`$
- $`F_1`$: 12, 13, 23, 45, 46, 56
- $`F_2`$: 12, 13, 23, 123, 14, 24, 34, 15, 25, 35
- $`F_3`$: 12, 13, 23, 123, 14, 24, 124, 34, 15, 25
- $`F_4`$: 12, 13, 23, 123, 14, 24, 124, 34, 134, 15, 16
- $`F_5`$: all pairs and triples in $`\{1,\dots,4\}`$
- $`F_6`$: 12, and $`1j`$, $`2j`$, $`12j`$ for $`j=3,\dots,6`$

The types that occur are singles and members of one of these families.

**Lemma 2.** A minimal hitting set has 4, 5 or 6 elements, of distinct types. If it has 6, the types are the six singles; call this set of types $`Q_6`$. If it has 5, there is a member $`e`$ such that the types are, for each $`i\ne e`$, either $`\{i\}`$ or $`\{e,i\}`$, and not all are singles. Call such a set of types a *star*.

*Proof.* Each colour of a minimal hitting set has a private member, met by no other colour of the set. So there are at most 6 colours, with distinct types. With 6 colours all types are singles. With 5 colours choose a private member for each; let $`e`$ be the member left over. Each type is contained in $`\{i,e\}`$, where $`i`$ is the chosen private member, and $`e`$ is met. ∎

## 3. A lower bound for the number of edges

For a type $`A`$ let $`x_A`$ be the number of colours of type $`A`$ divided by $`b`$. Then $`x_A\ge0`$ and $`\sum_{A\ni i}x_A=1`$ for each member $`i`$; no limit is taken. Write $`s_i`$ for the weight of the single $`\{i\}`$, and $`N_P=\prod_{A\in P}x_A`$ for a set $`P`$ of types. Let $`H(x)`$ be the sum of $`N_P`$ over all sets $`P`$ of four types with union $`\{1,\dots,6\}`$.

**Lemma 3.** For $`Q=Q_6`$ and for every star $`Q`$ let $`w_Q\ge0`$ be a number, with $`w_Q=0`$ if $`N_Q=0`$. Suppose that

```math
\sum_{Q\supset P}w_Q\le N_P \tag{1}
```

for every set $`P`$ of four types. Then $`|E|/b^4\ge H(x)+\sum_Qw_Q`$.

*Proof.* There are $`N_Pb^4`$ sets with one colour of each type in $`P`$. Let $`y_P`$ be the fraction of them that are edges. If $`P`$ has union $`\{1,\dots,6\}`$, all of them are hitting sets with 4 elements, hence edges. Let $`w_Q>0`$. A set with one colour of each type in $`Q`$, chosen at random, is a hitting set and contains an edge, so $`\sum_{P\subset Q}y_P\ge1`$, and no such $`P`$ has union $`\{1,\dots,6\}`$. Edges with two colours of the same type are not needed for this and are left out of the count. So, with $`P`$ running over the sets of four types with $`N_P>0`$ whose union is not $`\{1,\dots,6\}`$,

```math
\frac{|E|}{b^4}\ge H(x)+\sum_Py_PN_P\ge H(x)+\sum_Qw_Q\sum_{P\subset Q}y_P\ge H(x)+\sum_Qw_Q .\ ∎
```

The weights $`w_Q`$ may depend on $`x`$ and on the region that contains $`x`$.

## 4. The weights

In each case the $`w_Q`$ that are not mentioned are the *basic* ones: $`w_Q=N_Q`$ for stars, and

- in $`F_1,F_2,F_3,F_5`$: $`w_{Q_6}=s_1s_2\cdots s_6`$;
- in $`F_4,F_6`$: $`w_{Q_6}=\prod_{i\ne f}s_i`$, where $`s_f`$ is the largest $`s_i`$;
- in $`F_0`$, where $`s_6=1`$: $`w_{Q_6}=s_1s_2s_3s_4`$, where $`s_5`$ is the largest of $`s_1,\dots,s_5`$. This can be assumed after renaming.

These are 0 if a type of $`Q`$ does not occur.

*Condition (1) for the basic weights.* Let $`N_P>0`$. If $`P`$ misses one member $`e`$, it is completed to some $`Q`$ by a type that contains $`e`$, so the sum in (1) is at most $`N_P\sum_{A\ni e}x_A=N_P`$ as long as $`w_{Q}\le N_Q`$ there. If $`P`$ misses two members $`e,f`$ and is contained in some $`Q`$, then $`P`$ consists of four singles, and the possible completions are the pair $`ef`$, or $`Q_6`$. The sum is then at most $`N_P(x_{ef}+s_e)\le N_P`$, since $`w_{Q_6}/N_P\le s_es_f/s_{\max}\le\min(s_e,s_f)`$, where $`s_{\max}`$ is the largest $`s_i`$ (in $`F_0`$: $`s_5`$). In $`F_0`$ the set $`P`$ of four singles may miss 6 and $`e\le5`$. No pair contains 6, and $`w_{Q_6}/N_P=s_e/s_5\le1`$. (Four types in $`Q_6`$ always miss two members, so the first case only concerns stars.)

*Better weights for $`F_6`$.* For $`j\in\{3,\dots,6\}`$ let $`Z_j`$ be the star $`\{1j,2j\}`$ with the three singles $`k\in\{3,\dots,6\}\setminus\{j\}`$. For $`e\in\{1,2\}`$ consider the condition

```math
A(e,j):\qquad s_e+x_{12}+\tfrac32x_{ej}\le1 .
```

If $`s_1`$ or $`s_2`$ is the largest $`s_i`$, we use the basic weights and rename so that it is $`s_1`$. Otherwise there are three cases.

- **R1.** All $`A(e,j)`$ hold, $`s_3`$ is the largest $`s_i`$ and $`s_3\le\tfrac23`$: $`w_{Z_j}=\tfrac32N_{Z_j}`$ for $`j=3,\dots,6`$.
- **R2.** All $`A(e,j)`$ hold, $`s_3`$ is the largest $`s_i`$ and $`s_3\ge\tfrac23`$: $`w_{Z_j}=N_{Z_j}/s_3`$ for $`j=4,5,6`$.
- **B.** Some $`A(e,j)`$ fails, after renaming $`A(2,3)`$: basic weights for the stars and $`w_{Q_6}=s_1\cdots s_6`$. In the polynomial below this is replaced by the smaller $`s_1s_2s_3(s_4+s_5+s_6-2)`$, because $`uvw\ge u+v+w-2`$ for $`u,v,w\in[0,1]`$.

Condition (1) must be checked again for $`P\subset Z_j`$ in R1 and R2. If $`P`$ is $`Z_j`$ without a single $`k`$, the only completion is $`k`$, because $`1j`$ and $`2j`$ force $`e=j`$ and $`F_6`$ has no pair $`jk`$, and the sum is $`\tfrac32s_kN_P\le\tfrac32s_3N_P\le N_P`$ in R1 and at most $`N_P`$ in R2. If $`P`$ is $`Z_j`$ without the pair $`ej`$, then $`P`$ misses $`e`$, and the completions are among $`\{e\}`$, 12 and $`ej`$, so the sum is at most $`(s_e+x_{12}+\tfrac32x_{ej})N_P\le N_P`$ by $`A(e,j)`$, as $`1/s_3\le\tfrac32`$ in R2.

The program checks (1) once more for every $`P`$ in every case.

## 5. The inequalities

In each case let $`f=H+\sum_Qw_Q`$, a polynomial in the weights of the pairs and triples after inserting $`s_i=1-\sum_{A\ni i,\,|A|\ge2}x_A`$. The program verifies exact certificates for the following.

- For $`F_1,F_2,F_3,F_5`$, for $`F_4`$ with $`s_1`$, $`s_2`$ or $`s_5`$ as the largest $`s_i`$ (enough by symmetry), and for the four cases of $`F_6`$: $`f\ge0.4655`$ on the region. As $`0.4655>e_4`$, these are settled.
- For $`F_0`$ with $`s_5`$ the largest of $`s_1,\dots,s_5`$: $`f\ge0.465434+\tfrac1{25}\bigl(|x-x_0|^2-0.024^2\bigr)`$, where $`x_0`$ has weight $`p_0`$ on the six pairs in $`\{1,\dots,4\}`$ and $`q_0`$ on the four pairs with 5.

A certificate writes the difference of the two sides as an average, over a group of renamings that preserve it and the region, of a sum $`\sum_jc_jv_j^{\mathsf T}B_jv_j`$, where $`c_j`$ is 1 or a product of at most two of the linear constraints of the region, $`v_j`$ is a vector of polynomials and $`B_j`$ is a positive definite rational matrix.

## 6. The minimum in $`F_0`$

Let $`f`$ be the polynomial for $`F_0`$. It has degree 4 in ten variables and is symmetric in the members $`1,\dots,4`$. If the six pairs in $`\{1,\dots,4\}`$ have weight $`p`$ and the four pairs with 5 have weight $`q`$, then $`f=\varphi(p,q)`$. Let $`D`$ be the closed ball $`|x-x_0|\le0.024`$. The program checks in exact arithmetic that

- $`D`$ lies in the interior of the polytope and $`f(x_0)\lt0.465434`$;
- on $`D`$ the matrix of second derivatives of $`f`$ is at least $`0.025`$ times the identity, by its value at $`x_0`$ and bounds for the third and fourth derivatives;
- there is a rational point $`y`$ in $`D`$, close to $`(p^*,q^*)`$, with so small a gradient that the minimum over $`D`$ is less than $`10^{-15}`$ away from $`y`$, and in the interior.

So $`f`$ has exactly one minimum $`x^*`$ on $`D`$. By uniqueness it is symmetric in $`1,\dots,4`$, so its value is the minimum of $`\varphi`$ in the theorem, $`e_4`$. Outside $`D`$, in the region with $`s_5`$ the largest single, $`f\ge0.465434>f(x_0)\ge e_4`$ by Section 5. So $`f\ge e_4`$ there. Together with Section 5 and Lemma 3 this proves part 1.

## 7. The construction

Take integers $`n_{ij}\ge0`$ for the pairs in $`\{1,\dots,5\}`$ with $`n_i:=b-\sum_jn_{ij}\ge0`$, and lists with $`n_{ij}`$ colours of type $`ij`$, $`n_i`$ colours of type $`\{i\}`$ for $`i\le5`$, and $`b`$ colours of type $`\{6\}`$. The edges are all 4-sets of colours of the following distinct types:

- four types with union $`\{1,\dots,6\}`$;
- the four types of a star other than $`\{6\}`$, for every star in $`F_0`$;
- $`\{1\},\{2\},\{3\},\{4\}`$.

A hitting set contains a colour of type $`\{6\}`$, and at least three other colours, since two types with at most 2 elements do not cover $`\{1,\dots,5\}`$. So it has at least 4 elements, and the proof of Lemma 2 applies to every minimal hitting set. If such a set has 4 elements, its types are distinct with union $`\{1,\dots,6\}`$, and it is an edge. If it has 5 elements, its types form a star, and the star contains $`\{6\}`$, because no pair contains 6, and the other four colours form an edge. If it has 6 elements, its colours of types $`\{1\},\dots,\{4\}`$ form an edge. So every hitting set contains an edge. As $`s_6=1`$, the number of edges is exactly $`b^4f(n/b)`$, with the polynomial $`f`$ of Section 6. For large $`b`$ let $`n_{ij}`$ be the integers nearest to $`bp^*`$ and $`bq^*`$. Then $`n/b-x^*`$ is $`O(1/b)`$, and the gradient of $`f`$ at the interior minimum $`x^*`$ is 0. So $`|E|=e_4b^4+O(b^2)`$, which proves part 2; the constant in $`O`$ takes care of small $`b`$.

For $`b=5`$ take all $`n_{ij}=1`$. Then $`|E|=291`$, and $`625\,e_4>290`$. This proves part 3. ∎

## 8. The program

Run `python3 check.py` (Python 3.9 or later, standard library only, about 10 seconds). It rebuilds the families, the minimal hitting sets, the weights and the polynomials from the definitions, checks (1) in all cases, the 12 certificates in [certs/](certs/), the statements of Section 6, and from Section 7 the types of the edges, their number and the value 291, all in exact arithmetic. The step to $`O(b^2)`$ is by hand. The last line must begin with `ALL OK`.

## 9. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. A second program (not included here), written separately, confirmed the families, condition (1), all 12 certificates and the 291 lists for $`b=5`$.

## References

- [ACK] N. Alon, S. Cambie, R. J. Kang, *Asymmetric list sizes in bipartite graphs*, Annals of Combinatorics 25 (2021), arXiv:2004.07457.
- [T] J. Allagan, B. Bobga, K. Pereyra, F. F. Ngwane, S. Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, arXiv:2612.00371 (2026).
- [L] Y.-J. Lee, *Resolution of the Deficit-2 Choice-Number Threshold Conjecture*, Zenodo (2026), [doi:10.5281/zenodo.24837339](https://doi.org/10.5281/zenodo.24837339).
- [C] T. Correia, *The third choice-number threshold and DP-coloring of complete bipartite graphs*, Zenodo (2026), [doi:10.5281/zenodo.25260769](https://doi.org/10.5281/zenodo.25260769).
