# Many colours: tables with large cliques

This is the second part of the page [Many colours: for all large k the Ramsey numbers of long even cycles and paths exceed 2(k-1)n and (k-1)m](proof-cycles-many-colours.md), called the main page. It contains Sections 9 to 12. The definition of a table, the properties (B1) to (B4), the inequality (1), the Proposition, Theorems A and B and the Corollary are on the main page, in the introduction and in Sections 1 and 2.

Worked out with the help of an AI assistant. No human expert has read this proof.

For convenience: a table has cards $U_i$ ($i\in\mathbb Z_c$, weight 1) and cells $X_x$ ($x\in\mathbb Z_{2c}$, weight $\frac12$). $U_i$ has the value 1 at $P_i$, the cells $X_{2i}$, $X_{2i+1}$ have it at $A_i$, and $X_{2i-1}$, $X_{2i}$ at $F_i$. The Proposition says: a table with (B1) to (B4) gives decks with $W=2k-2+d$ for all large $k$, if $d\gt0$ is rational and $d\lt\frac12-\frac1{8c}\sum_Q|Q|^2$, the sum over the cliques.

## 9. A rule for tables

Let $c\ge4$ be even. Numbers of cells are taken modulo $2c$. Let a list of cliques be given such that any two cells of one clique have numbers of the same parity. Every pair of cells in a clique can be written as $`\lbrace X_x,X_{x+\delta}\rbrace`$ with an even $\delta$, $2\le\delta\le c$; the pair is called a **hole** with distance $\delta$ and midpoint $x+\frac\delta2$. For $\delta\lt c$ the midpoint is a well defined element of $\mathbb Z_{2c}$. For $\delta=c$ there are two midpoints, which differ by $c$. So in all cases the midpoint is well defined modulo $c$. We assume

(M) the midpoints of the holes, taken modulo $c$, run through $\mathbb Z_c$ exactly once.

Here a pair that lies in two cliques would count twice, so (M) excludes this. In particular there are exactly $c$ holes.

Recall that $X_y$ and $X_{y+1}$ have the value 1 at a common label: it is $A_i$ if $y=2i$, and $F_i$ if $y=2i-1$. Denote this label by $[y]$. The labels $[y]$, $y\in\mathbb Z_{2c}$, are all the labels $A_i$ and $F_i$. The table is defined as follows.

- Every $U_i$ has the value 0 at all $F_j$. For $i\ne j$ exactly one of $U_i$, $U_j$ has the value 0 at the label $P$ of the other, chosen arbitrarily. Otherwise the cards $U_i$ are third.
- For every even $\delta$ with $2\le\delta\le c-2$ and every $x\in\mathbb Z_{2c}$ consider $x+\frac\delta2$. If it is the midpoint of a hole with a distance at most $\delta$, then $X_{x+\delta+1}$ has the value 0 at the label $[x-1]$. Otherwise $X_x$ has the value 0 at the label $[x+\delta]$.
- Cells have no labels $P_j$. In the main colours where nothing else is said they are third.

In the second item a cell never gets the value 0 at one of its two labels with value 1, because $\delta\ge2$ and $\delta+1\le c-1$.

**Lemma 8.** If (M) holds, this table has the properties (B1) and (B4). If (B2) holds too, then (B3) holds.

*Proof of (B1).* Two cards $U_i$, $U_j$ meet at a label $P$. A card $U_i$ and a cell meet at the label $F_j$ where the cell has the value 1. Two cells at distance 1 have a common label with value 1. Call the instruction for $\delta$ and $x$ the instruction $(x,\delta)$.

Two cells at an odd distance from 3 to $c-1$ have the form $X_x$, $X_{x+\delta+1}$ with $\delta$ even, $2\le\delta\le c-2$. The instruction $(x,\delta)$ makes them meet in both cases: the label $[x-1]$ belongs to $X_x$, and the label $[x+\delta]$ to $X_{x+\delta+1}$.

Let the distance be even and less than $c$, so the cells are $X_x$, $X_{x+\delta}$ with $2\le\delta\le c-2$. Let $\mu=x+\frac\delta2$.

- If no hole with a distance at most $\delta$ has the midpoint $\mu$, then $(x,\delta)$ gives $X_x$ the value 0 at $[x+\delta]$, which belongs to $X_{x+\delta}$.
- If a hole with the midpoint $\mu$ has distance $\delta$, it is the pair itself, and the two cells are in a common clique.
- If a hole with the midpoint $\mu$ has distance at most $\delta-2$, then $\delta\ge4$. The instruction $(x+1,\delta-2)$ has the same $x+1+\frac{\delta-2}2=\mu$. It gives the cell with the number $(x+1)+(\delta-2)+1=x+\delta$ the value 0 at $[x]$, which belongs to $X_x$.

Let the cells be $X_x$, $X_{x+c}$. By (M) there is exactly one hole whose midpoint is $x+\frac c2$ modulo $c$. If its distance is $c$, it is the pair itself. Otherwise its distance is at most $c-2$. We can exchange the two cells, which replaces $x+\frac c2$ by $x+\frac c2+c$; so we may assume that the midpoint is $x+\frac c2$ modulo $2c$. Then the instruction $(x+1,c-2)$ gives $X_{x+c}$ the value 0 at $[x]$.

*The pairs are met only once.* There are $2c\cdot\frac{c-2}2=c(c-2)$ instructions. An instruction gives one cell the value 0 at a label of two other cells, so it makes two pairs meet. The pairs of cells that are neither holes nor at distance 1 number $\binom{2c}2-2c-c=2c(c-2)$, twice the number of instructions. We have shown that the instructions make all of them meet. So every such pair is met by exactly one instruction, different instructions give different pairs of a cell and a label, and holes are never met by an instruction.

*Proof of (B4).* For the cards $U_i$ we have $\varphi=c$, and the sum of $t$ is $c(c-1)-\binom c2=\frac{c(c-1)}2$. So they contribute $c^2-\frac{c(c-1)}2=\frac{c(c+1)}2$. For a cell let $f$ be the number of labels $F_j$ and $\alpha$ the number of labels $A_j$ where it has the value 0. Then $\varphi=1+f$ and $t=c-1-\alpha$. The sum of $f+\alpha$ over all cells is $c(c-2)$. So the cells contribute $\frac12\left(2c(2-c)+c(c-2)\right)=-\frac{c(c-2)}2$. The total is $\frac{c(c+1)}2-\frac{c(c-2)}2=\frac{3c}2$.

*Proof of (B3).* Let $\alpha_j$ and $f_j$ be the numbers of cells with value 0 at $A_j$ and $F_j$. For a cell $y$ let $g_y$ be the number of holes that contain it; this is the sum of $|Q|-1$ over the cliques $Q$ that contain $y$. Consider the pairs that consist of $y$ and another cell, not at distance 1 and not a hole. There are $2c-3-g_y$ of them, and each is met by exactly one instruction. An instruction that gives $y$ the value 0 makes two of them meet. An instruction that gives another cell the value 0 at a label where $y$ has the value 1 makes one of them meet. So the number of the latter is $\equiv1+g_y$ modulo 2. For $y=X_{2j}$ these labels are $A_j$, $F_j$, and for $y=X_{2j+1}$ they are $A_j$, $F_{j+1}$:

$$\alpha_j+f_j\equiv1+g_{2j},\qquad\alpha_j+f_{j+1}\equiv1+g_{2j+1}\pmod2 ,$$

where $g_x$ is written for the cell $X_x$. The left congruence for $j+1$ and the right one for $j$ give $\alpha_{j+1}-\alpha_j\equiv g_{2j+2}-g_{2j+1}$. By (B2) this is 0. The number of cells that are third at $j$ is $2c-2-\alpha_j$. So its parity does not depend on $j$. ∎

*Example.* Let $c=6$ with the cliques $`\lbrace X_0,X_4,X_8\rbrace`$ and $`\lbrace X_{11},X_3,X_7\rbrace`$. The midpoints are $2,6,10$ and $1,5,9$ modulo 12, that is $2,0,4,1,5,3$ modulo 6. So (M) and (B2) hold, and (1) reads $d\lt\frac12-\frac{18}{48}=\frac18$. This gives Theorem B for $d\lt\frac18$ without any computer.

## 10. Large cliques and $d\lt\frac14$

Let $C\ge3$ be odd and $c=2C$.

**Lemma 9.** Let $R_1,\dots,R_h$ be subsets of $\mathbb Z_C$ with at least two elements each. Suppose that the sums $a+b$ of two different elements of $R_i$, for all $i$ and all unordered pairs, run through $\mathbb Z_C$ exactly once. Take as cliques the sets

$$Q_i=\lbrace X_{4a}:a\in R_i\rbrace,\qquad Q_i^-=\lbrace X_{4a-1}:a\in R_i\rbrace .$$

Then (M) and (B2) hold.

*Proof.* The numbers $4a$ and $4a-1$ are well defined modulo $2c=4C$. If $\mu$ is a midpoint of a hole $`\lbrace X_x,X_{x'}\rbrace`$, then $2\mu\equiv x+x'$ modulo $4C$, so $\mu$ modulo $2C$ is determined by this. For $x=4a$, $x'=4b$ we get $\mu\equiv2(a+b)$ modulo $2C$, and for $x=4a-1$, $x'=4b-1$ we get $\mu\equiv2(a+b)-1$. So the holes of the cliques $Q_i$ have each even residue modulo $c$ exactly once as midpoint, and the holes of the other cliques each odd residue. This is (M). For (B2) consider $X_{2i-1}$ and $X_{2i}$. If $2i$ is divisible by 4, say $2i=4a$, then $X_{2i}$ is in the clique $\lbrace X_{4a}:a\in R\rbrace$ of one of the given sets $R$ if and only if $a\in R$, and the same holds for $X_{2i-1}$ and the clique $\lbrace X_{4a-1}:a\in R\rbrace$ of the same size. No other cliques contain one of the two cells. Otherwise neither cell is in a clique. ∎

**Quoted theorem** (quoted, not proved here; due to N. Pippenger, see N. Pippenger and J. Spencer, Asymptotic behavior of the chromatic index for hypergraphs, J. Combin. Theory Ser. A 51 (1989), 24–42; an earlier version with stronger conditions is P. Frankl and V. Rödl, Near perfect coverings in graphs and hypergraphs, European J. Combin. 6 (1985), 317–326; textbook: N. Alon and J. Spencer, The Probabilistic Method, Section 4.7). *For every integer $r\ge2$ and every $\xi\gt0$ there are $D_1$ and $\gamma\gt0$ with the following property. Let $\mathcal H$ be a finite hypergraph whose edges have $r$ elements each, such that every vertex lies in exactly $D$ edges, where $D\ge D_1$, and any two different vertices lie together in at most $\gamma D$ edges. Then there are pairwise disjoint edges of $\mathcal H$ that cover all but at most $\xi|V|$ vertices, where $V$ is the vertex set.*

**Lemma 10.** Let $m\ge3$ be an integer and $\xi\gt0$. For every sufficiently large prime $C$ there are sets $R_i$ as in Lemma 9 such that the cliques of Lemma 9 satisfy

$$\sum_Q|Q|^2\le c\left(\frac{2m}{m-1}+4\xi\right).$$

*Proof.* Let $r=\frac{m(m-1)}2$. For a set $R\subset\mathbb Z_C$ with $m$ elements let $\Sigma(R)$ be the set of the sums $a+b$ of two different elements of $R$. We call $R$ *good* if the $r$ sums are different. Let $D_1$ and $\gamma$ be the numbers of the quoted theorem for $r$ and $\xi$, and let $h$ be an integer with $h\ge\frac1\gamma$ and $rh\ge D_1$.

*Choice of $h$ sets.* For large $C$ there are good sets $T_1,\dots,T_h$ such that no nonzero residue is a difference of two elements of $\Sigma(T_i)$ and also of two elements of $\Sigma(T_j)$ with $i\ne j$. To see this, suppose that some of them are found, and let $\mathcal F$ be the set that consists of 0 and all differences of two elements of one of the sets $\Sigma(T_i)$ found so far. It has at most $hr^2+1$ elements. Consider all sequences $(a_1,\dots,a_m)$ in $\mathbb Z_C$. Those with $a_i=a_j$ for some $i\ne j$ number at most $m^2C^{m-1}$. For two different pairs of indices and an element $f$ of $\mathcal F$ the equation $a_i+a_j-a_{i'}-a_{j'}=f$ has $C^{m-1}$ solutions, because some index occurs in only one of the two pairs. So for at most $(m^2+r^2(hr^2+1))C^{m-1}$ sequences two elements are equal or two of the $r$ sums have a difference in $\mathcal F$. For large $C$ this is less than $C^m$, and any other sequence gives the next set.

*The hypergraph.* Let $\mathcal H$ have the vertex set $\mathbb Z_C$ and the edges $\Sigma(T_i)+2t$ with $1\le i\le h$ and $t\in\mathbb Z_C$. Here $\Sigma(T_i)+2t=\Sigma(T_i+t)$, so every edge is $\Sigma(R)$ for a good set $R$. Let $C\gt r$. Then these $hC$ edges are different: two edges with different $i$ have no common nonzero difference, and if $\Sigma(T_i)+2t=\Sigma(T_i)+2t'$, then adding up the elements gives $2r(t-t')=0$ and $t=t'$, as $C$ is an odd prime. A vertex $s$ lies in $\Sigma(T_i)+2t$ if $s-2t$ is one of the $r$ elements of $\Sigma(T_i)$. So every vertex lies in exactly $D=rh\ge D_1$ edges. Let two different vertices $s$, $s'$ lie in $\Sigma(T_i)+2t$. Then $s-s'$ is the difference of the elements $s-2t$ and $s'-2t$ of $\Sigma(T_i)$. This determines $i$, and there are at most $r$ possibilities for $s-2t$, hence for $t$. So two vertices lie together in at most $r=\frac Dh\le\gamma D$ edges.

By the quoted theorem there are disjoint edges $\Sigma(R_1),\dots,\Sigma(R_g)$, with good sets $R_i$, that cover all but at most $\xi C$ elements of $\mathbb Z_C$. So $g\le\frac Cr$. For each of the remaining elements $s$ choose an $a$ with $2a\ne s$ and take the set $`\lbrace a,s-a\rbrace`$ as a further $R_i$. Now every element of $\mathbb Z_C$ is a sum exactly once. Since each $R_i$ gives two cliques of its size,

$$\sum_Q|Q|^2\le2\left(\frac Cr\cdot m^2+\xi C\cdot4\right)=c\left(\frac{2m}{m-1}+4\xi\right).$$

This is the claim. ∎

*Proof of Theorem B.* Let $0\lt d\lt\frac14$ be rational. The number $\frac12-\frac18\left(\frac{2m}{m-1}+4\xi\right)=\frac14-\frac1{4(m-1)}-\frac\xi2$ tends to $\frac14$ for $m\to\infty$ and $\xi\to0$. Choose $m$ and $\xi$ such that it is greater than $d$, then a prime $C\ge3$ by Lemma 10, and put $c=2C$. By Lemmas 8, 9 and 10 the table of Section 9 has the properties (B1) to (B4), and (1) holds. The Proposition gives the decks. ∎

Theorem A follows from Theorem B by Section 1: for $d\lt\frac14$ take a rational number $d'$ with $\max(d,0)\lt d'\lt\frac14$.

## 11. The Corollary

Let $d\lt\frac14$. By Theorem A, $\liminf_nR_k(C_{2n})/n\ge2k-2+d$ for all $k\ge k_0(d)$. By Theorem 2 of the page [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md), $\limsup_nR_k(C_{2n})/n\le2k-\frac74+\frac{7.5}k$ for $k\ge24$. So for all large $k$ both differences in the Corollary lie between $-2+d$ and $-\frac74+\frac{7.5}k$. As $d$ can be taken arbitrarily close to $\frac14$, both tend to $-\frac74$.

For paths, $\liminf_mR_k(P_m)/m\ge k-1+\frac d2$ by Theorem A. A path on $m$ vertices is contained in the cycle of length $2\lceil\frac m2\rceil$, so $R_k(P_m)\le R_k(C_{2\lceil m/2\rceil})$ and $\limsup_mR_k(P_m)/m\le k-\frac78+\frac{3.75}k$. ∎

The upper bound below $2k-\frac74$ for $k\ge20$ stated by Qiao, Lu and Ying would serve equally well. The page that we use has not been read by a human expert either.

## 12. The program

Run `python3 code/cycles_many_colours.py`. It needs only the standard library, calculates with integers and fractions and takes less than a minute. It prints one line for each of the following checks and ends with `ALL CHECKS HOLD`, or stops with `FAILED` and exit status 1.

1. The table printed in Section 2: the shape of the rows, (B1) for all 630 pairs, (B2), (B3), (B4), and the bound $\frac16$ in (1). *This is the check that the proof for $d\lt\frac16$ uses.*
2. The rule of Section 9 for eight families of cliques with $c=6,10,14,18,30,54,126,262$, including the example in Section 9. The largest has cliques of up to 9 cells and allows $d=\frac15$.
3. The numbers of Section 4.2 as exact fractions for five pairs of a table and a number $d$, among them $c=12$ with $d=\frac4{25}$ and $c=262$ with $d=\frac15$: no negative weights, free lines completely filled, the formula for the sum in Lemma 3 (ii), and (8).
4. Two blocks written out label by label for small $N$ (the full free lines of one main colour are taken together): all loads, all pairs of main cards, and the weight of the fillers that each main card does not meet, compared with the number of its free colours (Lemma 3 (i)).
5. Random examples for Lemma 4 and for Step 1 of Lemma 7.
6. More than 2000 damaged inputs, among them every change of a single letter in the table. All must be rejected.

Items 2 to 5 are tests. The proof does not depend on them, because the statements are proved above in general. Apart from the random examples in item 5, Sections 1, 5, 6, 7, 8 are not checked by the program, and neither are Lemma 10 and the quoted theorem. In particular the program does not construct a complete deck.
