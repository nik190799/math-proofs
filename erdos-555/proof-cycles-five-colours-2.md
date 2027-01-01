# Long even cycles in five colours: the factor 8.1

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

Worked out with the help of an AI assistant. No human expert has read this proof.

## 1. Result

$R_k(C_{2n})$ is the least $N$ such that every colouring of the edges of the complete graph $K_N$ with $k$ colours contains a cycle $C_{2n}$ with $2n$ edges, all of one colour.

**Theorem 1.** $R_5(C_{2n})\le 8.1n+o(n)$ as $n\to\infty$.

The proof is partly by hand and partly by computer. The computer part is a finite search tree. Every end of a branch comes with a certificate in integers. Two programs that were written separately check the whole tree, and they use integers only.

**What was known.**

- *Lower bound.* $R_5(C_{2n})\ge 8(n-1)+2$ (Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22, 2006). So the factor 8.1 cannot be replaced by a number below 8.
- *Upper bound.* $R_5(C_{2n})\le 9n+o(n)$ (C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128; for $k$ colours their factor is $2k-1$). The page [proof-cycles-five-colours.md](proof-cycles-five-colours.md) has the factor $(68+\sqrt{6730})/18\lt 8.3354$, with a proof that is by hand except for the four-colour value. The page [proof-cycles-five-or-more-colours-2.md](proof-cycles-five-or-more-colours-2.md) treats every $k\ge 5$ by hand; for $k=5$ it gives $8.5$. The page [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md) improves this by hand to $8.48$. Apart from our own pages we have not found a factor below 9 for five colours, but we may have missed one.
- *Expected value.* It is conjectured that $R_k(P_m)=(k-1)m+o(m)$ for paths with $m$ points and every $k\ge 3$ (stated in arXiv 2611.15376, Section 5). (Added on 1 January 2027: this is false for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).) For even cycles the same constructions suggest $R_5(C_{2n})=8n+o(n)$.
- *Four colours.* $R_4(C_{2n})=6n+o(n)$, see [proof-cycles-four-colours.md](proof-cycles-four-colours.md), called [Q] below. That page also names an earlier text of other authors that states the same value.

**What is not claimed.** We do not prove the factor 8, and we do not know whether $R_5(C_{2n})/n$ tends to 8. Theorem 1 gives no explicit $n$, because the reduction in Section 2 uses the regularity lemma.

**What is used from other pages.** Two statements, and nothing else:

- (A) Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), the step from cycles to systems, see Section 2.
- (B) Four values for fewer colours from [Q]: $M(1)\le 2$, $M(2)\le 3$, $M(3)\le 4$ and $M(4)\le 6$, see Section 2. The last two are proved there with a computer search and certificates of their own.

## 2. From cycles to weighted types

**Systems.** A *fractional cover* of a graph gives every point a number $\ge 0$ such that the two numbers at every edge add up to at least 1. Let $\nu^{\ast}$ be the least possible sum. It is well known that a cover with the sum $\nu^{\ast}$ can be chosen with values in $\lbrace 0,\tfrac12,1\rbrace$. Let $\nu\ge 1$ be real. A *5-system of capacity* $\nu$ is a finite set in which every pair of different points has exactly one of five colours, such that $\nu^{\ast}(K)\le\nu$ for every component $K$ of the graph of the pairs of one colour.

**Types.** Let $s\ge 1$ be the number of colours. A *type* $x$ gives every colour $c$ a *label* and a *value* $x_c\in\lbrace 0,\tfrac12,1\rbrace$. A value 1 is called a *hub* of $x$, a value 1/2 a *half*, a value 0 a *zero*. Labels of different colours have nothing to do with each other. Two types $x,y$ are *compatible through* $c$ if they have the same label in $c$ and $x_c+y_c\ge 1$. They are *compatible* if this holds for some $c$. A finite set $P$ of types is *legal* if any two different types of $P$ are compatible, and every type of $P$ is compatible with itself, that is, it has a value $\ge\tfrac12$.

Let $w$ give every type of a legal set $P$ a weight $w_x\ge 0$. The *load* of a label of colour $c$ is the sum of $w_x x_c$ over the types $x$ with this label. We always require that all loads are at most 1. The *value* of $(P,w)$ is $T=\sum_x w_x$. Let $M(s)$ be the supremum of $T$ over all legal sets for $s$ colours and all such weights. This is the definition of [Q], Section 2.

**Theorem 2.** $M(5)\le \tfrac{81}{10}=8.1$.

*Theorem 2 implies Theorem 1.* First we show that every 5-system of capacity $\nu$ has at most $M(5)\nu+1$ points. Give every component of every colour a cover with values in $\lbrace 0,\tfrac12,1\rbrace$ and a sum $\le\nu$. The type of a point has in colour $c$ the component of the point as label and its number in the cover as value. If two different points have a pair of colour $c$, they lie in one component of colour $c$, and their two numbers add up to at least 1. So their types are compatible, and if the two types are equal, this type is compatible with itself. Two points with only zeros would not be compatible, so there is at most one such point. Remove it. The types that are left form a legal set. Give every type as weight the number of its points, divided by $\nu$. Every load is at most 1. The value is the number of the points that are left, divided by $\nu$, and it is at most $M(5)$.

Statement (A), for $s=5$ even colours and no odd colour ($r=0$), says: let $\beta\ge 1$, and suppose that for every $\varepsilon'\gt 0$ there is a $\nu_0$ such that every 5-system of capacity $\nu\ge\nu_0$ has at most $(\beta+\varepsilon')\nu$ points. Then for every $\varepsilon\gt 0$ we have $R_5(C_{2n})\le(\beta+\varepsilon)n$ for all large $n$. By Theorem 2 the condition holds for $\beta=8.1$ with $\nu_0=\max(1,1/\varepsilon')$. ∎

The proof of (A) uses the regularity lemma and connected matchings, a method of T. Łuczak.

The rest of this page proves Theorem 2. From now on there are five colours.

## 3. A smallest counterexample

Put $B=8.1$ and suppose that $M(5)\gt B$. Among all legal sets $P$ that have weights with all loads $\le 1$ and a value greater than $B$, choose one such that

(number of types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. The hubs and halves of all types are counted. A smallest one exists, because this order is a well-order. We call such a $P$ *minimal*.

These four numbers depend on $P$ only, and not on the weights. So we may choose the weights: the possible $w$ form a bounded polytope, since every type has a value $\ge\tfrac12$, and we let $w$ be a vertex of it at which $T$ is greatest. Then $T\gt B$. All weights are positive, because a type of weight 0 could be left out. In this section $P$ is minimal and $w$ is such a vertex.

For a label let $H$, $Q$ and $I$ be the total weights of the types that have there a hub, a half or a zero. So

(1) $2H+Q\le 2$, and hence $H\le 1$ and $H+Q\le 2-H$.

If we change types, two of them can become equal. Then we *join* them, that is, we keep one and add the weights. This does not change any load.

**Lemma 1.** If a label has a hub, then $H+Q+I\gt 2$, and so $I\gt H$. For every label, $H\le I$.

*Proof.* Change all values at this label to 1/2. All types with this label are now compatible through its colour, and with themselves. So the set stays legal, and it has fewer types or fewer hubs. Its value is still $T\gt B$. As $P$ is minimal, some load is now greater than 1. Only this label has changed, so $(H+Q+I)/2\gt 1$. Subtract $2H+Q\le 2$ to get $I\gt H$. If the label has no hub, then $H=0\le I$. ∎

**Lemma 2.** Two labels in use of the same colour have loads with a sum greater than 1.

*Proof.* Otherwise make them one label. Compatible types stay compatible, all loads are at most 1, and there are fewer types, or as many types, hubs and halves and fewer labels. This contradicts the choice of $P$. ∎

**Lemma 3 (witnesses).** Let $x$ be in $P$ and $x_c\gt 0$. If $x_c=\tfrac12$, suppose that $x$ has another positive value. Then $P$ contains a type $y\ne x$ with the same label in $c$ and with $y_c=1-x_c$, such that $x$ and $y$ are compatible through no colour other than $c$.

*Proof.* Lower $x_c$ by 1/2. No load grows, and $x$ still has a value $\ge\tfrac12$. If the new type is in $P$ already, join the two. The set is then legal and has fewer types, a contradiction. Otherwise there are fewer hubs, or as many hubs and fewer halves. As $P$ is minimal, the new set is not legal. So some $y\ne x$ in $P$ was compatible with $x$ and is not any more. It was compatible with $x$ through $c$ only, and $x_c+y_c=1$. ∎

**Lemma 4 (exchange).** There are no real numbers $\mu_x$ ($x\in P$), not all 0, with $\sum_x\mu_x=0$, such that for every label of every colour $c$ the sum of $\mu_x x_c$ over the types $x$ with this label is at most 0.

*Proof.* Otherwise replace the weights $w_x$ by $w_x+z\mu_x$ with $z\gt 0$. The value stays $T$, and no load grows. Some $\mu_x$ is negative. Take the first $z$ at which a weight becomes 0, and leave out the types of weight 0. The rest is legal and has fewer types, a contradiction. ∎

We say that $x$ *dominates* $y$ if in every colour $c$ with $y_c\gt 0$ the two types have the same label and $x_c\ge y_c$. Lemma 4 with $\mu_x=-1$, $\mu_y=1$ says: *no type of* $P$ *dominates another type of* $P$. In particular, two different types of $P$ do not differ only in the labels of their zeros.

For $x$ in $P$ let $a_c(x)$ be the total weight of the types of $P$, with $x$ itself, that are compatible with $x$ through $c$. At the label of $x$ this is $H+Q+I$, $H+Q$ or $H$, if $x_c$ is 1, 1/2 or 0. Every type of $P$ is compatible with $x$ through at least one colour. So

(2) $\sum_c a_c(x)\ge T$.

**Lemma 5.** A type of $P$ without a hub has at most one zero.

*Proof.* By (1), $a_c(x)\le 2$ at a half and $a_c(x)=H\le 1$ at a zero. If $x$ has no hub and $z$ zeros, (2) gives $8.1\lt T\le 2(5-z)+z=10-z$. So $z\lt 1.9$. ∎

**Lemma 6.** Let $C$ be a set of $d$ colours, $1\le d\le 4$. The types of $P$ that are zeros in all colours of $C$ have a total weight of at most $M(5-d)$. By (B) this is at most 6, 4, 3, 2 for $d=1,2,3,4$.

*Proof.* Two different types of this kind are compatible through a colour outside $C$, and each of them has a value $\ge\tfrac12$ outside $C$. Restrict them to the other $5-d$ colours, and join types that become equal. (Two types that become equal have a common value $\ge\tfrac12$ there, so the joined type is compatible with itself.) This is a legal set for $5-d$ colours, and the loads are at most 1. ∎

**Lemma 7.** Suppose that every type of $P$ without a hub has only halves, and that $P$ has a hub. Then $P$ contains a type $x$ with exactly one hub and at least one zero such that

(3) $\sum_{\text{hubs of }x}(2+I-2H)\le\sum_{\text{zeros of }x}(2-H)$,

where $H$ and $I$ belong to the label of $x$ in the colour in question.

*Proof.* For a type $x$ and a colour $c$ let $r_c(x)$ be $2H-I-2$ if $x$ has a hub in $c$, 0 if it has a half, and $2-H$ if it has a zero. Let $g(x)=\sum_c r_c(x)$. Then (3) says $g(x)\ge 0$.

For one label the sum of $w_x r_c(x)$ over the types $x$ with this label is $H(2H-I-2)+I(2-H)=2(1-H)(I-H)\ge 0$ by (1) and Lemma 1. So $\sum_x w_x g(x)\ge 0$. Types without a hub have only halves, and so $g=0$ for them. So there is a type $x$ with a hub and $g(x)\ge 0$. (Otherwise the sum would be negative.) At a hub $r_c(x)=-2(1-H)-I\lt 0$, since $I\gt H\ge 0$. So $x$ has a zero.

At a hub, $2-a_c(x)=2-H-Q-I=r_c(x)+1+(1-H)+(2-2H-Q)\ge r_c(x)+1$. At a half, $2-a_c(x)=2-H-Q\ge 0$. At a zero, $2-a_c(x)=r_c(x)$. Add this up over the five colours and use (2): $10-T\ge g(x)+b\ge b$, where $b$ is the number of hubs of $x$. So $b\lt 1.9$, and $b=1$ since $x$ has a hub. ∎

The next two lemmas do not need that $P$ is minimal. They hold for every legal set $P$ with weights such that all loads are at most 1 and the value $T$ is as large as stated.

**Lemma 8 (pair rule).** Let $x\ne y$ be types of $P$ whose labels in the colour $c$ are different, and suppose that $x$ and $y$ have no hub in the other four colours. For $d\ne c$ let $\kappa_d(x)$ be 1 if $x_d=0$ and 2 if $x_d=\tfrac12$, and let $\kappa_d(y)$ be defined in the same way. Let $\kappa_d=\max(\kappa_d(x),\kappa_d(y))$ if $x$ and $y$ have the same label in $d$, and $\kappa_d=\kappa_d(x)+\kappa_d(y)$ if not. Then $T\le\sum_{d\ne c}\kappa_d$.

*Proof.* In every colour $d\ne c$ give the number $\kappa_d(x)$ to the label of $x$ and $\kappa_d(y)$ to the label of $y$, and the greater one of the two if this is the same label. All other labels, and all labels of the colour $c$, get the number 0. The sum of all these numbers is $\sum_{d\ne c}\kappa_d$.

Let $z$ be a type of $P$. It has only one label in $c$, so this is not the label of $x$, or it is not the label of $y$. Say it is not the label of $x$; the other case is the same with $y$ in place of $x$. Then $z\ne x$. Both are in $P$, so they are compatible through some colour $d$, and $d\ne c$. So $z$ has in $d$ the label of $x$, and $z_d\ge 1-x_d$. If $x_d=0$, then $z_d=1$, and the label has a number $\ge 1$. If $x_d=\tfrac12$, then $z_d\ge\tfrac12$, and the label has a number $\ge 2$. In both cases the number of this label times $z_d$ is at least 1.

Now multiply the load of every label by its number and add. The sum is at least $\sum_zw_z=T$, because every type contributes at least $w_z$. It is at most the sum of the numbers, because all loads are at most 1. ∎

So if $T\gt B$, a pair with $\sum_{d\ne c}\kappa_d\le B$ cannot be in $P$. The sum is an integer from 4 to 16. For $B=8.1$ this means that the pairs with a sum of at most 8 are excluded.

**Lemma 9.** Suppose that $T\gt 8$, and let $c$ be a colour. The types of $P$ that have a hub in $c$, no other hub, and at most one half have a total weight of at most 1.

*Proof.* Let $x\ne y$ be two such types, and suppose that their labels in $c$ are different. They are compatible through a colour $d\ne c$. They have no hub there, so both have a half in $d$, at the same label. All their values in the three remaining colours are 0. So $\kappa_d=2$, and the three other numbers are at most $1+1=2$. By Lemma 8, $T\le 2+3\cdot 2=8$, a contradiction. So all these types have the same label in $c$, and there each of them has a hub. Their total weight is at most the load of this label. ∎

Lemma 9 can be used here because $T\gt B=8.1$. Our proof does not work for a claim below 8.

## 4. The quadratic inequality

For $x$ in $P$ let $p_x$ be the number of hubs and $h_x$ the number of halves, so $p_x+h_x\ge 1$. For $x,y$ in $P$ let $m(x,y)$ be the number of colours through which they are compatible. So $m(x,y)\ge 1$, and $m(x,x)=p_x+h_x$. We use the numbers

```math
\alpha_0=0,\quad \alpha_1=1,\quad \alpha_2=\tfrac{1448}{1024},\quad \alpha_3=\tfrac{1773}{1024},\quad \alpha_4=2 .
```

They satisfy $\alpha_n^2\le n$, because $1448^2=2096704\le 2\cdot 1024^2=2097152$ and $1773^2=3143529\le 3\cdot 1024^2=3145728$. We write $\alpha(x)=\alpha_n$ for $n=p_x+h_x-1$.

A *class* is a set $C\subseteq P$, possibly empty, such that $m(x,y)-1\ge\alpha(x)\alpha(y)$ for any two different $x,y\in C$.

**Lemma 10.** Let $P$ be minimal and $w$ as in Section 3. Let $C_1,\dots,C_r$ be disjoint classes, let $G$ be a set of labels, and let $t$, $\ell\ge 0$ and $U_1,\dots,U_r$ be real numbers. Then

```math
\text{(V)}\qquad \sum_{x\in P} w_x\Bigl[2t-10+p_x+g_x-\ell^2\bigl(p_x+\tfrac12h_x\bigr)+e_x\Bigr]\ \le\ t^2+\sum_{i=1}^r k_i ,
```

where

- $g_x$ is the sum over the colours $c$ in which the label of $x$ is in $G$, with the term $2$ if $x_c=0$, the term $-12$ if $x_c=1$, and the term 0 if $x_c=\tfrac12$;
- $e_x=2\alpha(x)U_i$ for $x\in C_i$; for $x$ in no class, $e_x=2\alpha(x)\ell$ if $\alpha(x)\gt 0$, and $e_x=\ell^2$ if $\alpha(x)=0$;
- $k_i=U_i^2-\ell^2$ if $C_i$ is not empty, and $k_i=\max(0,U_i^2-\ell^2)$ if $C_i$ is empty.

(V) also holds with $k_i=\max(0,U_i^2-\ell^2)$ for a class that is not empty, because this makes the right side larger or leaves it.

*Proof.* *Step 1: counting pairs.* Consider the ordered pairs $(x,y)$, where $x=y$ is allowed, that are compatible at a given label. Their weights $w_xw_y$ add up to $H^2+2HQ+2HI+Q^2=2(H+Q+I)-D$, where

```math
D=H+H(1-H)+2I(1-H)+2Q\bigl(1-H-\tfrac12Q\bigr).
```

(Multiply out: $D=2H-H^2+2I-2HI+2Q-2HQ-Q^2$.) All four terms are $\ge 0$ by (1). Every type has one label in each of the five colours, so the sum of $H+Q+I$ over all labels is $5T$. So

(4) $\sum_{x,y}m(x,y)w_xw_y=10T-\sum D$,

where the first sum is over all ordered pairs and the second one over all labels.

*Step 2: a lower bound for the sum of* $D$. We have $D\ge H$ at every label. By Lemma 6 with $d=1$ we have $I\le 6$, and so $D\ge H+2I(1-H)\ge H+2I-12H$. Use this at the labels in $G$, and $D\ge H$ at the others. This gives $\sum D\ge\sum_x w_x(p_x+g_x)$.

*Step 3: the classes.* Regard every type that is in no class as a class of its own. For a class $C$ let $S_C=\sum_{x\in C}\alpha(x)w_x$. For $x\ne y$ in $C$ we have $m(x,y)-1\ge\alpha(x)\alpha(y)$, and for $x=y$ we have $m(x,x)-1=p_x+h_x-1\ge\alpha(x)^2$. For $x,y$ in different classes $m(x,y)-1\ge 0$. So the left side of (4) is at least $T^2+\sum_C S_C^2$. With Step 2,

(5) $T^2+\sum_C S_C^2+\sum_x w_x(p_x+g_x-10)\le 0$.

*Step 4: the vertex.* As $w$ is a vertex and no weight is 0, the labels with load exactly 1 determine $w$. So $P$ has at most as many types as there are labels with load 1, and this number is at most the sum of all loads, $\sum_x w_x(p_x+\tfrac12h_x)$. Multiply by $\ell^2$:

(6) $\ell^2\cdot|P|-\ell^2\sum_x w_x(p_x+\tfrac12h_x)\le 0$.

*Step 5: squares.* Add (5) and (6), and give each type of $P$ one term $\ell^2$ from $\ell^2|P|$.

- For a class $C_i$ with $n_i\ge 1$ types, $S_{C_i}^2+\ell^2n_i\ge 2U_iS_{C_i}-U_i^2+\ell^2=2U_iS_{C_i}-k_i$. If $C_i$ is empty, then $0\ge -k_i$.
- For a type $x$ in no class with $\alpha(x)\gt 0$ we have $\alpha(x)^2w_x^2+\ell^2\ge 2\alpha(x)\ell w_x$.
- For a type $x$ in no class with $\alpha(x)=0$ we have $p_x+h_x=1$. By Lemma 5 the only positive value of $x$ is a hub. So $w_x\le 1$, and $\ell^2\ge\ell^2w_x$.
- $T^2\ge 2tT-t^2$.

The sum of these inequalities is (V). ∎

## 5. The search

### 5.1 The roots

The *profile* of a type is the list of its five values, with h for 1/2. The order does not matter here, because all five colours play the same role. For example, 1h000 stands for one hub, one half and three zeros. We show the following six statements.

| root | statement: there is no minimal $P$ such that | kind |
|---|---|---|
| hhhh0 | $P$ has a type hhhh0 | N |
| 10000 | $P$ has a type 10000, and none with the profile hhhh0 | H |
| 1h000 | $P$ has a type 1h000, and none with the profiles hhhh0, 10000 | H |
| 1hh00 | $P$ has a type 1hh00, and none with the profiles hhhh0, 10000, 1h000 | H |
| 1hhh0 | $P$ has a type 1hhh0 for which (3) holds, and none with the profiles hhhh0, 10000, 1h000, 1hh00 | O |
| hhhhh | all types of $P$ have the profile hhhhh | A |

**Lemma 11 (the list is complete).** If the six statements hold, then there is no minimal $P$, and so $M(5)\le 8.1$.

*Proof.* Suppose that $P$ is minimal. By the first four statements, taken one after the other, $P$ has no type of the profiles hhhh0, 10000, 1h000 and 1hh00. By Lemma 5 a type without a hub has the profile hhhhh or hhhh0. So every type without a hub has only halves. If $P$ had a hub, Lemma 7 would give a type with exactly one hub, at least one zero, and (3). Its profile is 10000, 1h000, 1hh00 or 1hhh0. The first three do not occur, and the last one contradicts the fifth statement. So $P$ has no hub, and all its types have the profile hhhhh. This contradicts the sixth statement. ∎

The inequality (3) is used only for 1hhh0. If it were used for an earlier root, the profile of this root could not be excluded afterwards.

### 5.2 Nodes

Each statement is shown by a tree. At a node of the tree there is a list $F$ of types that are assumed to be in $P$. The first type in $F$ is the *root*, with the values in the order in which its profile is written. All labels of the types in $F$ have *names*. In each colour the names are a, b, c, ... in the order in which they were given, and different names stand for different labels. A *pattern* gives every colour a value and either a name or the sign `*`, which stands for some label without a name. So every type of $P$ has exactly one pattern at the node. A pattern can stand for several types of $P$ only if it has the sign `*` somewhere.

Along the branch some patterns have been worked out before. Let $D$ be the set of these patterns, see 5.3. We say that $P$ *belongs to the node* if $P$ is minimal, satisfies the assumptions on its profiles, contains $F$ (and (3) holds for the root, if the kind is O), and has no type whose pattern is in $D$. (A pattern that was put into $D$ at a node above is read with the names of that node.) The node is *closed* if we have shown that no $P$ belongs to it.

The node has a list $A$ of patterns with the following property:

(7) if $P$ belongs to the node, then the pattern of every type of $P$ is in $A$.

At the root node the five labels of the root have the name a. $A$ consists of all patterns that have a positive value, are compatible with the root through a label with a name, do not have an excluded profile, do not have two or more zeros without a hub (Lemma 5), and are not separate from the root (see the pair rule in 5.4). For the root hhhhh only patterns with five halves are taken. Then (7) holds.

### 5.3 Branching and symmetry

Take a pattern $y$ in $A$ that is not a type of $F$. (Both checking programs refuse a branch on a type of $F$. The list $F$ would then hold the same type twice, and the exchange rule in 5.4 would be wrong.) In the *branch* of $y$ we suppose that $P$ contains a type of the pattern $y$. This type joins $F$, and its labels without a name get the next names. The patterns in $A$ are refined: in every colour with a new name, a pattern with the sign `*` is replaced by two patterns, one with the new name and one with `*`, where `*` now means a label that still has no name. Of the refined patterns only those are kept that are compatible with the new type through a label with a name, and that are not separate from it (see the pair rule in 5.4). This is right, because all labels of the new type have names, every type of $P$ is compatible with it, and Lemma 8 holds. So (7) holds at the new node.

When this branch is closed, $y$ is put into $D$ and deleted from $A$, together with its images under the symmetries of $F$. A *symmetry of* $F$ is a permutation of the five colours together with a one-to-one map of the names of each colour onto the names of its image, such that every type of $F$ is mapped to itself. It maps `*` to `*`.

*Why the images may be deleted.* We need that $D$ is a union of orbits of the group $\Gamma$ of the symmetries of $F$ at every time. The set that is added at this node is one orbit of $\Gamma$. The sets that were added at the nodes above are unions of orbits of the groups there. These groups are larger, in the following sense: a symmetry of $F$ gives a symmetry of each shorter list, because it fixes the types of the shorter list, and so it maps the names used there to names used there. So all these sets are mapped to themselves by $\Gamma$.

Now suppose that $P$ belongs to the node with the old set $D$, and that $P$ contains a type of the pattern $\sigma(y)$, where $\sigma\in\Gamma$. Extend $\sigma$ to the labels without a name in any one-to-one way, and let $P'$ be the image of $P$ under the inverse of $\sigma$. Then $P'$ is minimal and contains $F$. The excluded profiles do not depend on the order of the colours. If the kind is O, then (3) holds for the root in $P'$, because $\sigma$ fixes the root. $P'$ has no type with a pattern in $D$, because $D$ is mapped to itself. So $P'$ belongs to the node, and it contains a type of the pattern $y$. But the branch of $y$ was closed, a contradiction.

The other deletions, by the rules in 5.4 to 5.6, need not be symmetric. They are consequences of the assumption that $P$ belongs to the node. So they hold for $P'$ as well as for $P$, and only the set $D$ has to be a union of orbits. For the same reason the images of $y$ may be deleted if $y$ is not in $A$ any more when its branch is due: then no $P$ that belongs to the node has a type of the pattern $y$.

### 5.4 Three rules that delete patterns

A type of $F$ has only labels with names, so it is itself a pattern, and by (7) it is in $A$ if some $P$ belongs to the node. So *a node is closed if a type of* $F$ *is deleted from* $A$ *by one of the rules.*

**Pair rule.** We call two patterns $u$ and $v$ *separate* if there is a colour $c$ such that

- their labels in $c$ are certainly different, that is, two different names, or a name and `*`;
- $u$ and $v$ have no hub in the other four colours;
- $\sum_{d\ne c}\kappa_d\le B$, with $\kappa_d$ as in Lemma 8, where the maximum is taken only if $u$ and $v$ have the same *name* in $d$, and the sum of the two numbers in all other cases.

Two labels `*` can be equal or different. So they do not count as different in $c$. In $d$ we take the sum, which is not smaller than the maximum. So Lemma 8 says: *two different types of* $P$ *do not have separate patterns.* A pattern is not separate from itself. The rule is used at five places: for the list of the root node, for the list of a new node, for witnesses, for the sets $K_i$ of a row V, and for clauses. It has no line in the certificates, because the programs always use it.

**Exchange rule.** Let $x_1,\dots,x_f$ be the types of $F$, and let $m_1,\dots,m_f$ be integers with the sum $m\ne 0$. A pattern $u$ in $A$ that is not a type of $F$ is deleted if the numbers $m_1,\dots,m_f$ for $x_1,\dots,x_f$ and $-m$ for $u$ give sums that are at most 0 at all names and also at the labels of $u$ without a name.

*Reason.* A type of $P$ with the pattern $u$ would be different from all types in $F$, and Lemma 4 forbids these numbers. A label of $u$ without a name does not occur in $F$, so nothing else is added there. If $u$ is the type $x_i$ of $F$, then the numbers for $x_i$ are added. If the result is not 0 for all types, it contradicts Lemma 4 again, and the node is closed. (Only the second checking program looks at this last case.)

**Witness rule.** Let $u$ be a pattern in $A$ and $c$ a colour with $u_c\gt 0$, but not a half that is the only positive value of $u$. By Lemma 3 a type of the pattern $u$ needs a witness in $P$. The pattern $z$ of the witness is in $A$, and

- it has the same label (a name or `*`) as $u$ in $c$, and $z_c=1-u_c$;
- in no other colour $u$ and $z$ have the same name and values with a sum $\ge 1$;
- none of the two dominates the other one for certain, that is, with the same name, or with the same label in $c$, wherever the dominated one is positive;
- $u$ and $z$ are not separate.

If $A$ contains no such pattern, $u$ is deleted. This is repeated until nothing changes. (The first checking program uses the third condition only with names. So it deletes less.)

### 5.5 Inequalities

The unknowns are the total weights $w_j\ge 0$ of the types with the pattern $j$, for $j$ in $A$. If $P$ belongs to the node, they satisfy the following inequalities. $H$, $Q$ and $I$ are sums of unknowns.

| name | inequality | reason |
|---|---|---|
| L | $H+\tfrac12Q\le 1$ for a name | the load |
| T | $H+Q+I\ge 2$ for a name at which a type of $F$ has a hub | Lemma 1 |
| Q | $H-I\le 0$ for a name | Lemma 1 |
| U | the same for the sum over all labels of one colour without a name | Lemma 1 |
| R | the loads of two names of one colour add up to at least 1 | Lemma 2 |
| M | for a set $C$ of $d$ colours, $1\le d\le 4$: the patterns that are zeros in all colours of $C$ have a total weight of at most 6, 4, 3, 2 for $d=1,2,3,4$ | Lemma 6 |
| O | the inequality (3) for the root, only for the kind O | Lemma 7 |
| S | for a colour $c$: the patterns with a hub in $c$, no other hub, and at most one half have a total weight of at most 1 | Lemma 9 |
| V | the inequality (V), see below | Lemma 10 |

**The inequality (V) in terms of patterns.** A row V is given by the following data:

- the numbers $u_1,\dots,u_5\ge 1$ of the names that are known to the row in each colour; it knows the first $u_c$ names of colour $c$;
- $t$, $\ell\ge 0$ and $U_1,\dots,U_r\ge 0$, all of them integer multiples of 1/1024;
- for every colour a set of names known to the row, possibly with the sign `*`; these are the *groups*;
- disjoint sets $K_1,\dots,K_r$ of patterns, written with names known to the row or `*`. A pattern in such a set may have the sign `*` only at zeros. For any two different patterns $x,y$ in one set, one of the following is true: there is no colour in which they have the same name and values with a sum $\ge 1$; or one of them dominates the other one (with names); or they are separate; or $m-1\ge\alpha(x)\alpha(y)$, where $m$ is the number of the colours in which they have the same name and values with a sum $\ge 1$.

Such a row may be used at every node, also at one that has other names. The reading rule is: a name that is not known to the row is read as `*`. So every pattern at the node becomes a pattern of the row. If the row knows a name that has not been given at the node, then no type has this name.

*Why this is right.* Let $P$ belong to the node, and let $C_i$ be the set of the types of $P$ whose pattern, read in this way, is in $K_i$. We claim that $C_i$ is a class. Let $x\ne y$ be types in $C_i$.

- They do not have the same pattern. A pattern in $K_i$ has labels without a name only at zeros. So two types with the same pattern would have the same loads at all labels, and each of them would dominate the other one. This contradicts Lemma 4. (So a pattern with a positive value at `*` must not be put into a class: it could stand for several types.)
- Their patterns are different and in one set $K_i$. All their positive values are at names, and a zero at `*` is not compatible with a zero. So $x$ and $y$ are compatible exactly through the $m$ colours counted above. As both are in $P$, we have $m\ge 1$, none of them dominates the other one, and they are not separate. So the last case holds, which is $m(x,y)-1\ge\alpha(x)\alpha(y)$.

Let $G$ consist of the labels whose names are in the groups, and in a colour with `*` in its group also of all labels that have no name known to the row. Now Lemma 10 gives an inequality in which the coefficient of a type depends only on its pattern. Only the numbers $k_i$ depend on the node: we take $k_i=U_i^2-\ell^2$ if the pattern of a type of $F$, read in the way described, is in $K_i$, and $k_i=\max(0,U_i^2-\ell^2)$ otherwise. A pattern with only one positive value, a half, does not occur in $A$ by Lemma 5.

**Closing a node.** Write the inequalities with the sign $\le$, multiply some of them by numbers $\gt 0$ and add. The result is $\sum_jb_jw_j\le r$. A node is closed in each of the following cases.

- All $b_j$, for $j$ in $A$, are at least some $b\gt 0$, and $r\le bB$. Then $bT\le\sum_jb_jw_j\le bB$, in contradiction to $T\gt B$.
- All $b_j$ are $\ge 0$, and $r\lt 0$. This is a contradiction, too.

### 5.6 Clauses

Take a sum $\sum_jb_jw_j\le r$ of inequalities as above that are valid at a node, and let $b\gt 0$ with $r\le bB$. If $P$ belongs to the node, then $P$ contains a type whose pattern $j$ has $b_j\lt b$. Otherwise we get the same contradiction as before. Such a statement is called a *clause*, and the patterns with $b_j\lt b$ are its *members*. A clause that is true at a node is true at all nodes below it, and also at the same node after more patterns have been deleted. Below the node the members are worked out anew: a name that was given after the clause was made is read as `*` in $b_j$.

A clause is used as follows.

- If a type of $F$ is a member, the clause is not used. (The second checking program still uses the last point below in this case. The reason given there covers it.)
- If $A$ contains no member, the node is closed.
- Otherwise a pattern $u$ in $A$ that is not a member is deleted if there is no member $z$ in $A$ such that $u$ and $z$ could be compatible (in some colour they have the same label, a name or `*`, and values with a sum $\ge 1$), none of them dominates the other one (with names), and they are not separate.

*Reason for the last point.* $P$ contains a type of the pattern of some member $z$. A type of the pattern $u$ is a different type of $P$, so all these conditions hold for these two.

Clauses are also the usual way to choose the branches: the program branches on the members of a clause, one after the other. If all of them are closed, the clause has no member left. This choice needs no proof, because at the end of every node the closing step is tested for the whole list $A$.

## 6. The certificates

### 6.1 Result

All six trees close with $B=8.1$. So the six statements of Section 5.1 hold. By Lemma 11 this proves Theorem 2, and so Theorem 1. ∎

| root | nodes | clauses | rows V | pieces |
|---|---|---|---|---|
| hhhh0 | 441,936 | 131,884 | 450,602 | 8,388 |
| 10000 | 587,999 | 214,319 | 267,177 | 8,406 |
| 1h000 | 639,013 | 221,104 | 422,014 | 8,144 |
| 1hh00 | 8,290 | 1,791 | 11,336 | 146 |
| 1hhh0 | 977 | 324 | 1,373 | 7 |
| hhhhh | 276 | 208 | 133 | 1 |
| together | 1,678,491 | 569,630 | 1,152,635 | 25,092 |

The number of nodes does not contain branches that turn out to be excluded already when they are due. The numbers of nodes and clauses are the same in both checking programs.

### 6.2 Format

There is one folder for each root. It holds a file `root.gz` and the *pieces*, which are files with a number as name, like `123.gz`. They are plain text, compressed with gzip. Colours, names and clauses are counted from 0. A pattern is written as five pairs of a label and a value: a letter is a name (a is the first name in its colour, b the second one, and so on), `*` is a label without a name, and 0, h, 1 are the values. Loads, right sides and the claim are written in hundredths.

The first line of `root.gz` is

    H 5 1 100 100 100 100 100 810 root ROOT KIND EXCLUDED...

with 5 colours, one case, the five capacities 1.00, the claim 8.10, the root, its kind and the profiles that are assumed not to occur. The kind is N for a root without a hub, H for a root with a hub, O for the root 1hhh0, where the inequality O may be used, and A for the root hhhhh. The other lines describe the tree, starting with the root node.

| line | meaning |
|---|---|
| `B y` | the branch of the pattern y. The lines of this branch follow, up to the `P`, `X` or `G` that ends its node. After it y and its images are deleted (5.3). If y is not in $A$ any more, the lines of the branch are skipped, and their clauses keep their numbers |
| `E m1 .. mf` | the exchange rule with these numbers for the types of $F$ |
| `W` | the witness rule, repeated until nothing changes |
| `C rows` | a clause. The number $b$ is half of the least integer $m\ge 1$ with $2r\le mB$. The clauses are numbered in their order along the file; a piece goes on with the numbers of the place where it is named |
| `c` | a clause with the rows of the last `P` line before it in the same file. They have to be valid at the present node |
| `N i j ..` | uses the clauses i, j, ... in this order, as in 5.6. A clause that was made in a branch may not be used after this branch is closed |
| `P rows` | closes the node by a sum of inequalities |
| `X` | the last line of a node that was closed earlier, because a type of $F$ was deleted or a clause has no member |
| `G number` | the rest of this node is in the piece with this number |
| `Y id u1 .. u5 t l g1 .. g5 / U y y .. / U y ..` | defines the data of a row V with the number id. The numbers $t$, $\ell$ and $U$ are given in units of 1/1024. The bits of g1, ..., g5 stand for the names in the groups, and the bit 20 for `*`. After each `/` come $U_i$ and the patterns in $K_i$. Such a line can stand between any two lines, and it is valid in this file only |
| `END` | the last line of `root.gz` |

As soon as a type of $F$ is deleted or a clause has no member, the node is closed. The lines of this node that still follow, up to its `P`, `X` or `G`, are then skipped in the same way as the lines of a branch that is not needed.

An entry of rows like `L0,1:3` means: inequality L, colour 0, name 1, multiplier 3. The other forms are `Tc,l`, `Qc,l`, `Uc`, `Rc,l,l'`, `Sc`, `O`, `Mz`, where z is the sum of $2^c$ over the colours c in the set $C$, and `Vid`. For a row V the multiplier is meant in units of $1024^2$. With this all numbers are integers after the coefficients are doubled.

## 7. Checking

    JOBS=4 sh make-five-colours.sh OUTPUT-FOLDER

The script [make-five-colours.sh](make-five-colours.sh) builds the programs, makes all certificates from nothing, and lets both checking programs read all of them. At the end it prints a table and the line `PROVED: all six roots, both checking programs`, and its exit code is 0. It needs a C++ compiler for C++17 (g++), zlib, gzip and Linux. It can be stopped and started again with the same folder: finished pieces are kept. The certificates are not stored here, because they are too large (1.09 GB compressed). The searches take about 15 hours of processor time, and the two checks of all six roots together about 5 hours.

The table in 6.1 belongs to certificates that this script made from an empty folder.

To check certificates that are there already:

    g++ -O2 -std=c++17 -o check code/cycles_five_colours_check.cpp
    g++ -O2 -std=c++17 -o check2 code/cycles_five_colours_check2.cpp -lz
    cd OUTPUT-FOLDER/certificates
    ../../check 4 hhhh0 10000 1h000 1hh00 1hhh0 hhhhh
    ../../check2 4 hhhh0 10000 1h000 1hh00 1hhh0 hhhhh

(Give the right paths to the two programs. The number 4 is the number of processes.) The last line is `PROVED M(5) <= 810/100, ...`, and the exit code is 0, if all is right. Otherwise there is no line `PROVED`, and the exit code is not 0.

**What the checking programs do.** [code/cycles_five_colours_check.cpp](code/cycles_five_colours_check.cpp) and [code/cycles_five_colours_check2.cpp](code/cycles_five_colours_check2.cpp) work with integers only. They build the lists $A$, the refinements, the symmetries and all inequalities from the rules of Section 5. They read from the files only the steps: the patterns that are branched on, the numbers for the exchange rule, the data of the rows V, and the multipliers. For every row V they test the condition on the sets $K_i$. (Instead of $m-1\ge\alpha(x)\alpha(y)$ the first program tests $(m-1)^2\ge(p_x+h_x-1)(p_y+h_y-1)$. This implies it, because $\alpha_n^2\le n$.) A multiplier is not a claim: every positive multiplier gives a true inequality, and the programs compute the sum and test whether it closes the node. At every closing step the test runs over the whole list $A$, so a branch that was forgotten would be noticed. At the end each program checks that there is an accepted certificate for each of the six roots, that every excluded profile was itself shown before, and that for the kind O all the other profiles are excluded. The two programs were written separately and share no code.

*Tests of the refusal.* Both programs refuse, with an exit code that is not 0 and without a line `PROVED`: a call without folders, empty folders, empty or damaged files, a certificate from which one piece was taken away, a piece without its last line, two pieces that were exchanged, a certificate of hhhh0 with the claim 8.09 or 8 in its first line, a branch on a type of $F$, a branch that was left out, a root that excludes its own profile, and a root 1hhh0 of the kind O that does not exclude 1hh00. They also refuse a wrong line made for each step and each inequality, among them: L, Q and R at a label without a name, T without a hub, O in another root, M for the empty set, closing sums with S only, with one L left out, with one L 50 times as large or without their rows V, closing sums that would be right only if S also counted types with two halves or with a second hub, and clauses from a closed branch. (Some of these files are changed certificates of one small root. For them the second program was run without its test of the order of the roots, because it would refuse such a root alone in any case.) For the pair rule we made pairs in one set $K_i$: pairs with the sum 8 are accepted, pairs with the sum 9, with a hub in another colour, or with two labels `*` as the only difference are refused. If certificates of some roots are missing, there is no line `PROVED`. In a separate test the pair rule of the two programs gave the same answer for all possible pairs of patterns, and all coefficients of S were equal.

The proof does not depend on the search program [code/cycles_five_colours_search.cpp](code/cycles_five_colours_search.cpp). It solves linear programs in floating point. So with another processor or compiler the trees and the numbers in the table can be different. This does no harm if the checking programs accept them. The search uses the pair rule only for pairs with a hub. This is allowed, because a list $A$ may be longer than necessary.

**What is checked by computer, and what is not.**

- The checking programs cover the six statements of Section 5.1 and the list of the roots.
- By hand are the step from systems to types in Section 2, the lemmas of Sections 3 and 4, Lemma 11, and the reasons for the rules in Section 5.
- Quoted are (A) and (B). (A) rests on the regularity lemma and on statements of other pages that are named there. (B) rests on the computer part of [Q].

**What could be wrong.**

- An error in the rules of Section 5 themselves would not be found by either program.
- If one of the pages used in (A) or (B) has an error in the parts used, then Theorem 1 has it too. Theorem 2 uses only (B).
- We rely on the compiler, on gzip and on the computer.
- The list of known results may be incomplete.

This text is not peer reviewed, and it is not formalised in Lean.
