# Twenty-one and twenty-two colours: Ramsey numbers of long even cycles and paths

**Theorem.** Let *k* be 21 or 22. As n and m tend to infinity,

$$R_k(C_{2n}) = 2(k-1)n + o(n), \qquad R_k(P_m) = (k-1)m + o(m).$$

This page builds on a text by C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026 and called QLY below. That text is not peer reviewed. The theorem depends on it: an error in one of the results listed in Section 2 would break the proof. QLY proves that the leading coefficient for *k* colours is $k-1$ when $5 \le k \le 19$. The case of 20 colours is on the page [Twenty colours](proof-cycles-twenty-colours.md), called P20 below, which depends on QLY as well. The finite model, the reduction to it, the weighted trace method and most of the lemmas used here are due to QLY, and the source is named at each lemma and case that follows them.

New here are only the following points.

- Lemma T in Section 3. It is QLY Proposition 22.1 with a smaller loss for Q roles in small centre blocks, and it is stated for every positive number of anchors. The proof is that of QLY except for the treatment of one more kind of colour.
- Changes in the later counts: the use of the term *S* of QLY (9.3) and (9.5) in Lemma 5 together with Lemma 5A in the test (28); Lemma P and the division into cases in Lemma 6; the payment lemma of P20 for colours with one group, and a sharper count of its blocks (Section 7); the loss count for one, two or three anchors with Lemma H (Sections 10 and 11).
- The constants for 21 and 22 colours and the exact computation with them.

Worked out with the help of an AI assistant. No human expert has read this proof.

The proof has two parts. This page contains the model, the quoted results and the lemmas. The second page, [Twenty-one and twenty-two colours: the cases](proof-cycles-twenty-one-colours-cases.md), goes through the numbers of anchors and contains the tables and the program. Both parts treat 21 and 22 colours together.

Contents of this page: 1 the model; 2 what is quoted; 3 the weighted inequality; 4 structure; 5 costs and prices; 6 external pairs; 7 the payment lemma. On the second page: 8 at most two free colours; 9 three and more free colours; 10 two or three anchors; 11 one anchor; 12 no anchor; 13 tables and program; 14 conclusion.

## 1. The model

The definitions are those of QLY and are repeated from P20. Let *k* be the number of colours and $q = k - 1$, so *q* is 20 or 21. A model is a finite set of atoms *x* with masses $u_x > 0$. Every colour comes with a partition of the atoms into blocks, and in its block an atom is a centre, a Q or a leaf, with charge 2, 1 or 0. Centre and Q roles are called positive. For a block *B* let $s_B, t_B, i_B$ be the masses of its centres, Qs and leaves and $n_B$ its total mass. The capacity rule is $2s_B + t_B \le 2$; a block is tight if equality holds. The template of a model consists of its atoms, blocks and roles without the masses. Two atoms meet in a colour if they are in the same block and their charges there add up to at least 2. Every pair of atoms, and every atom with itself, must meet in some colour. Such a colour is a contact colour of the pair, and for an atom with itself a self-contact; atoms that do not meet in a colour miss each other there. A block together with its colour is called a label; an atom uses a label if it is a Q there.

The total mass is written $N = 2q + \xi$. A model with *ξ* > 0 is called strict. For an atom *x* let *m* be the number of its centre roles, $\ell$ the number of its Q roles and $j = m + \ell - 1$, called the index of *x*. Let $D_{xy}$ be the number of colours in which *x*, *y* meet, minus one, so $D_{xx} = j$. Write $\rho_x = \sum_{y \ne x} D_{xy} u_y$. Let $\eta_x$ be the sum of $1 - s_B$ over the blocks where *x* is a leaf and of $2 - s_B - t_B$ over the blocks where *x* is a Q; these terms are called shortfalls. Put $e_x = \rho_x + \eta_x \ge 0$.

A block without a centre is called pure if all its atoms are Qs. A block with a centre is a centre block; its mass is written $2 + h_B$, and $d_B = 1 - s_B$. By capacity $t_B \le 2d_B$, and the mass of all centres in a block is at most 1.

An anchor is an atom with *m* = 1, $\ell = 0$. Let *r* be the number of anchors and $f = q + 1 - r$. The anchor of colour *α* is $U_\alpha$, with block $P_\alpha$, called an anchor block, and mass $1 - \delta_\alpha$, and $\delta = \sum \delta_\alpha$. Colours with an anchor are anchored, the other *f* colours are free. Let *R* be the set of all other atoms, the nonanchors. Their mass is

$$u(R) = n_0 + \delta + \xi, \qquad n_0 = q + f - 1.$$

A nonanchor using the label of an anchor block is called a user. A nonanchor with *m* = 1 that is not a user is ordinary. The ordinary atoms with centre colour *i* are split into groups by their centre block. An ordinary atom with *j* = 1 is a representative; it has exactly one label. A colour is active if a representative has its centre there, and inactive otherwise. An atom with two centres and no Q role at all is a bare double.

Throughout $0 < \tau < 1$, $z = \tau^2$ and

$$B(f) = (1 + 2\tau - 2z)(f - 1) - q(1 - \tau)^2 .$$

For real *x* write $x^{+} = \max(x, 0)$.

## 2. What is quoted from QLY

Numbers refer to QLY.

**(A) Theorem 1.1 and Example 2.3, every number of colours at least 2.** The limits of $R_k(C_L)/L$ for even *L* and of $R_k(P_m)/m$ exist and are both equal to $c_k$, half the largest mass of a model with *k* colours. Also $c_k \ge k - 1$. (The upper bound for cycles uses a published reduction of Letzter from cycles to connected matchings.) So the theorem says that no strict model exists for 21 and for 22 colours.

**(B) Choice of the model, Section 3.1, for q at least 4.** If a strict model exists, choose one with as few atoms as possible, then with as few centre roles as possible, then with as few leaves in blocks without centres as possible, and take a vertex of the polytope of masses on its template with the largest total mass. Then for any two different atoms *x* and *y* there is a label at which the charge of *x* is larger than that of *y*, where an atom outside the block has charge 0. Every block is pure or a centre block. Every centre block has $h_B \ge \xi$. The number *C* of centre blocks plus tight pure blocks is at least the number *p* of atoms. Small pure blocks of one colour may be merged in pairs, up to a threshold below 1; this keeps all roles and all contacts, and all statements here remain true. We always work after this merging.

**(C) Identities of Section 3.2 and 3.4.** For every atom, with the sum over the blocks where *x* is a centre,

$$\sum_{B} h_B = q - 2 - j + j u_x + \xi + e_x. \qquad (1)$$

If *m* = 0, then either all roles are Q and $qu_x + e_x = 2 - \xi$, or there is exactly one leaf role and $(q-1)u_x + e_x = 1 - \xi$. (2)

Put $J_B = d_Bi_B + t_B(2 - s_B - t_B) + d_Bh_B + 2d_B - t_B$ for a centre block and $J_B = t_B(2 - t_B)$ for a pure block. Then, with sums over all atoms, all ordered pairs of atoms and all blocks, QLY (3.4) says

$$2N - N\xi = \sum_x m_x u_x + \sum_{x,y} D_{xy} u_x u_y + \sum_B J_B . \qquad (3)$$

With $L_{mj} = 1 + (j+2)b + (1-m)(1-b)$ and any real *b* in $[0,1]$, QLY (3.7) with their parameter *λ* = 0 gives

$$N\xi + 2b(C - p) \le \sum_x \bigl(L_{mj} u_x - j u_x^2 - 2b - u_x e_x\bigr) - \sum_{B} d_B h_B, \qquad (4)$$

the last sum over centre blocks. For a model of mass exactly $2q$, QLY (3.8) gives

$$\tfrac{4}{q}(q^2 - p) \le \sum_x \bigl((4 - m)u_x - \tfrac{4}{q} - j u_x^2\bigr). \qquad (5)$$

**(D) Anchors, Section 3.3, strict models chosen as in (B).** The anchor block is tight, its only centre is the anchor, $t_{P_\alpha} = 2\delta_\alpha$, and

$$h_{P_\alpha} = q - 2 + \xi + e_{U_\alpha}, \qquad J_{P_\alpha} \ge (2q - 1 + 2e_{U_\alpha})\delta_\alpha - 3\delta_\alpha^2 . \qquad (6)$$

(Lemma 3.1) An atom uses the label of at most one anchor block. If *r* ≥ 3 every atom has a centre. If *r* = 2 every atom without centre is a user. A nonanchor with one centre has it in a free colour. An atom with two centres has at least one of them in a free colour. Two ordinary atoms with the same centre colour in different groups use a common label in a free colour. Two atoms with a single centre in the same colour never have the same set of labels. All representatives of an active colour are in one group; this group is the main group and its block the main block $M_i$ of colour *i*. The other groups of colour *i* and their atoms are called outside groups and outside atoms.

By (D) distinct representatives of a colour have distinct labels, and users have total mass at most $2\delta$. An anchor is a leaf in every colour but its own. So, if *r* ≥ 1, every free colour has a centre block, because pure blocks have no leaves.

**(E) Compression, Section 4.1, (4.1), Lemmas 4.2 and 4.3, for q at least 4.** From a model of mass $2q$ one can pass to a model of mass $2q$ on some of its atoms, keeping all self-contacts and all contact colours of the remaining pairs, such that (5) holds and

$$q^2 - p \ge \sum_{B} (\lceil h_B/2 \rceil - 1) \ge 0,$$

with the sum over centre blocks and each term nonnegative. If $p = q^2$, the contacts between distinct atoms of the new model are those of an affine plane of order *q*, and then no strict model on the same atoms has, for every pair of different atoms, exactly the same contact colours as the model one started from. In particular that model was not obtained from a strict model by scaling its masses.

**(F) Proposition 10.1, for q at least 4.** Merge pure blocks of mass below $z/2$. Suppose *r* = 0, *b* ≤ 1 and $b \ge 2(2\tau(\sqrt2 - 1) - 1 + z/4)^{+}$. Put

$$\Psi_m(\ell) = 2 + 2\tau - 2z - (1 - z)m + z\ell/2 - 2\tau\sqrt{(m - 1 + \ell)^{+}} .$$

Then, with the last sum on the left over centre blocks,

$$B(q+1) + (2q + 2\tau - 2z + \xi)\xi + \tfrac12\bigl(N\xi + 2b(C - p) + \sum_B d_B h_B\bigr) \le \sum_x \Psi_m(\ell) u_x + \tfrac12 \sum_x \bigl(L_{mj} u_x - j u_x^2 - 2b\bigr).$$

**(G) Proposition 21.1, for q at least 9, used only without anchors.** Merge pure blocks of mass below $z/2$ and let *r* = 0. For an atom let *k′* be the number of its Q roles in centre blocks or in pure blocks of mass at least the threshold, and *l* the number of its Q roles in smaller pure blocks. Among the *k′* roles let *e′* be in centre blocks with $h_B + 2s_B \ge 1.19$ and *b′* in other centre blocks. Put

$$E = \tfrac{b'}{32} + 0.49 l - \frac{(b'/8 - 0.7 l)^2}{q + 1 - b'/2}, \qquad b_x = m - 1 + k' - \tfrac{9}{16}e' - E,$$

$$C_x = (1 - z)m - 2 - 2\tau + 2z - \tfrac12(zk' - 1.19e').$$

Let $G_x$ be $C_x + (2 - z/2)l$ or, if $b_x > 0$, alternatively $C_x + 2\tau\sqrt{b_x} + (1.4 - z/2)l$. Then

$$B(q+1) + (2q + 2\tau - 2z + \xi)\xi + \sum_{x} G_x u_x \le 0 .$$

**From P20** we quote Lemma 1 in Section 4, the bound (40) in Section 11, and four arguments about two or three free colours in Sections 8 and 9. In all of them the number of colours does not occur in the proof; this is said again at each place.

## 3. The weighted inequality

### 3.1 Statement

This section follows QLY Sections 5, 6, 18, 21 and 22 closely. We write the proof out in full, because one step is changed and because fewer anchors are allowed than there.

Let *r* ≥ 1 and let a strict model be chosen as in (B). Merge pure blocks of mass below *z*, so that each colour has at most one of them. All centre blocks and all pure blocks of mass at least *z* are called selected, the remaining pure blocks residual. A centre block that is not an anchor block is called small if $h_B < 2$ and high if $h_B \ge 2$. So a small block has mass less than 4. A high block of a free colour is called giant if it is the only selected block of its colour, or if its colour has exactly two selected blocks and the other one is small.

For a nonanchor *x* let *k′* be the number of its Q roles in selected blocks other than anchor blocks, *l* the number of its residual Q roles, and among the *k′* roles let *b′* be in small and *e′* in high blocks. Put

$$E(b', l) = \frac{b'}{48} + \frac l2 - \frac{(b'/12 - l/2)^2}{(q + 1 - b')/2 + b'/3}, \qquad b_x = m - 1 + k' - \tfrac{9}{16}e' - E(b', l),$$

$$C_x = (1 - z)m - 2 - 2\tau + 2z - \tfrac z2k' + e', \qquad H_x = \tfrac12(2k' + 1 - q - f + m)^{+} .$$

For *H* ≥ 0 let $F(b, H)$ be the minimum of $v + zb/v$ over *v* > 0, $v \ge H$ if *b* > 0, and $F(b, H) = H$ if *b* ≤ 0. So for *b* > 0 it is $2\tau\sqrt b$ if $H \le \tau\sqrt b$ and $H + zb/H$ otherwise. Let

$$\Theta = \sum_{B \text{ high}} \bigl(h_B - 2 + \tfrac32 s_B\bigr)d_B - z\sum_{B \text{ giant}} d_B .$$

Let $\bar u$ be *u* with every anchor raised to mass 1.

**Lemma T (QLY Proposition 22.1 with a changed constant).** There are numbers $h_x^{+} \ge 0$, for all atoms *x*, with the following properties.

(T1) For every nonanchor $h_x^{+} \ge \sum_y D_{xy}\bar u_y + \tfrac12\sum_B d_B$, the sum over the nonanchor centre blocks in which *x* is a centre or a leaf.

(T2) For every nonanchor $h_x^{+} \ge H_x - \tfrac12(\delta + \xi)$.

(T3) Choose for every nonanchor any number $0 \le \lambda_x \le h_x^{+}$. Then

$$B(f) + (2q + 2\tau - 2z + \xi)\xi + (2q - 4)\delta + \Theta + \sum_{x \in R} V_x u_x \le 0, \qquad (7)$$

where $V_x = C_x + (2 - z)l + F(b_x, \lambda_x)$ if no centre block of *x* is giant, and otherwise

$$V_x = \tfrac12(q - 6 + m + k' - l - \delta) + C_x + (2 - z)l - z . \qquad (8)$$

(T4) If *x* is ordinary with *j* ≤ 2 and $l = e' = 0$ and has a Q role in a free colour with at least 10 selected blocks, then in (7) one may use $1/160 + (j-1)/48$ in place of $E(b', l)$ if it is smaller.

(T5) If *r* ≥ 2, then *ξ* ≤ 1 and $\delta + \xi \le q/(q-3) < 6/5$. If *r* = 1, then *δ* < 1 and *ξ* ≤ 2.

In QLY the first fraction of $E$ is $b'/32$ and the other constants change accordingly, there are at least three anchors, and a high block is giant only if it is the single selected block of a free colour.

### 3.2 Bounds for blocks and rows

*Proof of (T5).* All masses of anchors are positive, so *δ* < 1 if *r* = 1, and all terms on the right of (3) are nonnegative, so *ξ* ≤ 2. Let *r* ≥ 2. Atoms without centre are users and have mass at most $2\delta$. By (6) and $\delta_\alpha \le 1$ we have $\sum J_{P_\alpha} \ge (2q - 4)\delta$. So (3) gives $N(2 - \xi) \ge N - 2\delta + (2q - 4)\delta$, that is

$$(2q - 6)\delta \le (2q + \xi)(1 - \xi) \le 2q - (2q - 1)\xi .$$

Hence *ξ* ≤ 1 and $(2q - 6)(\delta + \xi) \le 2q$. ∎

In all cases it follows that

$$2\sum \delta_\alpha^2 + \delta^2 \le 3\delta^2 \le 4\delta . \qquad (9)$$

**Increments and assignments.** For a small block *B* add to the symmetric matrix *D* the number $\tfrac12$ at each pair consisting of a Q and a leaf of *B*, and $\tfrac14$ at each pair consisting of a centre and a Q. For a high block add $\tfrac14$ at each pair of a Q and a leaf. Let $D^{+}$ be the sum of *D* and all these increments. Moreover assign to the atoms the following nonnegative numbers: in a selected pure block $(2 - t_B)/2$ to each member; in a small block $(d_B - t_B)^{+}$ to each leaf and $(2d_B - t_B)/4$ to each centre; in a high block $d_B - t_B/2$ to each leaf and $d_B/2$ to each centre. Let $a_x$ be the sum of the numbers assigned to *x*, and

$$h_x^{+} = \sum_y D^{+}_{xy}\bar u_y + a_x .$$

**Blocks.** Drop the index *B*. We claim, for a small and for a high block respectively,

$$J \ge ti + \tfrac12st + (d - t)^{+}i + \tfrac14s(2d - t) + zd - \tfrac z2t, \qquad (10)$$

$$J \ge \tfrac12ti + (d - \tfrac t2)i + \tfrac12sd + zd + t - \tfrac z2t + (h - 2 + \tfrac32s)d . \qquad (11)$$

On the right of (10) and (11) the first terms are the mass of the increments and assignments of the block. For the proof we use $i = 1 + d + h - t$, so that $J = 3d + d^2 + 2dh - t^2$, and $t \le 2d$.

In (10) we have $\tfrac12st + \tfrac14s(2d - t) = \tfrac14s(2d + t) \le sd$. If $t \ge d$, then

$$J - ti - sd - zd + \tfrac z2t = (2d - t)(1 + d + h - \tfrac z2) \ge 0 .$$

If $t < d$, the terms with *i* add up to $di$, further $zd - \tfrac z2t \le d$, and

$$J - di - d = d(1 + h - t) + t(2d - t) \ge d(1 - t) \ge ds .$$

In (11) the terms with *i* add up to $di$, and the left side minus the right side is

$$(2d - t)(d + t) + (2d - t)(1 - \tfrac z2) \ge 0 .$$

For a selected pure block $t \ge z$, so

$$J = t(2 - t) \ge \tfrac12t(2 - t) + z - \tfrac z2t . \qquad (12)$$

For a residual block $J \ge (2 - z)t$.

**Raising the anchors.** Two different anchors meet at most twice, and an anchor has index 0. So replacing *u* by $\bar u$ in $\sum D_{xy}u_xu_y$ adds at most $2\sum \delta_\alpha\rho_{U_\alpha} + \delta^2 - \sum \delta_\alpha^2$. Outside its own block an anchor is a leaf. In the increments and assignments of a small or high block the coefficient of the leaf mass is $\max(t, d)$ or $d$, hence at most $2d$, so there the replacement costs at most $2\sum \delta_\alpha\eta_{U_\alpha}$. Both costs are at most $2\sum \delta_\alpha e_{U_\alpha} + \delta^2 - \sum\delta_\alpha^2$ together, and (6) contains the term $2e_{U_\alpha}\delta_\alpha$. Let $B_0$ be the number of selected blocks that are not anchor blocks, and $\Theta_0 = \sum (h_B - 2 + \tfrac32s_B)d_B$ over the high blocks. Insert (10), (11), (12) and (6) in (3). For each selected block the term $zd$, or *z* for a pure block, is $z - zs$; the terms $-zs$, $-\tfrac z2t$, *t* and $(2-z)t$ are distributed to the atoms. The anchors have mass $r - \delta$ and one centre role each. The result is

$$2N - N\xi \ge r - \delta + (2q - 1)\delta - 2\sum\delta_\alpha^2 - \delta^2 + zB_0 + \Theta_0 + \sum_x \bar u_xh_x^{+} + \sum_{x \in R} u_x\bigl((1 - z)m - \tfrac z2k' + e' + (2 - z)l\bigr). \qquad (13)$$

**Rows.** Consider what one role of *x* in a nonanchor block contributes to $h_x^{+}$ through increments and assignments, where the raised leaf mass is at least *i*.

- As a leaf: $\tfrac t2 + (d - t)^{+} \ge \tfrac d2$ in a small block and $d - \tfrac t4 \ge \tfrac d2$ in a high block.
- As a centre: $\tfrac t4 + \tfrac14(2d - t) = \tfrac d2$ in a small block and $\tfrac d2$ in a high block.
- As a Q: at least $\tfrac12i \ge \tfrac12(2 - s - t)$ in a small block; at least $\tfrac14i \ge \tfrac12(2 - s - t)$ in a high block, because there $i \ge 4 - s - t \ge 2(2 - s - t)$; and $\tfrac12(2 - t)$ in a selected pure block.

The first two items prove (T1). Now let *a* be 1 if *x* is a user and 0 otherwise. In $\tfrac12\eta_x$ we have covered all shortfalls except those in anchor blocks and residual blocks. A leaf role in $P_\alpha$ has shortfall $\delta_\alpha$; let $\delta_{in}$ be the sum of these. The Q role of a user has shortfall $1 - \delta_\alpha \le 1$, a residual role at most 2. So for every nonanchor

$$2h_x^{+} \ge 2ju_x + 2\rho_x + \sum_{B} d_B + \eta_x - a - \delta_{in} - 2l \ge ju_x + e_x + \sum_{B} d_B - a - \delta_{in} - 2l, \qquad (14)$$

the sums over the blocks where *x* is a centre. For an anchor the same argument gives $2h_{U}^{+} \ge e_{U} - \delta$.

*Proof of (T2).* The atom *x* has $j + 1$ positive roles, at most *f* of them in free colours and at most *a* in anchor blocks. So in at least $j + 1 - f - a$ anchored colours *α* it has a positive role outside $P_\alpha$. Then *x* does not meet $U_\alpha$ in colour *α*. In all other colours the anchor is a leaf, so it is a leaf in a block where *x* is a centre. Let $\delta_{out}$ be the sum of the $\delta_\alpha$ of these anchors. The leaves of a centre block have mass at most $2 + h_B - s_B$. Hence, with sums over the blocks where *x* is a centre,

$$\sum_B h_B \ge j + 1 - f - a - \delta_{out} - 2m + \sum_B s_B . \qquad (15)$$

This is also true if *x* has no centre: then there is no such anchor and the right side is at most 0. By (1) the left side is $q - 2 - j + ju_x + \xi + e_x$. We insert the resulting lower bound for $ju_x + e_x$ in (14). As $\delta_{in} + \delta_{out} \le \delta$, $\sum(s_B + d_B) = m$ and $j = m - 1 + k' + l + a$, we get

$$2h_x^{+} \ge 2j + 3 - f - q - 2a - 2l - m - \xi - \delta = 2k' + 1 + m - f - q - \xi - \delta .$$

Since $h_x^{+} \ge 0$, this is (T2). ∎

### 3.3 The quadratic form

**Special colours.** An anchored colour is special if at most one selected block besides the anchor block exists and this block is not high. A free colour is special if it has only one selected block, or if it has exactly two and one of them is small. All other colours are regular. Let $a_{\ast}$ be the number of special colours. The special colours with a small block are the ones that QLY do not treat separately.

Every special free colour contains exactly one giant block. Indeed the colour has a centre block, and the mass outside its selected blocks is less than *z*. If only one block is selected, it has mass more than $2q + \xi - z$ and is high. If there are two and one is small, the other has mass more than $2q + \xi - 4 - z$. So it is not small and not pure, and it is high. In both cases a giant block *A* satisfies

$$h_A > 2q - 7 + \xi . \qquad (16)$$

For a regular colour *i* let $K_i$ be the number of its selected blocks, the anchor block included, minus 1 if it has no small and no high block. Then

$$K_i \ge 2, \quad \text{and } K_i \ge 3 \text{ if colour } i \text{ has a small block}. \qquad (17)$$

For a free colour this is clear, since it has a centre block. In an anchored regular colour there is besides the anchor block either exactly one selected block, which is high, or at least two. In the first case $K_i = 2$ and there is no small block. In the second case $K_i \ge 3$, or all these blocks are pure and $K_i \ge 2$.

**Extension of coordinates.** For a block *B* and a vector *y* on all atoms let $R_B(y), Q_B(y), I_B(y)$ be the sums of *y* over the centres, Qs and leaves of *B* and $S_B(y)$ the sum over all of *B*. Put

- $c_B(y) = R_B(y) + \tfrac12Q_B(y)$ for a small block, $R_B(y) + \tfrac14Q_B(y)$ for a high block, and $R_B(y)$ for an anchor block;
- $c_B(y) = Q_B(y)$ for a selected pure block.

In each regular colour choose a reference block among the selected nonanchor blocks, a centre block if possible. If the reference block is pure, replace its $c_B$ by $\tfrac12Q_B$. No anchor occurs in $c_B$ for a nonanchor block, because anchors are leaves there.

Let *Y* be a set of nonanchors, to be chosen in Section 3.4. Extend a vector *v* on *Y* to a vector $y = Tv$ on all atoms: it is *v* on *Y* and 0 on the other nonanchors; at the anchor of a regular colour it is the value $c_B(y)$ of the reference block; at the anchor of a special colour it is 0. The matrix *T* has nonnegative entries. If *v* is the restriction of *u* to *Y*, then $Tv \le \bar u$ in every coordinate, because $c_B(u) \le s_B + \tfrac12t_B \le 1$ for all reference blocks.

Put $U = T^{\mathsf T}D^{+}T$. This is a symmetric matrix on *Y* with nonnegative entries, and $U_{xx} \ge D_{xx} = j$.

**The form of one block.** Let $s_0$ be the sum of all coordinates of *y*. The quadratic form of *D* is the sum over all blocks of $2R_BS_B - R_B^2 + Q_B^2$, minus $s_0^2$. Add the increments. A short computation gives the following for the block together with its increments, where all terms are taken at *y*:

- small block: $2c_BS_B - (c_B - \tfrac14Q_B)^2 + \tfrac1{16}Q_B^2 = 2c_BS_B - c_B^2 + \tfrac12c_BQ_B$;
- high block: $2c_BS_B - c_B^2 + \tfrac9{16}Q_B^2$;
- anchor block: $2c_BS_B - c_B^2 + Q_B^2$;
- selected pure block: $2c_BS_B - c_B^2$ if $c_B = Q_B$, and $2c_BS_B$ for a pure reference block;
- residual block: $Q_B^2$.

From the form subtract $\tfrac9{16}Q_B^2$ for the high blocks and $Q_B^2$ for the anchor blocks and the residual blocks.

**The subspace.** Consider the vectors *v* with the following properties. In each regular colour *i* the numbers $c_B(y)$ of all selected blocks have a common value $r_i$, and $\sum r_i = 0$ over the regular colours. In each special colour $c_B(y) = 0$ for all selected blocks. For the anchor block of a regular colour the condition holds by the definition of *T*, and for that of a special colour as well. If colour *i* has $n_i$ selected nonanchor blocks, this makes $n_i - 1$ conditions for a regular and $n_i$ for a special colour, and one more for the sum. There are $q + 1 - a_{\ast}$ regular colours and $\sum n_i = B_0$. So the subspace has codimension at most

$$B_0 - q + a_{\ast} . \qquad (18)$$

On it a special colour contributes 0 after the subtraction, as each term above contains $c_B$ after the subtraction. In a regular colour the sum of $S_B$ over the selected blocks is $s_0$ minus the sum of *v* over the members of the residual block. So the colour contributes

$$2r_is_0 - K_ir_i^2 + 2r_iZ_i(v), \qquad Z_i(v) = \sum_x Z_i(x)v_x,$$

where $Z_i(x)$ is $\tfrac14$ if *x* is a Q in a small block of colour *i*, $-1$ if *x* is in the residual block, and 0 otherwise. Because $\sum r_i = 0$, the first terms cancel in the sum, and we may replace $Z_i(v)$ by $Z_i(v) - \theta$ for any real *θ*. As $-K\varrho^2 + 2\varrho Z \le Z^2/K$ and $-s_0^2 \le 0$, the whole form is at most

$$\Omega(v) = \min_\theta \sum_{i \text{ regular}} \frac{(Z_i(v) - \theta)^2}{K_i} .$$

This is a positive semidefinite quadratic form in *v*. (If there is no regular colour, it is 0.) Subtract it as well, and let $U'$ be the matrix obtained from *U* by all these subtractions. Then $U - U'$ is positive semidefinite, and the form of $U'$ is nonpositive on the subspace.

**The diagonal.** The diagonal entry of $U'$ at *x* is at least $j - a - l - \tfrac9{16}e' - \Omega(\epsilon_x)$ with the unit vector $\epsilon_x$ and *a* as in Section 3.2, since anchors have no Q role. Here $j - a - l = m - 1 + k'$. By (17) the weight $1/K_i$ is at most $\tfrac13$ in the regular colours where *x* is a Q in a small block and at most $\tfrac12$ in the others. We may add nonnegative terms for the special colours. So for every real *θ*

$$\Omega(\epsilon_x) \le \tfrac{b'}3(\tfrac14 - \theta)^2 + \tfrac l2(1 + \theta)^2 + \tfrac12(q + 1 - b' - l)\theta^2 .$$

The minimum over *θ* is $E(b', l)$. Hence $U_{xx}' \ge b_x$. In the situation of (T4) take *θ* = 0. Then all $Z_i(x)$ are $\tfrac14$ or 0, the colour with at least 10 selected blocks costs at most $\tfrac1{160}$, and each of the at most $j - 1$ other labels at most $\tfrac1{48}$. This gives (T4) once (7) is proved with the smaller bound.

### 3.4 The trace and the sum

**Trace bound (QLY Lemma 5.1).** Let *v* be positive on *Y* and let $h' \ge Uv$ in every coordinate with all $h_x' > 0$. Then

$$\sum_{x \in Y} \frac{U_{xx}'v_x}{h_x'} \le B_0 - q + a_{\ast} . \qquad (19)$$

*Proof.* For real numbers $y_x$ we have $\sum_x h_x'y_x^2/v_x - \sum U_{xx'}y_xy_{x'} \ge \tfrac12\sum U_{xx'}v_xv_{x'}(y_x/v_x - y_{x'}/v_{x'})^2 \ge 0$. Let *W* be the diagonal matrix with entries $\sqrt{v_x/h_x'}$. Then the identity minus $WUW$ is positive semidefinite, hence so is the identity minus $WU'W$. The matrix $WU'W$ has at most as many positive eigenvalues as the codimension (18), and each is at most 1. So its trace, the left side of (19), is at most (18). ∎

**Choice of Y.** Let *Y* be the set of the nonanchors *x* with $b_x > 0$ that are not centred in a giant block, and let *v* be the restriction of *u* to *Y*. Put

$$h_x' = (Uv)_x + h_x^{+} - (D^{+}Tv)_x .$$

Since $`Tv \le \bar u`$, we have $`D^{+}Tv \le h^{+}`$, so $`h' \ge Uv`$. For *x* in *Y* also $`(Uv)_x \ge (D^{+}Tv)_x`$, so $`h_x' \ge h_x^{+}`$. Moreover $`h_x' \ge U_{xx}u_x \ge U_{xx}'u_x > 0`$. The sum of $`u_xh_x'`$ over *Y* is the sum of $`u_xh_x^{+}`$ over *Y* plus the sum of $`(Tv)_U(D^{+}Tv)_U`$ over the anchors *U* of regular colours, and the last sum is at most the sum of their $`h_U^{+}`$. So

$$\sum_x \bar u_xh_x^{+} \ge \sum_{x \in Y} u_xh_x' + \sum_{x \in R \setminus Y} u_xh_x^{+} + \sum_{U} h_U^{+}, \qquad (20)$$

the last sum over the anchors of special colours. For *x* in *Y* and $0 \le \lambda_x \le h_x^{+} \le h_x'$ the definition of *F* gives $h_x' \ge F(b_x, \lambda_x) - zb_x/h_x'$. With (19)

$$\sum_{x \in Y} u_xh_x' \ge \sum_{x \in Y} u_xF(b_x, \lambda_x) - z(B_0 - q + a_{\ast}) . \qquad (21)$$

If $b_x \le 0$ and *x* is not centred in a giant block, then $h_x^{+} \ge \lambda_x = F(b_x, \lambda_x)$.

**Payment for the special colours.** The number $za_{\ast}$ in (21) has to be paid.

*Anchored special colours.* The mass outside the anchor block $P_\alpha$ is less than $4 + z < 5$. By (6) this mass is $q - e_{U_\alpha}$. So $h_{U_\alpha}^{+} \ge \tfrac12(e_{U_\alpha} - \delta) \ge \tfrac12(q - 5 - \delta) > 1 > z$, and the last sum in (20) pays *z* for each of these colours.

*Free special colours.* Let *A* be the giant block. We pay $z = zd_A + zs_A$. The part $zd_A$ is taken from $\Theta_0$, which leaves *Θ*. By (16) the term of *A* in *Θ* is still nonnegative. For $zs_A$ let *x* be centred in exactly *g* ≥ 1 giant blocks. These atoms are not in *Y*. By (16), (1) and (14), as all other centre blocks have $h_B \ge \xi \ge 0$,

$$2h_x^{+} \ge g(2q - 7) - q + 2 + j - a - \delta - 2l = g(2q - 7) - q + 1 + m + k' - l - \delta .$$

If each such atom pays $zg$ per unit of mass, then $zs_A$ is paid for every giant block. What remains is $h_x^{+} - zg$, which by $2q - 7 > 2z$ is smallest for *g* = 1; so together with $C_x + (2-z)l$ it is at least the number (8).

**Sum.** Insert (20) and (21) in (13), with these payments and (9). The term $zB_0$ cancels. This leaves

$$2N - N\xi \ge r + zq + (2q - 6)\delta + \Theta + (2 + 2\tau - 2z)u(R) + \sum_{x \in R} V_xu_x .$$

Here $2N - N\xi = 4q + 2\xi - 2q\xi - \xi^2$, $r = q + 1 - f$ and $u(R) = q + f - 1 + \delta + \xi$. We have

$$q + 1 - f + zq - 4q + (2 + 2\tau - 2z)(q + f - 1) = B(f) ,$$

and dropping $(2\tau - 2z)\delta \ge 0$ we obtain (7). ∎

### 3.5 Consequences

**The function F.** $F(b, H)$ does not decrease when *b* or *H* grows, and $F(b, H) \le F(b, (H - \Delta)^{+}) + \Delta$ for *Δ* ≥ 0: if *v* is a minimizer for $(H - \Delta)^{+}$, then $v + \Delta$ is admissible for *H* and the value grows by at most *Δ*.

Put $\tilde G_x = C_x + (2 - z)l + F(b_x, H_x)$ and $G_x = \min(1, \tilde G_x)$. By (T2) we may use $\lambda_x = (H_x - \tfrac12(\delta + \xi))^{+}$ in (7). This gives, as in QLY (22.3),

$$B(f) + (2q + 2\tau - 2z + \xi)\xi + (2q - 4)\delta - \tfrac12u(R)(\delta + \xi) + \Theta + \sum_{x \in R} G_xu_x \le 0. \qquad (22)$$

(H1) If no centre block of *x* is giant, one may use in (22) the number $C_x + (2 - z)l + F(b_x, \max(H_x, \lambda_x))$, without the minimum with 1, instead of $G_x$, for any $0 \le \lambda_x \le h_x^{+}$, at all such atoms together, because $V_x$ in (7) has no such minimum and $h_x^{+}$ is at least $\max(H_x, \lambda_x) - \tfrac12(\delta + \xi)$.

(H2) If some centre block of *x* is giant, one may use the number (8) instead of $G_x$. For $0 \le p \le 1 - z$ this number is at least

$$3 + \tfrac{mp}2 . \qquad (23)$$

Indeed $-2 - 2\tau + 2z - z = -3 + (1 - \tau)^2 \ge -3$. So (8) is at least $\tfrac12(q - 6 + m - \delta) - 3 + (1 - z)m$, as the terms with *k′*, *l* and *e′* are $\tfrac12(1 - z)k' + (\tfrac32 - z)l + e' \ge 0$. With *q* ≥ 20 and *δ* < 2 this is at least $3 + \tfrac12m$. In particular the minimum with 1 in $G_x$ is harmless in (22).

(H3) is (T4), with (22) in place of (7).

## 4. Structure

In this section *r* ≥ 2 and *i*, *i′* denote free colours. The model is strict and chosen as in (B).

**Lemma 1 (QLY 8.3 and 24.4; P20, Lemma 1).** (i) A bare double with centre colours *i* and an anchored *α* has $U_\alpha$ in its block of colour *i*, and this block is the centre block of every ordinary atom centred in *i*. In particular no such bare double exists if colour *i* has two groups. (ii) Let *y* be a bare double with free centre colours *i*, *i′*, both having ordinary atoms, and call *y* external if neither of its centre blocks is the centre block of an ordinary atom. For fixed *i*, *i′* the external bare doubles have total mass at most 1. If one exists, every ordinary atom centred in *i* and every ordinary atom centred in *i′* use a common label.

The proof in P20, Section 3, uses only (D) and the contact rule, and the number of colours does not occur in it.

**Lemma 2 (blocks of groups; QLY 8.1).** Let colour *i* have *g* ≥ 2 groups of total mass *X*. Then $(g - 1)r < 2q$, and if *X* > 2 then $X + (g - 1)r \le 2q$. Moreover every colour has at most $q - 1$ centre blocks, so $g \le q - 1$.

*Proof.* Let group *a* have mass $x_a$ and block $B_a$ containing $v_a$ anchors, and let $w_a$ be the vector of masses of its members using each label. For a member *x* equation (1) gives $n_{B_a} \ge q - j + \xi + \sum_y D_{xy}u_y$, summed over the group. Here $D_{xx} = j$ is the number of labels of *x*, and for two members $D_{xy}$ is at least the number of common labels, since they also meet in $B_a$. A member using a label in an anchored colour meets that anchor only in $B_a$, so $j \le f - 1 + v_a$. Averaging over the group, $n_{B_a} \ge r - v_a + \xi + \lvert w_a \rvert^2/x_a$. The blocks are disjoint and $\sum v_a \le r$. So

$$\sum_a \lvert w_a \rvert^2/x_a \le 2q - (g - 1)(r + \xi) .$$

The left side is positive, which is the first claim. Members of different groups share a label, so $\langle w_a, w_c \rangle \ge x_ax_c$, and the numbers $\zeta_a = \lvert w_a \rvert/x_a$ satisfy $\zeta_a\zeta_c \ge 1$. If all are at least 1, then $\sum x_a\zeta_a^2 \ge X$. If $\zeta_1 < 1$, put $s = \zeta_1^2$; the sum is at least $x_1s + (X - x_1)/s$, which is at least *X* since $x_1 \le 1 \le X - x_1$. This gives the second claim. Finally *g* blocks of mass at least $2 + \xi$ fit into $2q + \xi$ only if $g \le q - 1$. ∎

**Lemma 3 (two representatives; QLY 8.2).** If colour *i* has two representatives $x_1, x_2$ and an ordinary atom *y* with *j* = 2 centred outside $M_i$, then colour *i* has exactly two centre blocks.

*Proof.* Let $E_a$ be the label of $x_a$. By (D) the labels of *y* are exactly $E_1 \ne E_2$. Let *C* be the centre block of *y* and put $p_M = q + \xi - n_{M_i}$, $p_C = q + \xi - n_C$. The mass outside both blocks is $p_M + p_C - \xi$. Denote masses by the names of the atoms. At $E_a$ the number $2 - x_a - y$ is the shortfall $2 - s - t$ of the block, which occurs in $\eta_{x_a}$, plus the mass of the other centres and Qs there. Such an atom in $M_i$ meets $x_a$ twice, one in *C* meets *y* once more than in *C* alone, and an atom outside both blocks that occurs at both labels meets *y* twice. Hence

$$4 - x_1 - x_2 - 2y \le e_{x_1} + e_{x_2} + e_y + p_M + p_C - \xi .$$

By (1), $e_{x_a} = 1 - x_a - p_M$ and $e_y = 2 - 2y - p_C$. So $p_M \le -\xi$, that is $n_{M_i} \ge q + 2\xi$. Also $n_C > q - 2 + \xi$ by (1). A third centre block has mass more than 2, and the total would exceed $2q + \xi$. ∎

**Lemma 4 (lists; QLY 24.2).** Let *r* ≥ 3, $\delta + \xi < 1$, and let colour *i* have *g* ≥ 2 groups. Choose one atom in each group and let $j_1 \le \dots \le j_g$ be their indices. Put $\lambda_a = \max(2, q - j_a)$ and $\omega_a = (j_a - f + 1)^{+}$. Then

(a) $g \le \min(q - 1, 1 + \lfloor (2q-1)/r \rfloor)$ and $\sum \lambda_a < 2q$; (b) $\sum \omega_a \le r$; (c) $\sum \max(\lambda_a, \omega_a) \le 2q$; (d) for $a \ne c$ the sum of $\omega$ over the other groups is at most $j_a + j_c - 2$.

*Proof.* The first part of (a) is Lemma 2. By (1) block *a* has mass more than $q - j_a + \xi$, and at least $2 + \xi$. Summing, $\sum \lambda_a + g\xi \le 2q + \xi$, which gives (a). The atom chosen in group *a* uses at least $\omega_a$ labels in anchored colours, and these anchors must be in block *a*. This gives (b). The mass deficits of the anchors add up to at most *δ*, so $\sum \max(\lambda_a, \omega_a) \le 2q + \xi + \delta < 2q + 1$, and this sum is an integer. That is (c).

For (d) let *x*, *y* be the chosen atoms of the groups *a* and *c*, let *A*, *A′* be their blocks, *E* a common label in a free colour, $p_A = q + \xi - n_A$, and similarly $p_{A'}$. Let $\omega'$ be the mass of the anchors outside $A \cup A'$. In *E* the mass $2 - x - y$ is the shortfall $2 - s - t$, which occurs in $\eta_x$, plus the mass of the other centres and Qs. Those in *A* meet *x* twice, those in *A′* meet *y* twice. The others have mass at most $p_A + p_{A'} - \xi - \omega'$, because anchors are leaves in free colours. With $e_x = j_a(1 - x) - p_A$ and the same for *y* this gives

$$\omega' + \xi \le (j_a - 1)(1 - x) + (j_c - 1)(1 - y) \le j_a + j_c - 2 .$$

As $\omega'$ is at least the sum in (d) minus *δ* and *δ* < 1, (d) follows. ∎

**Lemma 5 (all colours active; QLY 9.1 and 24.1, with the term S kept as in QLY (9.3) and (9.5)).** Let *r* ≥ 3, let all *f* ≥ 4 free colours be active, and let $Y_i$ be the mass of the ordinary atoms centred in *i* outside $M_i$ that use the label of no main block. Let *Z* be the mass of the atoms with at least three centres, and *S* the sum over all free colours of the largest mass of a representative. Then at least one of the following holds:

$$\sum Y_i \le 2f - q + 1 - S + \delta + Z, \qquad \sum Y_i \le f - 4 - \tfrac12S . \qquad (24)$$

*Proof.* For each *i* fix a representative $R_i$ of largest mass, with label $D_i$. Let the number of distinct labels among the $D_i$ be $f - \sigma$. Nonanchors none of whose centres lies in a main block are called remote in this proof. Centres in main blocks have mass at most *f*, so remote atoms have mass at least $q - 1 + \delta + \xi$. At most $Z + 2\delta$ of it belongs to atoms with three centres and to users. The rest are of the following kinds.

A remote ordinary atom centred in *i* uses $D_i$, because it can meet $R_i$ only there.

Let *y* be remote with centre colours *i* and *α*, the second anchored, and not a user. As in Lemma 1, $U_\alpha$ is in the block of *y* in colour *i*, hence not in $M_i$. So $R_i$ meets $U_\alpha$ in $P_\alpha$, where $R_i$ is a leaf. In colours *i* and *α* the atoms *y* and $R_i$ do not meet, so both are Qs at $D_i$.

Let *y* be remote with two free centre colours *i*, *i′* using neither $D_i$ nor $D_{i'}$. It is not in $M_i$ or $M_{i'}$ as a centre. So $R_i$ is in the block of *y* in colour *i′* and $R_{i'}$ is in its block in colour *i*. These blocks are not main blocks of the two colours, so $R_i$ and $R_{i'}$ meet only at a common label, and $D_i = D_{i'}$. For fixed *i*, *i′* all these *y* have the same block of colour *i′*, the one containing $R_i$, so their mass is at most 1. Let *c* run through the numbers of equal labels among the $D_i$, one number for each distinct label. The total of this kind is at most $E = \sum c(c-1)/2$, while $\sigma = \sum (c - 1)$.

Thus remote mass at least $q - 1 - \delta + \xi - Z - E$ uses some $D_i$, with *i* a centre colour of the atom. For an atom *w* counted in $Y_i$ there is a second use. The label $D_i$ is common to $R_i$ and *w*, which lie in different groups, so it is in a free colour *i′*, and it is not $M_{i'}$. Hence $R_{i'}$ can meet $R_i$ only in $M_i$, since $D_{i'}$ is not in colour *i′*. Then *w* does not meet $R_{i'}$ in colour *i* or *i′*, so *w* uses $D_{i'} \ne D_i$. The $f - \sigma$ distinct labels have capacity 2 each, and the $R_i$ use up *S*. Therefore

$$\sum Y_i \le 2(f - \sigma) - S - (q - 1 - \delta + \xi - Z - E), \qquad 2\sum Y_i \le 2(f - \sigma) - S .$$

If all classes have at most 4 elements, then $E \le 2\sigma$ and the first bound gives the first inequality in (24). Otherwise *σ* ≥ 4 and the second bound gives the second one. ∎

**Lemma 5A (after QLY 9.2 and P20, Section 10).** Let *r* ≥ 3 and let all *f* free colours be active. Let *w* be an atom with *j* = 2 counted in $Y_i$. Then colour *i* has exactly one representative, its label $D_i$ is in a free colour *i′* that also has exactly one representative, and the labels of *w* are $D_i$ and $D_{i'}$, which are different.

*Proof.* By (D) the atom *w* uses the labels of all representatives of *i*, and these are in free colours other than *i*. They are not main blocks, since *w* is counted. Let *R* be a representative of *i* with label *D* in colour *i′*, and let *R′* be any representative of *i′*. As $D \ne M_{i'}$, the atoms *R* and *R′* can meet only in $M_i$. So *w* does not meet *R′* in colour *i*, nor in colour *i′*, where *w* is at *D* and *R′* is centred in $M_{i'}$. So *w* uses the label of *R′*, which is not in colour *i′* and hence differs from *D*. Different representatives of *i′* have different labels, and *w* has only two labels. So *i′* has exactly one representative, and its label is the second label of *w*.

Suppose *i* has two representatives, with labels *D′* in colour *i′* and *D′′* in colour *i′′*. Both are labels of *w*, so they are its only labels and $i' \ne i''$. By what was just shown $D_{i'}$ is a label of *w* outside colour *i′*, so $D_{i'} = D''$, and in the same way $D_{i''} = D'$. Neither is a main block. In colour *i′* the atom $R_{i'}$ is in $M_{i'}$ and $R_{i''}$ is at *D′*, so they do not meet there. The same holds in colour *i′′*. In every other colour both are leaves. This is a contradiction. ∎

## 5. Costs and prices

This section follows QLY 23.2, 23.3, 22.1, 23.4 and 24.2 and P20, Section 4. The test (28) is new.

**Costs.** Let *r* ≥ 1 and fix *τ*. For an ordinary atom of index *j* let $\psi_j \ge 0$ be the maximum of 0 and of $-\tilde G_x$ over all integers $k', l, b', e' \ge 0$ with $k' + l = j$, $b' + e' \le k'$. Put

$$p_1 = \psi_1, \qquad v = \max_{j \ge 2} \psi_j, \qquad w = \max_{j \ge 3} \psi_j .$$

Let *h* be the minimum of 1 and of all $\tilde G_x$ with *m* ≥ 3, and *γ* the minimum of *h* and of all $\tilde G_x$ with *m* = 2, $k' + l \ge 1$. In every row with *r* ≥ 1 the program checks $\tilde G_x \ge -2$ for all index choices with *m* ≥ 1 and for those with *m* = 0, $k' + l \ge q - 1$; $\tilde G_x \ge 0$ for *m* ≥ 2; $p_1 \ge v > 0$; and $\tau \ge \sqrt2 - 1$. The choice *m* = 1, $k' = l = 0$ is included; it occurs only for users. For $1 \le f \le q - 2$ it checks *γ* > 0, for $3 \le f \le q - 2$ also $h > v$. Finally, with

$$\kappa = 2q - 8 - \tfrac12(q + f + 1),$$

it checks $\kappa > \max(h, 2v)$ in every row with *r* ≥ 2.

Let *r* ≥ 2 from here on. Let $B_i$ be the total cost of the ordinary atoms centred in *i*, that is, the sum of $u_x$ times an upper bound for $-G_x$. Let *X* be the mass of all ordinary atoms, $D_0$ the mass of all bare doubles and *Z* the mass of the atoms with at least three centres. Users have mass at most $2\delta$ and cost at most 2 per unit; those with three centres have $G_x \ge h$. By (T5), $u(R) < q + f + 1$. So (22) gives, strictly because *ξ* > 0,

$$B(f) + \kappa(\delta + \xi) + \Theta + hZ < \sum_i B_i, \qquad (25)$$

$$B(f) + (\kappa - \gamma)\delta + \kappa\xi + \Theta + \gamma(n_0 - X - D_0)^{+} < \sum_i B_i . \qquad (26)$$

For (26) note that a nonanchor that is not ordinary, not a bare double and not a user has $G_x \ge \gamma$, and that these atoms have mass at least $n_0 + \delta + \xi - X - D_0 - 2\delta$.

The representatives of one colour have mass at most 1. So $\sum B_i \le v(n_0 + \delta + \xi) + (p_1 - v)f$, and (25) gives $(\kappa - v)(\delta + \xi) < (q - 1)v + fp_1 - B(f)$. In every row with $3 \le f \le q - 2$ the program checks

$$(q - 1)v + fp_1 - B(f) < \kappa - v, \quad \text{hence } \delta + \xi < 1 . \qquad (27)$$

**Deletion.** By (1) a main block has $h_B > q - 3$, so it is high and contributes at least $(q - 6)d_B \ge 7t_B$ to *Θ*. We may therefore delete the cost of every ordinary atom that uses the label of a main block and is not a representative; even after this each unit of deleted mass still leaves a gain of at least 5. The ordinary atoms that remain are called counted.

**Refinement by the row.** Let *x* be ordinary with *j* ≤ 2 and $h_x^{+} \ge \lambda > 0$. Then $H_x = 0$, $b_x \le j$, and

$$F(b, \lambda) - F(b, 0) = \bigl((\lambda - \tau\sqrt b)^{+}\bigr)^2/\lambda$$

decreases in *b*. By (H1) the cost bound may be lowered by $((\lambda - \tau\sqrt j)^{+})^2/\lambda$, provided this gain is at most 1; this suffices because all our cost bounds are nonnegative before the gain is subtracted. For *j* = 1 take $\lambda = u_x \le 1$, which is allowed since $D_{xx} = 1$. For *j* = 2 we take *λ* ≤ 2; then the gain is at most $\tfrac12(2 - \tau\sqrt2)^2$, which is at most 1 since $\tau \ge \sqrt2 - 1$. Atoms centred in a giant block need no refinement: by (23) they contribute at least 3, and the amount claimed for an ordinary atom is at most 1. This refinement can be used together with (H3).

So a representative of mass *x* saves $((x - \tau)^{+})^2$ in total. We write

$$M(a) = \max_{0 \le x \le 1} \bigl(ax - ((x - \tau)^{+})^2\bigr),$$

which is 0 for *a* ≤ 0 and is attained at $\min(1, \tau + a/2)$ for *a* > 0. For atoms with *j* = 2 put

$$c = \tau\sqrt2, \qquad \varphi_2(\lambda) = \bigl((\lambda - c)^{+}\bigr)^2/\lambda .$$

This function is increasing and convex.

**Prices.** Let *r* ≥ 3, *f* ≥ 3 and (27) hold. For a colour with *g* groups choose in every group an atom of largest $\psi_j$. In an active colour choose a representative in the main group; then $j_1 = 1$ and all other indices are at least 2, as all representatives are in the main group. In an inactive colour all indices are at least 2. Lemma 4 applies. Let $\pi(g)$ and $\pi'(g)$ be the maxima of the following bounds over all lists allowed by (a) to (d), for an active and for an inactive colour.

*Inactive colour.* $\pi'(1) = v$. For *g* ≥ 2 take the sum of the largest $\min(g, \max(2, 2q - (g-1)r))$ of the numbers $\psi_{j_1}, \dots, \psi_{j_g}$. This is correct, since each group has mass at most 1 and Lemma 2 bounds the total mass.

*Active colour.* $\pi(1) = p_1$. Let *g* ≥ 2. Let $c_1 \ge c_2$ be the two largest of the numbers $\psi_{j_2}, \dots, \psi_{j_g}$, with $c_2 = 0$ if *g* = 2. Let *a* be the total mass, *x* the largest mass and *n* the number of the representatives, and *Y* the mass of the outside groups. Every outside atom shares a label in a free colour with every representative. So it uses all *n* labels of representatives, these are in distinct free colours, $n \le b_0 = \min(j_2, f - 1)$, and $Y \le 2 - x$. The outside groups cost at most $c_1 + (1 - x)c_2$ and the main group at most $v + (p_1 - v)a$.

- If *n* = 1, then $x = a$ and the representative saves $((x - \tau)^{+})^2$. The price is $v + c_1 + c_2 + M(p_1 - v - c_2)$.
- If *n* ≥ 2 and *g* = 2, two members of the outside group meet in their centre block and at two labels at least. So the number in (T1) is at least $2Y$ for each member. Atoms with *j* ≥ 3 cost at most *w*; atoms with *j* = 2 save $\varphi_2(2Y)$. The outside cost is at most the larger of $wY$ and $vY - \tfrac12((2Y - c)^{+})^2$. The second is largest at $2Y = c + v/2$. The price is $p_1 + \max(w, \tfrac12(vc + v^2/4))$.
- If *n* ≥ 2 and *g* ≥ 3, Lemma 3 excludes $j_2 = 2$. With $x \ge a/b_0$ the cost is at most $v + (p_1 - v)a + c_1 + (1 - a/b_0)c_2$, linear in *a*. The price is the larger of $v + c_1 + c_2$ and $p_1 + c_1 + (1 - 1/b_0)c_2$.

Let *P* and *U* be the maxima of $\pi(g)$ and $\pi'(g)$ over $1 \le g \le L$, where $L = \min(q - 1, 1 + \lfloor (2q-1)/r \rfloor)$. An active colour costs at most *P*, an inactive one at most *U*. Deletion only lowers costs.

**All colours active.** Let $4 \le f \le q - 3$ and let all free colours be active. Put $\varepsilon = v - w$ and

$$\beta_1 = \max\bigl(0, \varepsilon - (p_1 - v), \tfrac\varepsilon2 - w\bigr), \qquad \beta_2 = \max\bigl(0, \varepsilon - (p_1 - v), \tfrac\varepsilon2 - \tfrac w2\bigr) .$$

This is impossible if

$$B(f) > fp_1 + \max\bigl((2f - q + 1)w + f\beta_1, (f - 4)w + f\beta_2\bigr) . \qquad (28)$$

*Proof.* Use deletion. Let $a_i$ be the mass of the representatives of colour *i*, *y* the mass of the counted outside atoms with *j* = 2, and *V* the set of the colours with exactly one representative. The other outside atoms cost at most *w*, so the total cost is at most

$$fp_1 - (p_1 - v)\sum_i (1 - a_i) + w\sum_i Y_i + \varepsilon y .$$

By Lemma 5A the outside atoms with *j* = 2 use two different labels of representatives of colours in *V*. These labels have total capacity at most $2\lvert V \rvert$, and the representatives use up $\sum_V a_i$. So $y \le \sum_V (1 - \tfrac12a_i)$. Also $S \ge \sum_V a_i$ in Lemma 5. Insert (24). The terms with $\delta + Z$ cost at most $v(\delta + Z)$, which (25) covers since $\kappa > v$ and $h > v$. In the first case of (24) a colour in *V* changes the bound $fp_1 + (2f - q + 1)w$ by at most $-(p_1 - v)(1 - a_i) - wa_i + \varepsilon(1 - \tfrac12a_i)$. This is linear in $a_i$, so it is at most $\beta_1$. A colour outside *V* changes it by at most 0. The second case is the same with $\tfrac12w$ in place of *w* in the second term. ∎

## 6. External pairs

Two free colours, both with ordinary atoms, are called an external pair if there is an external bare double with these centre colours. This section replaces Section 5 of P20, which follows QLY 24.4. The weight *λ* below and the bound for $X + D_0$ are from there. In Lemma P the bounds $y \le 2 - x$ and $n \le f - 2$ and their proofs are those of QLY 24.4; new is the separate treatment by the number of representatives. The division of case (I) of Lemma 6 is new.

**Two active colours (QLY 24.4).** Let the external pair consist of two active colours *i*, *i′*. A representative has only one label, so Lemma 1 (ii) gives one label that every ordinary atom centred in *i* or *i′* uses. Their mass is at most 2, and by (D) each colour has one representative. So the two colours cost at most

$$A = 2v + 2M(p_1 - v) .$$

**Lemma P.** Let *f* ≥ 3 and let the external pair consist of an active colour *i* and an inactive colour *i′*. Then the two colours cost together at most the maximum $A_1$ of the numbers

$$3v + (p_1 - 2v)^{+}, \quad p_1 + v, \quad p_1 + \tfrac32w + \vartheta, \quad v + 2w + \vartheta, \quad p_1 + \bigl(2 - \tfrac1{f-2}\bigr)w,$$

where $\vartheta = \tfrac23(\varepsilon c + \tfrac14\varepsilon^2)$ and $\varepsilon = v - w$. For *f* = 3 the first two numbers suffice.

*Proof.* Let *a* be the total mass, *x* the largest mass and *n* the number of the representatives of *i*. By Lemma 1 (ii) every ordinary atom of *i′* uses the label of every representative of *i*, and by (D) so does every outside atom of *i*. Let *y* be the total mass of these atoms of both kinds; so $y \le 2 - x$. The main group costs at most $v + (p_1 - v)a \le p_1$. If *y* ≤ 1, the cost is at most $p_1 + v$. Let *y* > 1.

Suppose first that colour *i* has an outside atom. It uses each of the *n* labels, so these are in distinct free colours, not *i*, and not *i′* because atoms centred in *i′* use them. If *i* has no outside atoms, then *i′* has two groups. All its ordinary atoms use the *n* labels; if one of them were in an anchored colour, that anchor would have to be in two different blocks of colour *i′*. So in both cases $n \le f - 2$.

*One representative.* Then $x = a$ and the cost is at most $v + (p_1 - v)a + v(2 - a) \le 3v + (p_1 - 2v)^{+}$. This is the only case for *f* = 3.

*Three or more.* All atoms counted in *y* have *j* ≥ 3. As $x \ge a/n$, the cost is at most $v + (p_1 - v)a + w(2 - a/n)$. This is linear in *a*, so it is at most $v + 2w$ or $p_1 + (2 - \tfrac1n)w$.

*Two.* An atom counted in *y* with *j* = 2 has exactly the two labels of the representatives. By (D) there is at most one such atom in each of the colours *i*, *i′*. Let $u_1, u_2 \ge 0$ be the masses and $\mu = u_1 + u_2$. By (T1) the number $h^{+}$ of the first is at least $2u_1 + u_2 = u_1 + \mu$, that of the second at least $u_2 + \mu$. With $\lambda_a = \min(2, u_a + \mu)$ they save $\sum u_a\varphi_2(\lambda_a)$. So the atoms counted in *y* cost at most $wy + \varepsilon\mu - \sum u_a\varphi_2(\lambda_a)$, and we claim

$$\varepsilon\mu - \sum u_a\varphi_2(\lambda_a) \le \vartheta . \qquad (29)$$

If both $u_a + \mu \le 2$, then by convexity, monotonicity and $\sum u_a(u_a + \mu) \ge \tfrac32\mu^2$ the sum is at least $\mu\varphi_2(\tfrac32\mu) = \tfrac23((\tfrac32\mu - c)^{+})^2$. The left side of (29) is then at most $\tfrac23(\varepsilon s - ((s - c)^{+})^2)$ with $s = \tfrac32\mu$, and the maximum over *s* is *ϑ*. If some $u_a + \mu > 2$, then $\mu > 1$, and the sum is at least $(2 - \mu)\varphi_2(2) + (2\mu - 2)\varphi_2(\mu)$. In every row where Lemma P is used with *f* ≥ 4 the program checks that $\varepsilon\mu$ minus this number is at most *ϑ* for all *μ* in $[1, 2]$; it uses 20 intervals and monotonicity on each. This proves (29). As $y \le 2 - \tfrac12a$, the total cost is at most $v + (p_1 - v)a + w(2 - \tfrac12a) + \vartheta$, again linear in *a*. ∎

**Lemma 6 (after QLY 24.4 and P20, Lemma 6).** Let $4 \le f \le q - 3$, let every free colour contain ordinary atoms, and let $d < f$ be the number of active colours, $s = f - d$. For $0 \le \lambda \le \gamma$ put $J(\lambda) = \max_g(\pi(g) + \lambda g)$ and $J'(\lambda) = \max_g(\pi'(g) + \lambda g)$. For integers $e, a, b$ and a number *c* let $\mathcal T(e; a, b; c)$ be the maximum over *λ* of

$$B(f) + \lambda\bigl(n_0 - e - (a + b)L\bigr) - (d - a)J(\lambda) - (s - b)J'(\lambda) - c .$$

The model does not exist if the following numbers are positive, where those with $a > d$ or $b > s$ are left out:

(0) $\mathcal T(\tbinom s2; 0, 0; 0)$;

(I) if *d* ≥ 2: $\mathcal T(1 + \tbinom{f-2}2; 2, 0; A)$, $\mathcal T(\tbinom f2; 3, 0; 2p_1)$ and $\mathcal T(\tbinom f2; 2, 1; 2p_1)$;

(II) if *d* ≥ 1: $\mathcal T(\tbinom f2 - \tbinom d2; 1, 1; A_1)$.

*Proof.* Let $g_i$ be the number of groups of colour *i* and let *e* be the number of external pairs. An ordinary group and the bare doubles centred in its block have mass at most 1 together. By Lemma 1 every other bare double is external, with mass at most 1 for each pair. So $X + D_0 \le \sum g_i + e$. As $\gamma y^{+} \ge \lambda y$ for all real *y*, (26) gives

$$B(f) + \lambda(n_0 - e) < \sum_i (B_i + \lambda g_i) . \qquad (30)$$

A colour contributes at most $J(\lambda)$ or $J'(\lambda)$ on the right. If *a* active and *b* inactive colours cost together at most *c*, they contribute at most $c + \lambda(a + b)L$. So (30) is false if $\mathcal T(e'; a, b; c) > 0$ for some $e' \ge e$.

*Case (I): two active colours i, i′ form an external pair.* Suppose there is another external pair containing one of them, say *i* and a third colour *i′′*. Let *D* be the label of the representative of *i*. By Lemma 1 (ii) and as above, all ordinary atoms centred in *i*, *i′* or *i′′* use *D*. So they have mass at most 2 and cost at most $2p_1$, and $e \le \tbinom f2$. The colour *i′′* is active or inactive; these are the last two numbers in (I). If there is no such pair, all other external pairs are among the other $f - 2$ colours, and $e \le 1 + \tbinom{f-2}2$.

*Case (II): no two active colours, but an active and an inactive colour form an external pair.* Then $e \le \tbinom f2 - \tbinom d2$, and Lemma P applies.

*Case (0): no external pair contains an active colour.* Then $e \le \tbinom s2$. ∎

The program takes the maximum over the 17 values $\lambda = a\gamma/16$. Without looking at pairs, (25) gives the simple test of QLY 24.4

$$B(f) > dP + sU . \qquad (31)$$

## 7. The payment lemma

This section is P20, Section 6, for more general situations. As noted there, the function *φ* occurs in QLY (30.3). New here are the colours with one group and the counts (32), (37) and (38). Let $1 \le f \le 9$. Let *g* be a free colour without ordinary atoms, and let every other free colour have ordinary atoms. Let *s′* be the number of the other free colours that have exactly one group, and for such a colour *i* let $G_i$ be the block of the group. By Lemma 1 (i) a bare double with an anchored centre colour has its other centre colour equal to *g*, or to a colour *i* with one group, and then it is centred in $G_i$.

For a centre block *Φ* of colour *g* let $\mathcal R_\Phi$ be the set of bare doubles centred in *Φ* whose other centre colour is anchored. Let $r_\Phi$ be its mass and $A_\Phi$ the set of these anchored colours. For each *α* in $A_\Phi$ the anchor $U_\alpha$ is a leaf of *Φ*, by Lemma 1 (i). Call *Φ* bad if $A_\Phi$ has exactly one element *α* and $\mathcal R_\Phi$ has centres in at least two blocks of colour *α*. Otherwise *Φ* is good.

For *y* in $\mathcal R_\Phi$ and *α* in $A_\Phi$ let $C_\alpha(y)$ be the block of *y* in colour *α*. Let $c(y)$ be the mass of the atoms centred in *Φ* but not in $\mathcal R_\Phi$, plus the sum, over all *α* in $A_\Phi$ with $C_\alpha(y) \ne P_\alpha$, of the mass of the atoms centred in $C_\alpha(y)$ but not in $\mathcal R_\Phi$.

**Lemma 7 (P20, Lemma 7).** (i) If *Φ* is good, then $h_y^{+} \ge 1 - c(y)/2$ for every *y* in $\mathcal R_\Phi$. (ii) If colour *g* has at least *n* ≥ 1 centre blocks, *b* ≥ 1 of them bad, then

$$b(q + 2) + 4(n - b)^{+} < 4q . \qquad (32)$$

*Proof.* (i) Suppose first that *y* is in $P_\alpha$ for some *α* in $A_\Phi$. Then *y* meets $U_\alpha$ in $P_\alpha$ and in *Φ*, so $D_{yU_\alpha} \ge 1$, and since $\bar u$ is 1 at the anchor, $h_y^{+} \ge 1$.

Otherwise every $C_\alpha(y)$ with *α* in $A_\Phi$ is a nonanchor centre block: *y* has no Q role, so it lies in no pure block. Let $v_\alpha$ be the mass of the members of $\mathcal R_\Phi$ that are centred in $C_\alpha(y)$ in colour *α*. Each such member other than *y* meets *y* in *Φ* and in $C_\alpha(y)$, and $D_{yy} = 1$. Members belonging to different *α* are different atoms. So the first sum in (T1) is at least $\sum v_\alpha$. The second sum contains *Φ* and all the $C_\alpha(y)$. The centres of *Φ* have mass $r_\Phi$ plus a part of $c(y)$, those of $C_\alpha(y)$ have mass $v_\alpha$ plus a part of $c(y)$, and the parts add up to $c(y)$. Therefore

$$h_y^{+} \ge \sum_\alpha v_\alpha + \tfrac12(1 - r_\Phi) + \tfrac12\sum_\alpha (1 - v_\alpha) - \tfrac12c(y) = \tfrac12(1 - r_\Phi) + \tfrac12\sum_\alpha (1 + v_\alpha) - \tfrac12c(y).$$

If $A_\Phi$ has two elements or more, the first two terms add up to at least 1. If it has one element, then $v_\alpha = r_\Phi$ because *Φ* is good, and they add up to exactly 1.

(ii) Let *Φ* be bad, and let $y_1, y_2$ in $\mathcal R_\Phi$ be centred in different blocks $A_1, A_2$ of colour *α*. By (1), $n_{A_1} + n_\Phi > q + 1 + \xi$, and the same holds for $A_2$. Also $n_{P_\alpha} \ge q + \xi$ by (6). The three blocks of colour *α* are disjoint, so $2(q + 1 + \xi - n_\Phi) + q + \xi < 2q + \xi$, that is $n_\Phi > \tfrac12(q + 2) + \xi$. All other centre blocks have mass at least $2 + \xi$. Adding up, $\tfrac b2(q + 2) + 2(n - b)^{+} + \max(n, b)\xi < 2q + \xi$. ∎

Let $\beta_g(n)$ be the largest number *b* ≥ 0 of bad blocks allowed by (32) for a colour with at least *n* centre blocks. It decreases in *n*, and $\beta_g(n) \le 3$ since $4(q + 2) > 4q$. Put $\beta_g(0) = 3$.

**From rows to payments.** For a bare double $k' = l = 0$, so $b_x = 1$, $H_x = 0$, $C_x = -2\tau$. If it is not centred in a giant block, (H1) allows us to use

$$\varphi(\lambda) = F(1, \lambda) - 2\tau = \bigl((\lambda - \tau)^{+}\bigr)^2/\lambda, \qquad 0 \le \lambda \le h_x^{+},$$

which is increasing and convex. For $0 < p \le 1 - z$ its tangent of slope *p* touches at $\tau/\sqrt{1 - p} \le 1$, and this gives

$$\varphi(\lambda) \ge \beta(p) - p(1 - \lambda), \qquad \beta(p) = p - 2\tau + 2\tau\sqrt{1 - p}. \qquad (33)$$

For *λ* ≤ 0 the right side is at most 0, so there we use $\varphi(0) = 0$. Let $\nu(p)$ be the minimum of 1 and of all $\tilde G_x - mp/2$ over the index choices with *m* ≥ 2 other than *m* = 2, $k' = l = 0$. Put $\mu_p = \min(\beta(p), \nu(p))$.

Let $\mathcal R$ be the union of the $\mathcal R_\Phi$, and *O* the mass of the atoms with *m* ≥ 2 that are neither bare doubles nor users. Let $\mathcal E$ be a set of blocks of colour *g*, called excluded, with the following property: if a bare double has centre colours *g* and *i*, both free, then its block of colour *g* is in $\mathcal E$, unless colour *i* has one group and the bare double is centred in $G_i$. Let $\mathcal R'$ be the part of $\mathcal R$ centred in good blocks of colour *g* outside $\mathcal E$.

**Lemma 8 (payment; after P20, Lemma 8).** Let $0 < p \le 1 - z$ with $\mu_p > 0$. If $B_i$ is the total cost of the ordinary atoms centred in *i*, computed with any of the refinements above, then

$$B(f) + \Theta + 15\delta + \beta(p)u(\mathcal R') + \nu(p)O < \sum_i B_i + \tfrac p2s' . \qquad (34)$$

*Proof.* Use (22) with the values allowed by (H1) and (H2); in particular an atom with *m* ≥ 2 that is not centred in a giant block is counted with $\tilde G_x$, not with $\min(1, \tilde G_x)$. By Lemma 7 and (33) each *y* in $\mathcal R'$ that is not centred in a giant block contributes at least $\beta(p) - \tfrac p2 c(y)$ per unit mass. We distribute the loss $\tfrac p2\sum u_y c(y)$ over the atoms counted in $c(y)$. An atom *x* centred in *Φ* is charged for this role only by $\mathcal R_\Phi$, so by at most $p/2$ per unit of its mass. An atom *x* centred in a block *C* of the anchored colour *α* is charged for this role only by some $\mathcal R_\Phi$ with $U_\alpha$ in *Φ*. There is only one such block *Φ* of colour *g*, so again the charge is at most $p/2$. Hence an atom with *m* centres is charged at most $mp/2$ per unit, and only for centre roles in *g* or in anchored colours.

Which atoms are charged? No atom of $\mathcal R$: if it is centred in *Φ* it belongs to $\mathcal R_\Phi$; if it is centred in $C_\alpha(y)$ with *y* in $\mathcal R_\Phi$, then $U_\alpha$ is in its block of colour *g* and in *Φ*, so it belongs to $\mathcal R_\Phi$. No ordinary atom, since *g* has none and ordinary atoms are centred in free colours. No anchor, since $P_\alpha$ is never one of the blocks used. A bare double outside $\mathcal R$ is charged only if it is centred in $G_i$ for a colour *i* with one group and its other centre colour is *g* or anchored. It is then charged for one role only, at most $p/2$ per unit, and it contributes at least 0. For each *i* these bare doubles have mass at most 1. So they cost at most $\tfrac p2s'$ in total. All other charged atoms are users or counted in *O*. The latter contribute at least $\nu(p)$ each after the charge.

An atom centred in a giant block contributes, by (23), at least 3 per unit after a charge of at most $mp/2$. This is more than all the amounts claimed. Indeed $\beta(p) \le p < 1$ and $\nu(p) \le 1$. For an ordinary atom the amount claimed is the negative of its cost bound. That bound is a number at least 0, lowered by at most 1 by the refinement; so the amount is at most 1. In Section 8 we use once cost bounds that may be negative, but not below $-2$; there the amount is at most $2 + (1 - \tau)^2 < 3$. Uncharged bare doubles outside $\mathcal R'$ contribute at least 0.

Users have mass at most $2\delta$. A user contributes at least $-2 - p \ge -3$ after the charge: this is clear for *m* = 1, for *m* ≥ 2 it is at least $\nu(p)$ or, for the index choice *m* = 2, $k' = l = 0$, at least $-p$. So users cost at most $6\delta$. In (22) the coefficient of *δ* is at least $2q - 4 - \tfrac12(q + f + 1)$, so at least 21 for *f* ≤ 9, and the coefficient of *ξ* is positive. ∎

Counting mass: *X*, all bare doubles, *O* and the users make up $u(R) = n_0 + \delta + \xi$, so

$$O + D_0 + X > n_0 - \delta . \qquad (35)$$

If $u(\mathcal R') + O \ge M_0 - \delta$, then for every *p* as in Lemma 8, because $\mu_p \le 1$,

$$B(f) + \Theta + \mu_pM_0 < \sum_i B_i + \tfrac p2s' . \qquad (36)$$

Write $\Pi(M_0, s')$ for the maximum of 0 and of all numbers $\mu_pM_0 - \tfrac p2s'$ with $\mu_p > 0$, over the 40 values of *p* for which $\sqrt{1-p}$ is one of the equally spaced numbers from *τ* to $1 - (1 - \tau)/40$. Then (25) and (36) show that the model is impossible if $B(f) + \Pi(M_0, s') \ge \sum B_i$.

**Units of payment.** Let *r* ≥ 3, *f* ≥ 3 and (27) hold, so that $\delta + \xi < 1$. Suppose there is no external pair. Let *C* be the set of the free colours other than *g* with at least two groups; colour *i* in *C* has $g_i$ groups. Put $k_i = 2$ if $g_i = 2$ and $k_i = 1$ if $g_i \ge 3$. Then $\lvert C \rvert + s' = f - 1$.

By assumption a bare double with two free centre colours other than *g* is centred in the block of a group. Consider a bare double *y* with centre colours *g* and *i*, not centred in the block of a group of *i*, or for *i* in *C* any bare double with these centre colours. If *i* is in *C*, take one ordinary atom in each group. In colour *i* the atom *y* misses all but at most one of them, so its block of colour *g* contains all but at most one of them. So for $g_i = 2$ there are at most 2 such blocks of colour *g*, and for $g_i \ge 3$ only one, because two blocks as described have a common atom. If *i* has one group, take one ordinary atom of it; *y* misses it in colour *i* and is in its block of colour *g*. We exclude all these blocks. There are at most $\sum k_i + s'$ of them, and $\mathcal E$ has the property required above.

The ordinary atoms and the bare doubles centred in blocks of groups have mass at most $\sum g_i + s'$. All other bare doubles are in $\mathcal R$ or centred in an excluded block. The centres of one block have mass at most 1. So with

$$U_0 = n_0 - \sum_{i \in C} (g_i + k_i) - 2s'$$

and the number *b* of bad blocks, $u(\mathcal R') + O \ge U_0 - b - \delta$. On the other hand the bare doubles centred in *g* have mass more than $n_0 - \sum g_i - s' - O - 1$. So with the integer $K = n_0 - 1 - s' - \sum g_i$ colour *g* has more than $K - O$ centre blocks. If *O* lies between the integers *o* and $o + 1$, these are at least $K - o$, and at least $K - o + 1$ if $O = o$. As $\beta_g$ decreases, in all cases $u(\mathcal R') + O \ge M_0 - \delta$ with

$$M_0 = \min_{o \ge 0} \max\bigl(o, U_0 - \beta_g((K - o)^{+})\bigr), \qquad (37)$$

the minimum over integers. Hence, if there is exactly one free colour without ordinary atoms and no external pair, the model is impossible if for all choices of $s'$ and of the numbers $g_i$ between 2 and *L*

$$B(f) + \Pi(M_0, s') > s'p_1 + \sum_{i \in C} \max\bigl(\pi(g_i), \pi'(g_i)\bigr) . \qquad (38)$$

The proof continues on the page [Twenty-one and twenty-two colours: the cases](proof-cycles-twenty-one-colours-cases.md).
