# Long even cycles in four colours, second page: the list of the optimal decks

Worked out with the help of an AI assistant. No human expert has read this proof.

This page belongs to [Long even cycles in four colours: the exact value for large n](proof-cycles-four-colours-exact.md), called the first page here. It proves Theorem 2 of that page:

**Theorem 2.** Every deck for four colours of weight 6 is the plane or one of the paired stars, up to the names of the colours and labels.

Sections 1 and 2 reduce this by hand to a finite search. Sections 3 and 4 describe the search and its result, Section 5 says how to check it. The method is that of the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md), called [F], where the bound 6 is proved. There a counterexample has weight more than 6. Here it has weight exactly 6, so the inequalities have to be strict where possible, and the search ends at the decks of the list.

## 1. What is used

The words card, label, value, hub, half, zero, meet, legal, load, deck and weight are those of the first page, also for other numbers of colours. Let $M(s)$ be the largest weight of a deck with $s$ colours. (More precisely the supremum.) We use

(13) $M(1)=2,\quad M(2)\le 3,\quad M(3)\le 4,\quad M(4)\le 6.$

The first one is clear: with one colour all cards have the same label and values $\ge\frac12$. The others are in Theorem 3 and Section 3 of [F]. They also follow from known or claimed values of Ramsey numbers, by the remark on the first page: $M(2)\le 3$ from the theorem of Faudree, Schelp and Rosta, $M(3)\le 4$ from that of Figaj and Łuczak, and $M(4)\le 6$ from that of Qiao, Lu and Ying.

*Fewer colours.* Let $D$ be a set of $d\ge 1$ colours and $Q$ a set of cards of a deck that have the value 0 in all colours outside $D$. Any two of them meet in a colour of $D$, and each has a value $\ge\frac12$ in $D$. So, restricted to $D$, they form a deck with $d$ colours (cards that become equal are joined, and their weights are added). So

(14) the cards of a deck that have the value 0 in all colours outside $D$ have together a weight of at most $M(|D|)$.

We also use Lemma 1 and statement (3) of the first page. For a deck $S$ of the list they say: all labels of $S$ have load 1, and if a legal set $P\supseteq S$ carries weights $w\ge 0$ of sum 6 with loads at most 1, then $w$ is the system of weights of $S$ and is 0 outside $S$. Moreover:

(15) Let $K$ be a label of a deck $S$ of the list, and join two cards with this label by a line if they meet only in the colour of $K$. Then any two cards with the label $K$ are connected by such lines, and there are at least two such cards.

Indeed, two different cards of $S$ meet in exactly one colour. At a label of the plane there are three cards, and any two of them meet there. At $K(i,e)$ the hub meets both zeros there. At $P_i$ the two cards meet there.

## 2. A smallest deck outside the list

Suppose that Theorem 2 is false. Among all decks of weight 6 that are not on the list choose one, $(P,w)$, for which

(number of cards, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. Here every entry of every card counts, and all weights are positive. We call it *the smallest deck* and keep it fixed in this section. So **every deck of weight 6 with a smaller quadruple is on the list.** When a change makes two cards equal, we always join them and add their weights; then the number of cards falls.

For a label $K$ let $H_K,Q_K,I_K$ be the total weights of its hubs, halves and zeros. So the load is $H_K+\frac12Q_K$, and

(16) $2H_K+Q_K\le 2,\quad H_K\le 1.$

**Lemma 2.** If $K$ has a hub, then $H_K+Q_K+I_K\gt 2$, and so $I_K\gt H_K$.

*Proof.* Suppose $H_K+Q_K+I_K\le 2$. Change all values at $K$ to 1/2. All cards with the label $K$ now meet there, the load of $K$ is at most 1, and nothing else changes. So we get a deck $S$ of weight 6, with fewer cards or with the same number of cards and fewer hubs. So $S$ is on the list. The label $K$ of $S$ has only halves.

For a card $a$ of $S$ with the label $K$ let $G_a$ be the set of the cards of $P$ that became $a$. They differ from $a$ only in the value at $K$, and their weights add up to $w^S_a$. If $a$ and $b$ meet only in the colour of $K$, then a card of $G_a$ and a card of $G_b$ have values at $K$ with a sum $\ge 1$, because in the other colours nothing has changed.

If $S$ is the plane, then $K$ has three cards $a,b,c$ of weight 2/3, and any two meet only there. If some card of $G_a$ had the value 0 at $K$, then all cards of $G_b$ and $G_c$ would be hubs, and the load would be at least $\frac43$. So no value is 0, and the same for $b$ and $c$. So all values are $\ge\frac12$, and as the total weight at $K$ is 2 and the load at most 1, all are 1/2. But $K$ has a hub in $P$, a contradiction.

If $S$ is one of the paired stars, then $K$ is a label $P_i$ with the values 1/2, 1/2, and it has two cards $a,b$ of weight 1. The values at $K$ of a card of $G_a$ and a card of $G_b$ have a sum $\ge 1$. The load is at most 1. So the average value in $G_a$ and the average value in $G_b$ have a sum of at most 1, and so all these sums are exactly 1. So the value is constant on $G_a$ and on $G_b$, and each of these sets has one card. As $K$ has a hub, the two values are 1 and 0. So $P$ is one of the paired stars and is on the list, a contradiction.

The last statement follows by subtracting $2H_K+Q_K\le 2$. ∎

**Lemma 3.** Two different labels of the same colour have loads with a sum greater than 1.

*Proof.* Otherwise make them one label. This gives a deck $S$ of weight 6 with fewer cards, or with the same numbers of cards, hubs and halves and fewer labels. So $S$ is on the list. Let $M$ be the new label. Let $a$ and $b$ be cards of $S$ with the label $M$ that meet only in the colour of $M$. Every card of $P$ that became $a$ meets every card of $P$ that became $b$, and it does so in the colour of $M$. So they have the same label in $P$. By (15) all cards of $P$ that have got the label $M$ had the same label before. This is a contradiction. ∎

**Lemma 4.** No deck of the list is contained in $P$.

*Proof.* If $S\subseteq P$ is a deck of the list, then by (3) the weights $w$ are 0 outside $S$. All weights are positive, so $P=S$. But $P$ is not on the list. ∎

**Lemma 5 (partners).** Let $x\in P$ and $x_c\gt 0$. If $x_c=\frac12$, suppose that $x$ has another positive value. Then $P$ contains a card $y\ne x$ with the same label in the colour $c$ and with $y_c=1-x_c$ such that $x$ and $y$ meet in no colour other than $c$. We call $y$ a *partner* of the entry $c$ of $x$.

*Proof.* Lower $x_c$ by 1/2. No load grows, and $x$ still has a value $\ge\frac12$. Suppose that the new set is legal (after joining $x$ with an equal card, if there is one). Then it is a deck $S$ of weight 6. It has fewer cards, or fewer hubs, or as many hubs and fewer halves. So $S$ is on the list. But the load of the label of $x$ in the colour $c$ has become smaller than 1, while all loads in $S$ are equal to 1. This is a contradiction. So some $y\in P$, $y\neq x$, does not meet the changed card. As $y$ met $x$, they met only in the colour $c$, and $x_c+y_c=1$. ∎

For cards $x,y$ let $t(x,y)$ be the number of colours in which they meet, where $t(x,x)$ is the number of positive values of $x$. Put $E(x)=\sum_{y\in P}w_y(t(x,y)-1)$; the term $y=x$ is included. So $E(x)\ge w_x(t(x,x)-1)\ge 0$. In the colour $c$, with the label $K$, the card $x$ meets cards of total weight $H_K+Q_K+I_K$, $H_K+Q_K$ or $H_K$ if $x_c$ is 1, 1/2 or 0. The sum over the four colours is

(17) $\sum_{y\in P}w_yt(x,y)=6+E(x).$

**Lemma 6.** A card without a hub has at most one zero.

*Proof.* Let $x$ have no hub, and let $z$ be the number of its zeros. By (16) a half contributes at most $H_K+Q_K\le 2$ to (17) and a zero at most 1. So $6+E(x)\le 2(4-z)+z=8-z$. So $z\le 2$. If $z=2$, then $E(x)=0$. But then $x$ has two positive values, so $E(x)\ge w_x\gt 0$. ∎

**Lemma 7.** Let $\mathrm{hub}(x)$ be the number of hubs of $x$, and let $\mathrm{sl}(x)$ be the sum of $2-H_K-Q_K$ over the labels $K$ at which $x$ is a half. Then

$$\sum_xw_x(2-\mathrm{hub}(x)-E(x)-\mathrm{sl}(x))=\sum_K\bigl(H_K(1-H_K-Q_K)+2I_K(1-H_K)\bigr)\ \ge\ \sum_KH_K(3-3H_K-Q_K).$$

*Proof.* Multiply (17) by $w_x$ and add over $x$. This gives $36+\sum w_xE(x)=\sum_K((H_K+Q_K)^2+2H_KI_K)$. Moreover $24=\sum_K(H_K+Q_K+I_K)$, $\sum w_x\mathrm{hub}(x)=\sum_KH_K$ and $\sum w_x\mathrm{sl}(x)=\sum_KQ_K(2-H_K-Q_K)$. The left side of the lemma is $12=2\cdot 24-36$ minus the three sums of $w_x\mathrm{hub}(x)$, $w_xE(x)$ and $w_x\mathrm{sl}(x)$. So it is the sum over $K$ of

$$2(H_K+Q_K+I_K)-(H_K+Q_K)^2-2H_KI_K-H_K-Q_K(2-H_K-Q_K),$$

and this is $H_K-H_K^2-H_KQ_K+2I_K-2H_KI_K$. For the inequality use $I_K\ge H_K$ at a label with a hub (Lemma 2) and $H_K\le 1$. At a label without a hub the middle is $2I_K\ge 0$ and the right side is 0. ∎

**Lemma 8 (the root).** Suppose that every card of $P$ without a hub has only halves, and that $P$ has a card with a hub. Then $P$ contains a card $x$ with exactly one hub, say at the label $K$, and with at least one zero, such that

(18) $\sum_{y\in P}w_yt(x,y)-\sum_L(H_L+Q_L)-3H_K-Q_K\le 4-2a.$

Here $a$ is the number of halves of $x$, and $L$ runs over the labels of these halves.

*Proof.* If $x$ has only halves, then (17) says $6+E(x)=8-\mathrm{sl}(x)$. So these cards contribute 0 to the left side in Lemma 7. The right side there is the sum of $w_x(3-3H_K-Q_K)$ over all cards $x$ and all their hubs $K$. So some card $x$ with a hub satisfies

$$2-\mathrm{hub}(x)-E(x)-\mathrm{sl}(x)\ \ge\ \sum(3-3H_K-Q_K)\ \ge\ 0,$$

where the sum is over the hubs $K$ of $x$; it is $\ge 0$ because $3-3H_K-Q_K=(2-2H_K-Q_K)+(1-H_K)$. If $x$ had two hubs, then $E(x)=0$; but $E(x)\ge w_x\gt 0$ for a card with two positive values. So $x$ has exactly one hub, and $E(x)+\mathrm{sl}(x)+3-3H_K-Q_K\le 1$. Insert $E(x)$ from (17) and $\mathrm{sl}(x)=2a-\sum_L(H_L+Q_L)$. This is (18).

Suppose that $x$ has no zero. Then $a=3$, and the first sum in (18) is $H_K+Q_K+I_K+\sum_L(H_L+Q_L)$. So (18) says $I_K-2H_K\le-2$, that is, $I_K\le 2H_K-2\le 0$. But $I_K\gt H_K\gt 0$ by Lemma 2. ∎

## 3. The search

We write a card by its values, with h for 1/2. By Lemmas 6 and 8 the smallest deck contains, up to the order of the colours, one of the following cards, called its *root*:

- hhh0;
- or, if it has no card with the values h, h, h, 0 in any order, a card 1000, 1h00 or 1hh0 with the inequality (18);
- or, if it has neither a hub nor a card hhh0, the card hhhh. Then all its cards are hhhh.

**Nodes.** At a node of the search tree there is a list $F$ of cards that are assumed to be in $P$, the root first. The labels of the cards in $F$ have names. A *pattern* gives every colour a value and a label, which is either a name or the sign * for some label without a name. Every card of $P$ has exactly one pattern. The node has a list $A$ of the patterns that are still possible for the cards of $P$. At the root it consists of all patterns that have a positive value, meet the root at a named label, and are allowed by Lemma 6 and by the case: for the roots with a hub no card hhh0 is allowed, and for the root hhhh only cards with four halves are allowed.

**Branching (B).** Take a pattern $y$ in $A$. In the first branch $P$ contains a card of the pattern $y$. This card joins $F$, its labels without a name get names, and the patterns in $A$ are refined: in each colour with a new name a pattern with the label * is replaced by two patterns, one with the new name and one with *. Of the refined patterns only those are kept that meet the new card at a named label. When this branch is closed, $y$ is deleted from $A$, together with all images of $y$ under the permutations of the colours, combined with renamings of the labels, that fix every card of $F$.

*Why this is right.* Let $\mathcal D$ be the set of the patterns deleted so far by this rule, at the node and above it. Call a deck *smallest* if it has weight 6, is not on the list, and has the quadruple of $(P,w)$; all lemmas of Section 2 hold for each of them. A closed branch means: no smallest deck contains $F$ and the new card and avoids $\mathcal D$. Let a smallest deck $P$ contain $F$, avoid $\mathcal D$, and contain a card of the pattern $\sigma(y)$, where $\sigma$ fixes the cards of $F$. Then the image of $P$ under the inverse of $\sigma$ is again a smallest deck. It contains $F$ and a card of the pattern $y$, and (18) holds for the root, because $\sigma$ fixes the root. It also stays in the case of the root, because the conditions "no card hhh0" and "only cards hhhh" do not depend on the order of the colours. It also avoids $\mathcal D$: the sets deleted before at this node are unions of orbits of the same group, and those deleted above are unions of orbits of a larger group, because $F$ was smaller there. So this case was excluded in the first branch. The deletions by the rules X and E below hold for every smallest deck that contains $F$ and avoids $\mathcal D$, so they do not disturb this argument.

**Partners (X).** By Lemma 5 every positive entry of a card in $P$ needs a partner in $P$, except a half of a card whose other values are all 0. A pattern $z$ can be a partner of the entry $c$ of a pattern $y$ if $z$ has the same label (a name or *) and the value $1-y_c$ in the colour $c$, and if there is no other colour in which $y$ and $z$ have the same named label and values with a sum $\ge 1$. If no pattern in $A$ can be a partner of some entry of a pattern that needs one, this pattern is deleted. This is repeated as long as possible. If a pattern of a card of $F$ is deleted, the node is closed.

**Inequalities.** The unknowns are the total weights $w_j\ge 0$ of the patterns $j$ in $A$. Their sum is 6. The following inequalities hold for the smallest deck. Those marked "strict" hold with $\lt$ or $\gt$.

| name | inequality | reason |
|---|---|---|
| L | the load of a named label is at most 1 | deck |
| T | $H+Q+I\gt 2$ for a named label at which a card of $F$ has a hub (strict) | Lemma 2 |
| Q | $H-I\le 0$ for a named label, strict if a card of $F$ has a hub there | Lemma 2 |
| U | $H-I\le 0$, summed over all labels of one colour without a name | Lemma 2 |
| R | the loads of two named labels of one colour have a sum greater than 1 (strict) | Lemma 3 |
| M | for a set of $d$ colours, $1\le d\le 3$, the cards with the value 0 in these colours have a weight of at most $M(4-d)$, with the bounds 2, 3, 4 for $M(1),M(2),M(3)$ | (14) |
| O | the inequality (18) for the root, only for the roots with a hub | Lemma 8 |

**Ends of branches (P).** A certificate gives some of these inequalities positive integers as multipliers. Write all of them with the sign $\le$ or $\lt$, multiply and add. Let $m$ be the smallest coefficient of a pattern of $A$ in the sum and $r$ the right side. If $m\ge 0$, then $6m\le r$, and even $6m\lt r$ if a strict inequality was used. So the node is closed if $6m\gt r$, or if $6m=r$ and a strict inequality was used.

**Equality (E).** If $6m=r$ with $m\gt 0$, then all patterns with a coefficient greater than $m$ have the weight 0. All weights of $P$ are positive, so $P$ has no card of these patterns. They are deleted from $A$. If a pattern of a card of $F$ is deleted, the node is closed.

**Ends with a deck (K).** If the cards of $F$ form a deck of the list, then the node is closed by Lemma 4.

If all nodes are closed, there is no smallest deck, and Theorem 2 is proved.

## 4. The result

**What the computation has to prove** is exactly this: for each of the five roots hhhh, hhh0, 1000, 1h00, 1hh0 there is a finite tree, built with the rules B, X and E of Section 3, in which every branch ends by X, P or K, and every deck $F$ at an end K is the plane or one of the paired stars. By Sections 2 and 3 this implies Theorem 2.

Such trees are stored in the file [code/four-colours-exact/certificates.tar.xz](code/four-colours-exact/certificates.tar.xz). They were found with the program search.cpp, which uses floating point numbers; the proof does not depend on it. Two checking programs, check.cpp and check2.py, test the trees with integers only. They take from the files only which pattern is branched on and the multipliers. The lists of patterns, the refinements, the symmetries, the partners and the inequalities are rebuilt in each program from the rules above. The two programs share no code. Both accept all five trees and find the same numbers of nodes and the same decks. The other three columns are printed by check.cpp.

| root | nodes | closed by P | closed by X | equalities E | decks K |
|---|---|---|---|---|---|
| hhhh | 32 | 21 | 10 | 1 | 1, the plane |
| hhh0 | 20800 | 19654 | 1146 | 647 | 0 |
| 1000 | 6470 | 6043 | 427 | 338 | 0 |
| 1h00 | 80018 | 71319 | 8698 | 2373 | 1, paired stars with the values 1/2 and 1/2 at all $P_i$ |
| 1hh0 | 213738 | 187085 | 26653 | 2344 | 0 |

Together there are 321058 nodes. The other paired stars do not appear as ends. This is no contradiction: the tree only looks for a smallest deck outside the list. So Theorem 2 is proved. ∎

The program check2.py also repeats Lemma 1 of the first page by going through all cards, and it finds that the paired stars are of six kinds up to names, with 0, 1, 2, 2, 3, 3 pairs of the values 1 and 0.

## 5. How to check

Needed are Python 3.8 or newer with its standard library, and a C++17 compiler (g++ or clang++). No other package is needed. Put the five files of the folder [code/four-colours-exact](code/four-colours-exact) into one folder:

- run.py, the program to start;
- check.cpp and check2.py, the two checking programs;
- certificates.tar.xz, the trees (4.1 MB, unpacked 30 MB);
- search.cpp, the program that found the trees, not needed for the check.

Then run

    python3 run.py

It tests the check sum of the certificates, compiles check.cpp, and runs both checking programs at the same time. This takes about 9 minutes on two cores (528 seconds in our test, which started from a folder with only these five files). At the end it prints PROVED and the numbers of nodes. The exit code is 0 only if both programs have accepted all five trees. If the certificates are missing, altered or incomplete, if a checking program is missing or does not run to its end, or if a certificate fails, it prints NOT PROVED with the reason, and the exit code is 1. It does not notice if somebody has rewritten a checking program. With `python3 run.py --search` new trees are made first and then checked; this takes longer, and the numbers of nodes may differ a little on other computers.

*Lines of a tree file.* The first line names the root. `B y` opens the branch for the pattern y; the lines of this branch follow, and after them the lines of the node go on. `P` closes a node by an inequality, with entries like `L0,1:3` (inequality L, colour 0, label 1, multiplier 3). `E` is an equality, `X` closes a node by the rule for partners, and `K` says that $F$ is a deck. For M the number is a bit mask of the set of colours. In a pattern a letter is a named label, `*` is a label without a name, and 0, h, 1 are the values. In every colour the names are a, b, c, ... in the order in which they are given (the root has a everywhere), and in the inequalities they are the numbers 0, 1, 2, ... The rule for partners is applied as long as possible before every line, without a line of its own.

*What could be wrong.* The programs check Section 3 only. The hand part is Sections 1 and 2, the reasons given in Section 3, and the quoted bounds (13).

This text has not been peer reviewed, and no human expert has read it. It is not formalised in Lean.
