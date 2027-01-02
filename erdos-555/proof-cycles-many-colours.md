# Many colours: for all large k the Ramsey numbers of long even cycles and paths exceed 2(k-1)n and (k-1)m

$R_k(C_{2n})$ is the least number $N$ such that every colouring of the edges of the complete graph $K_N$ with $k$ colours contains a cycle with $2n$ edges, all of one colour. $R_k(P_m)$ is the same for paths on $m$ vertices. Here $k$ is fixed and $n$, $m$ are large.

**Theorem A.** For every $d\lt\frac14$ there is $k_0(d)$ such that for every $k\ge k_0(d)$ and all sufficiently large $n$ and $m$ (depending on $k$ and $d$)

$$R_k(C_{2n})\gt(2k-2+d)n,\qquad R_k(P_m)\gt\left(k-1+\tfrac d2\right)m .$$

More exactly, there is a colouring of a complete graph on at least $(2k-2+d)n$ vertices with $k$ colours that has no one-coloured cycle of length $2n$ or more.

So $R_k(C_{2n})=2(k-1)n+o(n)$ and $R_k(P_m)=(k-1)m+o(m)$ are false for every sufficiently large $k$. For paths this formula is stated as a conjecture for every $k\ge3$ in [arXiv 2611.15376](https://arxiv.org/abs/2611.15376), Section 5.

**Corollary.** As $k$ tends to infinity,

$$\limsup_{n\to\infty}\frac{R_k(C_{2n})}n-2k\to-\frac74,\qquad \liminf_{n\to\infty}\frac{R_k(C_{2n})}n-2k\to-\frac74 ,$$

and $R_k(P_m)/m-k$ behaves in the same way with the limit $-\frac78$.

The lower half of the Corollary is Theorem A. The upper half is the bound $R_k(C_{2n})\le(2k-\frac74+\frac{7.5}k)n+o(n)$ for $k\ge24$, which is Theorem 2 of the page [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md). Theorem A does not use that page.

Worked out with the help of an AI assistant. No human expert has read this proof.

**Credit.** C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026 and not peer reviewed, give a finite model for these numbers. They state the factor $2k-2$ for $5\le k\le19$ and an upper bound below $2k-\frac74$ for every $k\ge20$, and they leave open whether the factor is $2k-2$ for $k\ge20$. The decks below are the finite model in another notation. Theorem A shows that it is larger than $2k-2$ for all large $k$. Its proof does not quote their text; the easy direction of the model that we need is proved in Section 1. The colourings that give the factor $2k-2$ are older: Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers $R_r(C_{2m})$, Graphs Combin. 22 (2006), 283–288.

**What we do not claim.**

- The number $k_0(d)$ is not explicit. A bound taken from the proof would be enormous, already for small $d$. For one small $d$ an explicit number is proved on the page [Many colours: an explicit bound](proof-cycles-many-colours-explicit.md).
- No complete example is listed, neither a deck nor a colouring. The proof shows by a random choice that one exists.
- Nothing is claimed about the smallest $k$ for which the formula with $2k-2$ fails. Theorem A does not contradict the results for $5\le k\le19$ quoted above, nor the pages in this folder on 20 to 24 colours.
- We do not say how large $n$ and $m$ have to be.

**What is checked by program and what is proved by hand.** The program [code/cycles_many_colours.py](code/cycles_many_colours.py) checks in exact arithmetic that the table printed in Section 2 has the four properties (B1) to (B4). This is the only finite statement on which the proof for $d\lt\frac16$ rests, and a patient reader can check it by hand. The program also repeats the calculations of Sections 4 and 9 in examples, as a test. Everything else is proved here by hand. The part $d\lt\frac16$ uses only elementary tools and Hall's marriage theorem. For $\frac16\le d\lt\frac14$ one classical theorem on hypergraphs is quoted; it is marked as quoted in Section 10.

The proof has two parts. This page contains the complete proof for $d\lt\frac16$ and the main proposition for general tables. The second page, [Many colours: tables with large cliques](proof-cycles-many-colours-2.md), contains the tables for all $d\lt\frac14$, the proof of the Corollary and the description of the program.

Contents of this page: 1 decks and colourings; 2 tables and the main proposition; 3 main cards; 4 fillers of one block; 5 groups, hub sets and the placing of the blocks; 6 random hubs; 7 pairs of fillers; 8 end of the proof of the Proposition. On the second page: 9 a rule for tables; 10 large cliques and $d\lt\frac14$; 11 the Corollary; 12 the program.

For lengths $n$ that are only a fixed power of $k$ see [proof-cycles-polynomial-length.md](proof-cycles-polynomial-length.md).

## 1. Decks and colourings

A **deck** with $k$ colours is a finite set of cards with the following data. Every card $x$ has a weight $w_x\gt0$. In each of the $k$ colours it has exactly one label and one value, which is $0$, $\frac12$ or $1$. Labels of different colours are different. We ask two things.

- **Loads.** For every label the sum of weight times value over the cards with this label, called the load, is at most 1.
- **Meetings.** Any two cards meet, and every card meets itself. Two cards $x$, $y$ *meet* if in some colour they have the same label and values with sum at least 1. For $x=y$ this says that $x$ has a value $\frac12$ or $1$ somewhere.

The total weight of the deck is $W$.

**Lemma 1.** Let a deck with $k$ colours, $p$ cards and total weight $W$ be given. For every $n\ge2$ there is a colouring of a complete graph on at least $Wn-p$ vertices with $k$ colours that has no one-coloured cycle of length $2n$ or more. For every $m\ge3$ there is one on at least $\frac W2(m-1)-p$ vertices without a one-coloured path on $m$ vertices.

*Proof.* Put $s=n$ for cycles and $s=\frac{m-1}2$ for paths. Replace every card $x$ by a set of $n_x=\lceil w_xs\rceil-1$ vertices. So $0\le n_x\lt w_xs$ and $n_x\ge w_xs-1$, and the number of vertices is at least $Ws-p$. A vertex takes over the labels and values of its card. Let $a$, $b$ be different vertices, from the cards $x$ and $y$, where $x=y$ is allowed. As $x$ and $y$ meet, there is a colour in which $a$ and $b$ have the same label and values with sum at least 1. Give the edge $ab$ such a colour.

Consider one colour and a connected subgraph $H$ in this colour. All its vertices have the same label. Let $S$ be the sum of the values, in this colour, of all vertices with this label. Then $S=\sum n_xv_x$ over the cards with this label and their values $v_x$. If all $v_x$ are 0, then $S=0\lt s$. Otherwise $S\lt\sum w_xsv_x\le s$ by the load condition. If $H$ is a cycle with $r$ edges, add the values of the two ends over all its edges. Each edge gives at least 1 and each vertex is counted twice, so $r\le2S\lt2s=2n$. If $H$ is a path on $r$ vertices, the same sum gives $r-1\le2S\lt m-1$. ∎

So it suffices to find decks of large weight. If for some $d'\gt d$ there is a deck with $k$ colours and $W=2k-2+d'$, then Lemma 1 gives $(2k-2+d')n-p\ge(2k-2+d)n$ vertices for all large $n$, and $\frac12(2k-2+d')(m-1)-p\ge(k-1+\frac d2)m$ vertices for all large $m$. Hence Theorem A follows from

**Theorem B.** For every rational number $d$ with $0\lt d\lt\frac14$ there is $k_0$ such that for every $k\ge k_0$ there is a deck with $k$ colours and $W=2k-2+d$.

## 2. Tables and the main proposition

A **table** is a finite object. Let $c\ge2$. The table has $3c$ cards: $U_i$ for $i$ in $\mathbb Z_c$, and $X_x$ for $x$ in $\mathbb Z_{2c}$. The cards $X_x$ are called *cells*. The weights are $w=1$ for each $U_i$ and $w=\frac12$ for each cell. There are labels $P_j$, $A_j$, $F_j$ for $j$ in $\mathbb Z_c$, and

- $U_i$ has the value 1 at $P_i$;
- $X_{2i}$ and $X_{2i+1}$ have the value 1 at $A_i$;
- $X_{2i-1}$ and $X_{2i}$ have the value 1 at $F_i$.

So two cells with neighbouring numbers $x$, $x+1$ share exactly one label with value 1. The *own* colour of $U_i$, $X_{2i}$, $X_{2i+1}$ is $i$. The table says in addition

- for every card $y$ and every $j$ other than its own colour, whether $y$ has the value 0 at $P_j$, or the value 0 at $A_j$, or is *third* at $j$;
- for every card $y$ and every $j$ such that $y$ has no value 1 at $F_j$, whether $y$ has the value 0 at $F_j$ or not;
- a list of *cliques*. A clique is a set of at least two cells.

For a card $y$ let $t_y$ be the number of colours at which it is third, and $\varphi_y$ the number of labels $F_j$ that it has, with value 0 or 1. For a cell let $\kappa_y$ be the number of cliques that contain it and $\sigma_y$ the sum of the sizes $|Q|$ of these cliques. For $y=U_i$ put $\kappa_y=\sigma_y=0$. We use tables with four properties.

- **(B1)** Any two different cards have a common label $P_j$, $A_j$ or $F_j$ at which one of them has the value 1, or they are cells in a common clique.
- **(B2)** For every $i$ the cells $X_{2i-1}$ and $X_{2i}$ lie in the same number of cliques of each size.
- **(B3)** The number of cells that are third at $j$ has the same parity for all $j$.
- **(B4)** $\sum_yw_y(\varphi_y-t_y)=\frac{3c}2$, the sum over all $3c$ cards.

**Proposition.** Let a table with (B1) to (B4) be given, and let $d\gt0$ be a rational number with

$$\eta:=c-2cd-\frac14\sum_Q|Q|^2\gt0,\qquad\text{that is}\qquad d\lt\frac12-\frac1{8c}\sum_Q|Q|^2 .\qquad(1)$$

Then there is $k_0$ such that for every $k\ge k_0$ there is a deck with $k$ colours and $W=2k-2+d$.

Sections 3 to 8 prove the Proposition. Here is a table with $c=12$. Each row lists a card, then the main colours $j=0,\dots,11$, then the labels $F_0,\dots,F_{11}$. In the main colours `*` is the own colour, `P` and `A` mean value 0 at $P_j$ and $A_j$, and `t` means third. For the labels $F_j$, `#` is value 1, `0` is value 0 and `-` means that the card does not have the label.

```
U0  *PPPAPAAAAtt 000---------     X6  Ptt*PAAAPPPt --0#-------0
U1  t*PPPAPAAAPA -000--------     X7  PPA*ttttPPPA ----#-000---
U2  At*PPPAPAAPA --000-------     X8  tPtt*PAAAAPP 0--0#-------
U3  AAt*PPPPAAAP ---000------     X9  APPA*tttttPP -----#-000--
U4  PAAt*PPPPPAA ----000-----     X10 PtPtt*PAPPPP -0--0#------
U5  APAAt*tPAAAA -----000----     X11 PAPPA*ttPPPP ------#-----
U6  PAPAAP*ttPPA ------0000--     X12 tPtPtt*PPAtP --0--0#-----
U7  PPAAAAP*tPAA -------000--     X13 APAPPA*tPAAP -------#----
U8  PPPPAPPP*ttA --------000-     X14 ttPPPtt*PAPP 00----0#----
U9  PPPPAPAAP*PP ---------000     X15 AAPPPPA*ttPP --------#---
U10 PAAPPPAPPt*t 0---------00     X16 ttttPAtt*PPP -000---0#--0
U11 PPPAPPPPPAP* 00---------0     X17 AAAAPAAA*tPP ---------#-0
X0  *PAAPAPPPPtt #----------0     X18 AAAAPAttt*PA --------0#--
X1  *tttPtPPPPPA -#-00-0-----     X19 AAAAPtPPA*tt -----0----#-
X2  t*PAAPAPPPtt 0#----------     X20 PPPAAAPAtt*P -0-------0#-
X3  A*tttPtPPPAP --#-00-0----     X21 PPPtttPAPA*t -0--000----#
X4  tt*PAAPAPPAP -0#---------     X22 PAAPAAAAttt* ----------0#
X5  PA*tttPAPPAP ---#-00-----     X23 tttPttAtAPA* #-00-0------
```

The cliques are $`\lbrace X_0,X_{12},X_{16},X_{20}\rbrace`$ and $`\lbrace X_{23},X_{11},X_{15},X_{19}\rbrace`$. The program checks (B1) for all 630 pairs, and (B2), (B3), (B4). (B2) is visible: the second clique arises from the other one by subtracting 1. Here $\sum|Q|^2=32$ and (1) reads $d\lt\frac12-\frac{32}{96}=\frac16$. So the Proposition and this table prove Theorem B for $d\lt\frac16$, and with it Theorem A for $d\lt\frac16$. Sections 9 and 10, on the second page, construct tables for every $d\lt\frac14$.

**Order of the choices.** The constants are chosen in this order, each depending only on the earlier ones.

1. $d$, then the table with its number $c$.
2. A prime $N$: every main card is cut into $N$ copies.
3. The numbers $r_y$, $\varepsilon_j$, $u$ and the weights of Section 4. They depend only on $d$, the table and $N$.
4. An integer $L$: a filler has weight $1/L$. Then $M=100L$ and the constants $K_0$, $K_1$, $D_0$, $K$, which depend only on the earlier choices.
5. The constant $\Lambda=224K^2$ of Section 6.
6. The number $q$ of exceptional colours, as large as necessary in terms of everything above, and a number $B$ of blocks with

$$q^{1.4}\le cB\le q^{1.6}.\qquad(2)$$

Then $k=cB+q$. All sufficiently large $k$ occur: choose $q$ with $q\equiv k$ modulo $c$ and $k^{2/3}\le q\lt k^{2/3}+c$, and $B=(k-q)/c$; then $cB$ is $k-q$, which is $(1+o(1))q^{3/2}$. "For large $q$" below always means larger than a number that depends only on the constants of items 1 to 5.

## 3. Main cards

There are $B$ blocks. Each block has its own $c$ **main colours**, numbered by $j$ in $\mathbb Z_c$. Besides these $cB$ colours there are $q$ **exceptional colours**. Let $N$ be a prime that is at least as large as every clique. Let integers $r_y\ge0$ be given for the cards $y$ of the table; they are fixed in Section 4.

Each block uses $K_1=c+N\cdot(\text{number of cliques})+\sum_yr_y$ different exceptional colours for special purposes: one for each $F_j$; $N$ for each clique $Q$, called $(Q,x)$ with $x$ in $\mathbb Z_N$; and $r_y$ for each card $y$, called $(y,h)$ with $1\le h\le r_y$. Different blocks may use the same exceptional colours, but their labels are different. Which colours are used is decided in Section 5.

In each block every card $y$ of the table is replaced by $N$ **copies** $y_m$, $m\in\mathbb Z_N$, of weight $w_y/N$. The copies are the **main cards** of the deck. The copy $y_m$ has the following labels and values.

- *Main colours of its block.* In its own colour it has the value 1 at $P_i$ or $A_i$, as in the table. Where the table says value 0 at $P_j$ or $A_j$, it has this label and value. If $y$ is third at $j$, then $y_m$ has the value $\frac12$ at a label $(y,j,m)$ of its own.
- The colours of the labels $F_j$. If $y$ has the label $F_j$ in the table, then $y_m$ has it, with the same value.
- The colours $(Q,x)$. Number the cells of $Q$ by $0,1,\dots,|Q|-1$. If $y$ is the cell of $Q$ with number $a$, then $y_m$ has the value $\frac12$ at the label $(Q,x,ax+m)$, with $ax+m$ taken modulo $N$. These labels are called *points*.
- The colours $(y,h)$. Here $y_m$ has the value $\frac12$ at a label $(y,h,m)$ of its own.
- *Main colours of other blocks.* Let $b\lt b'$ be two blocks. In every main colour $j$ of $b'$ the cells of $b$ have the value 0 at $A_j$ and the cards $U_i$ of $b$ have the value 0 at $P_j$. In every main colour $j$ of $b$ the cells of $b'$ have the value 0 at $P_j$ and the cards $U_i$ of $b'$ have the value 0 at $A_j$.

The labels $(y,j,m)$ and $(y,h,m)$ are called *lines*. So far $y_m$ has a label in exactly

$$m_y=\varphi_y+N\kappa_y+r_y$$

exceptional colours. The other $q-m_y$ exceptional colours are **free** for $y_m$.

**Lemma 2.** Any two main cards meet, and every main card meets itself.

*Proof.* Two copies of one card of the same block, equal or not, have the value 1 at the same label $P_i$ or $A_i$. Let $y$, $z$ be different cards of one block. If they have a common label $P_j$, $A_j$ or $F_j$ at which one has the value 1, then all their copies meet there. Otherwise by (B1) they lie in a clique $Q$, with numbers $a\ne a'$. Two copies $y_m$, $z_{m'}$ have the same point in the colour $(Q,x)$ if $ax+m\equiv a'x+m'$ modulo $N$. Since $N$ is a prime and $0\lt|a-a'|\lt N$, there is such an $x$, and there they meet with values $\frac12$ and $\frac12$.

Now let the blocks be $b\lt b'$. Two cells meet in the own colour of the cell of $b'$: this one has the value 1 at $A_i$, the other the value 0. Two cards $U$ meet in the own colour of the one of $b'$, at $P_i$. A card $U_i$ of $b$ and a cell of $b'$ meet at $P_i$ in colour $i$ of $b$. A cell of $b$ and a card $U$ of $b'$ meet at $A_i$ in the own colour $i$ of the cell. ∎

The ones at $P_i$ have total weight 1. The ones at $A_i$ come from two cells of weight $\frac12$, and the same is true for $F_i$. So these three kinds of labels have load 1, if no further card with a positive value is put there. This will be so.

## 4. Fillers of one block

The other cards of the deck are the **fillers**. They all have the same small weight, and their total weight is

$$W_F=2q-2+d .$$

The main cards of one block weigh $c+2c\cdot\frac12=2c$. So the whole deck has $W=2cB+2q-2+d=2k-2+d$.

In this section we describe how the fillers sit in the main colours of one block and in the exceptional colours used by it. We speak of weights of fillers; in Section 5 they become numbers of cards.

### 4.1 States

With respect to a given block a filler is in one of the following states.

- $(+)$: value 0 at all $A_j$. $(-)$: value 0 at all $P_j$.
- $(a_j)$: value $\frac12$ at a line of the main colour $j$, and value 0 at $A_i$ for all $i\ne j$.
- $(b_j)$: value $\frac12$ at a line of the main colour $j$, and value 0 at $P_i$ for all $i\ne j$.
- $(g_j)$: value 0 at all $P_i$, and value 0 at the label $F_j$ in its exceptional colour.
- $(x_y)$ for a card $y$ with $r_y\gt0$: value $\frac12$ at a line $(y,h,m)$ in the exceptional colour $(y,h)$. In the main colours the value is 0 at all $A_j$ if $y$ is a card $U_i$, and 0 at all $P_j$ if $y$ is a cell.
- $(x_Q)$: value $\frac12$ at a point of the clique $Q$, and value 0 at all $P_j$.

Lines of a main colour $j$ are of two kinds. A line $(y,j,m)$ carries one main card $y_m$; the fillers on it are in the state $(a_j)$ if $y$ is a card $U_i$, and in the state $(b_j)$ if $y$ is a cell. A *free line* carries no main card; its fillers are in the states $(a_j)$ and $(b_j)$ in any mixture.

The fillers are distributed so that every line and every point has load exactly 1. So the weight of the fillers on it is

- $\rho_y=2-\frac{w_y}N$ on a line $(y,j,m)$ or $(y,h,m)$;
- $\rho_Q=2-\frac{|Q|}{2N}$ on a point of $Q$, since each point of $Q$ carries exactly one copy of each cell of $Q$;
- $2$ on a free line.

### 4.2 The numbers

Put $\Theta=3c+1$. Let $\tau_j$ be the number of cards $U_i$ and $\zeta_j$ the number of cells that are third at $j$. By (B3) there is $\pi\in\lbrace0,1\rbrace$ with $\zeta_j\equiv\pi$ modulo 2 for all $j$. Let $\varepsilon_j\in\lbrace0,1\rbrace$ with $\varepsilon_j\equiv\tau_j+\frac12(\zeta_j-\pi)$ modulo 2. Put

$$r_y=2c+\varphi_y-2t_y\ \text{ for cells},\qquad r_y=2c+\varphi_y-2t_y+\varepsilon_j\ \text{ for }y=U_j .$$

Since $t_y\le c-1$ and $\varphi_y\le c$, we have $r_y\ge0$ and $t_y+r_y\le\Theta$. Let $\lambda_y=-N\kappa_y+\frac12\sigma_y$, which is 0 for $y=U_j$, and $\delta_y=(t_y+r_y)\frac{w_y}N$, so that $0\le\delta_y\le\Theta/N$. The copy $y_m$ lies on $t_y+r_y$ lines and on $N\kappa_y$ points. We need the number

$$\nu_y=m_y-(t_y+r_y)\rho_y-\sum_{Q\ni y}N\rho_Q .\qquad(3)$$

Inserting the definitions of $m_y$, $\rho_y$, $\rho_Q$ gives $\nu_y=\varphi_y-2t_y-r_y-N\kappa_y+\frac12\sigma_y+\delta_y$, hence

$$\nu_y=-2c+\lambda_y+\delta_y\ \text{ for cells},\qquad\nu_y=-2c-\varepsilon_j+\delta_y\ \text{ for }y=U_j .\qquad(4)$$

By (B2) $\lambda$ has the same value for $X_{2j-1}$ and $X_{2j}$; call it $\lambda_j$.

Let $u$ be a number with $u+\frac\pi2\in2\mathbb Z$, to be taken large. The weights of the fillers in the states $(a_j)$, $(b_j)$, $(g_j)$ are $a_j$, $b_j$, $G_j$ with

$$b_j=4cN-\nu_{U_j},\qquad T_j:=a_j+b_j=u+\varepsilon_j,\qquad G_j=u-2+d-4c+\frac{2\Theta}N+\lambda_j .\qquad(5)$$

The weights in the states $(x_y)$ and $(x_Q)$ are $r_yN\rho_y$ and $N^2\rho_Q$, by 4.1. Let $E_U$ be the sum of $r_yN\rho_y$ over the cards $U_i$, and $E_X$ the sum of $r_yN\rho_y$ over the cells plus the sum of $N^2\rho_Q$ over the cliques. Finally the state $(-)$ has the weight

$$q-2+d+4cN-\sum_jb_j-\sum_jG_j-E_X ,\qquad(6)$$

and the state $(+)$ has the rest of $W_F$.

*These numbers are possible.* The lines $(y,j,m)$ at $j$ with $y$ a card $U_i$ need the weight $\tau_jN(2-\frac1N)$ in the state $(a_j)$, and those with cells need $\zeta_jN(2-\frac1{2N})\le4cN$ in the state $(b_j)$. By (4) $b_j\ge4cN+2c-\Theta/N\ge4cN$. If $u$ is large enough, $a_j$ is large enough and $G_j\ge0$. What remains of $T_j$ for the free lines is

$$u+\varepsilon_j-2N(\tau_j+\zeta_j)+\tau_j+\tfrac12\zeta_j .$$

Modulo 2 this is $-\frac\pi2+\varepsilon_j+\tau_j+\frac12\zeta_j$, and that is $\varepsilon_j+\tau_j+\frac12(\zeta_j-\pi)\equiv0$. So the rest is a nonnegative even number if $u$ is large, and it fills free lines completely. Fix such a number $u$. All weights except those of $(+)$ and $(-)$ are now independent of $q$, and for large $q$ the weights of $(+)$ and $(-)$ are $q+O(1)$.

### 4.3 The two properties

**Lemma 3.** (i) The weight of the fillers that do not meet the copy $y_m$ in the main colours of its block or in an exceptional colour that is not free for $y_m$ is at most $q-m_y$.

(ii) Let $\rho_l$ run over the filler weights of all lines, free lines and points of the block, and let $E=\sum_jG_j+E_U+E_X$ be the weight of the fillers in the states $(g_j)$, $(x_y)$, $(x_Q)$. Then

$$\sum_l\rho_l^2-2E\ge\eta-\frac{4c\Theta}N .$$

*Proof of (i).* Let $y=U_i$. It has the value 1 only at $P_i$, and all its other values are 0 or $\frac12$. All fillers have value 0 at $P_j$, $A_j$ and $F_j$. So $y_m$ meets exactly the fillers at $P_i$ and those on its own lines. These two sets are disjoint: the fillers on the lines $(y,j,m)$, $j\ne i$, are in the state $(a_j)$, those on the lines $(y,h,m)$ in the state $(x_y)$, and both are at $A_i$ in colour $i$. All fillers in the states $(-)$, $(b_j)$ with $j\ne i$, $(g_j)$, $(x_y)$ for cells $y$, and $(x_Q)$ are at $P_i$. By (6) and $b_i=4cN-\nu_{U_i}$ their weight is

$$q-2+d+4cN-b_i=q-2+d+\nu_{U_i}=W_F-q+\nu_{U_i} .\qquad(7)$$

The fillers on the own lines of $y_m$ have weight $m_y-\nu_y$ by (3). So the weight not met is $q-\nu_y-(m_y-\nu_y)=q-m_y$.

Let $y$ be a cell with own colour $i$ that has the value 1 at $F_f$. So $f=i$ if $y=X_{2i}$, and $f=i+1$ if $y=X_{2i+1}$; in both cases $\lambda_y=\lambda_f$. The copy $y_m$ meets exactly the fillers at $A_i$, those at $F_f$, and those on its own lines and points. These sets are disjoint: the fillers at $F_f$ are in the state $(g_f)$, those on the own lines and points of $y_m$ are in the states $(b_j)$ with $j\ne i$, $(x_y)$, $(x_Q)$, and all of them are at $P_i$. Each filler is on at most one line or point. In colour $i$ every filler is at $P_i$, at $A_i$ or on a line, so by (7) the weight at $A_i$ is $q-\nu_{U_i}-T_i$. Hence the weight not met is

$$W_F-(q-\nu_{U_i}-T_i)-G_f-(m_y-\nu_y)=q-m_y+\bigl(T_i-G_f-2+d+\nu_{U_i}+\nu_y\bigr).$$

By (5) $T_i-G_f=\varepsilon_i+2-d+4c-\frac{2\Theta}N-\lambda_f$, and by (4) $\nu_{U_i}+\nu_y\le-4c-\varepsilon_i+\lambda_f+\frac{2\Theta}N$. So the bracket is at most 0.

*Proof of (ii).* For the $N$ lines $(y,j,m)$ with given $y$ and $j$, and for the $N$ lines $(y,h,m)$ with given $y$ and $h$, we have

$$N\rho_y^2=2N\rho_y-N\rho_y\cdot\frac{w_y}N=2N\rho_y-2w_y+\frac{w_y^2}N\ge2N\rho_y-2w_y .$$

For the $N^2$ points of $Q$ we have $N^2\rho_Q^2=2N^2\rho_Q-N^2\rho_Q\frac{|Q|}{2N}=2N^2\rho_Q-N|Q|+\frac14|Q|^2$. For a free line $\rho^2=2\rho$. The weights on the lines of the main colours add up to $\sum T_j$, and those on the other lines and on the points to $E_U+E_X$. So

$$\sum_l\rho_l^2-2E\ge2\sum_j(T_j-G_j)-2\sum_yw_y(t_y+r_y)-\sum_Q\left(N|Q|-\tfrac14|Q|^2\right).$$

Here $\sum_yw_yr_y=2c\cdot2c+\sum_yw_y(\varphi_y-2t_y)+\sum_j\varepsilon_j$, as the cards weigh $2c$. By (5)

$$\sum_j(T_j-G_j)=\sum_j\varepsilon_j+c(2-d)+4c^2-\frac{2c\Theta}N-\sum_j\lambda_j .$$

By (B2) $2\sum_j\lambda_j=\sum_y\lambda_y$ over the cells. Each clique $Q$ contributes $|Q|$ to $\sum\kappa_y$ and $|Q|^2$ to $\sum\sigma_y$. So $2\sum_j\lambda_j=\sum_Q(-N|Q|+\frac12|Q|^2)$. Insert all this. The terms with $\varepsilon_j$, with $c^2$ and with $N|Q|$ cancel, and the right side becomes

$$2c(2-d)-2\sum_yw_y(\varphi_y-t_y)-\frac14\sum_Q|Q|^2-\frac{4c\Theta}N .$$

By (B4) the second term is $-3c$. So we get $c-2cd-\frac14\sum|Q|^2-4c\Theta/N$, which is the claim. ∎

Choice of $N$ and $L$. Let $N$ be a prime that is at least as large as every clique and at least $8c\Theta/\eta$. Then the right side in (ii) is at least $\eta/2$. Let $L$ be a multiple of $2N$ such that $dL$ is an integer and $L\ge\frac4\eta\sum_l\rho_l$; the sum does not depend on $L$. Then

$$\sum_l\rho_l\left(\rho_l-\frac1L\right)-2E\ge\frac\eta4 .\qquad(8)$$

All weights that occur in this section are multiples of $1/L$: $\lambda_j$ and $u$ are multiples of $\frac12$, and $\rho_y$, $\rho_Q$, $\delta_y$, $\Theta/N$ are multiples of $\frac1{2N}$.

## 5. Groups, hub sets and the placing of the blocks

From now on a filler is a card of weight $1/L$. There are $v=LW_F=L(2q-2+d)$ fillers, and a weight of fillers in Section 4 is $1/L$ times their number. In each block the number of fillers in a state other than $(+)$ and $(-)$ is a constant $K_0$; we call them the **special** fillers of the block.

Let $M=100L$. Divide the fillers into $Z=\lfloor v/M\rfloor$ **groups** $\beta_1,\dots,\beta_Z$ of $M$ or $M+1$ members; this is possible for large $q$. The groups are in cyclic order, $\beta_Z$ is followed by $\beta_1$. Two fillers are **near** if they are in the same group or in consecutive groups. In particular every filler is near itself.

A **hub set** is a set of $L$ fillers that is contained in the union of two consecutive groups. So any two members of a hub set are near, and any two near fillers lie in a common hub set, since $L\ge2$. Let $D_0$ and $K$ be numbers that depend only on $L$ such that every filler is in at most $D_0$ hub sets, and every hub set has a common member with at most $K$ hub sets, itself included.

**Lemma 4.** Let $\beta_i,\beta_{i+1},\dots,\beta_j$ be consecutive groups, all different. Let $S$ be a set of fillers in their union that contains at least $L$ members of each of them, and let $|S|$ be divisible by $L$. Then $S$ is a disjoint union of $|S|/L$ hub sets.

*Proof.* Go through the groups in their order. At each group fewer than $L$ fillers of $S$ from the preceding group are left over. If there are any, complete them to a set of $L$ elements by members of $S$ in the present group; there are at least $L$ of these. Divide the rest of $S$ in the present group into sets of $L$ elements and fewer than $L$ left over. At the end the number left over is divisible by $L$ and less than $L$, so it is 0. ∎

Now we decide for each block which fillers are special and in which state, and which exceptional colours the block uses. For a filler $z$ let $\Phi_z$ be the set of the exceptional colours in which $z$ gets a label in this way, that is, a label $F_j$, a line or a point. Let $\omega=\lfloor q^{0.65}\rfloor$.

**Lemma 5.** For large $q$ the choices can be made for all blocks such that the numbers are those of Section 4 and

1. the special fillers of one block are pairwise not near;
2. every filler is special for at most $\omega$ blocks;
3. for any two groups there is at most one pair of fillers, one in each of them, with a common line, free line or point, over all blocks; and two fillers have at most one line, free line or point in common;
4. in every block each group contains at least $L$ fillers in the state $(+)$ and at least $L$ in the state $(-)$;
5. no filler gets two labels in the same exceptional colour from two blocks, and every exceptional colour is used by at most $\omega$ blocks.

*Proof.* We treat the blocks one after the other and fill the special places of a block one after the other. Let a place be given. By 1, at most $3(M+1)K_0$ fillers are forbidden. All blocks together have $BK_0\le q^{1.6}K_0$ special places. So fewer than $2q^{0.95}K_0$ fillers have reached the bound in 2. For 3, suppose the place is on a line, a free line or a point, and let $y$ be a filler placed there before. We must avoid every group that contains a filler with a common line, free line or point with some member of the group of $y$. This group has at most $M+1$ members, each on at most $\omega$ lines, free lines or points, and there each time with fewer than $2L$ other fillers. So at most $(M+1)\omega\cdot2L$ groups, and at most $2L(M+1)^2\omega$ fillers, are forbidden. This holds for each of the fewer than $2L$ possible $y$. Two pairs on the same line, free line or point belong to different pairs of groups, because its fillers are in different groups by 1. This gives the first half of 3. It gives the second half too, because a filler that already has a line, free line or point in common with $y$ lies in one of the groups that we avoid. In total $O(q^{0.95})$ fillers are forbidden, and there are $v\ge2L(q-1)$. So the places can be filled.

After this each group has at most one special filler of the block, and at least $M-1\ge2L$ others. The numbers of fillers in the states $(+)$ and $(-)$ are $Lq+O(1)$, more than $LZ$, as $Z\le v/M\lt q/50$. So we can give $L$ fillers of each group the state $(+)$ and $L$ others the state $(-)$ and distribute the rest arbitrarily with the right total numbers.

The exceptional colours of the block are also chosen one after the other, different from each other. All blocks together need $BK_1$ colours, so fewer than $2q^{0.95}K_1$ colours have reached the bound in 5. If the fillers $z_1,z_2,\dots$ of the block get a label in the colour to be chosen, the colours in the sets $`\Phi_{z_i}`$ found so far are forbidden. These are at most $K_0\omega$ colours. So again the choice is possible for large $q$. ∎

Since a filler is special for at most $\omega$ blocks and has at most one exceptional label in each, $|\Phi_z|\le\omega$. For a hub set $I$ let $\Phi_I$ be the union of the $\Phi_z$ with $z\in I$. For large $q$

$$|\Phi_I|\le L\omega\le q^{0.7},\qquad(9)$$

and if $\mathcal T$ is a family of disjoint hub sets, then every exceptional colour $f$ lies in $\Phi_I$ for at most $K_0\omega\le q^{0.7}$ members $I$ of $\mathcal T$. Indeed $f$ is used by at most $\omega$ blocks, and in each of them at most $K_0$ fillers get a label in $f$.

## 6. Random hubs

Let $\Lambda=224K^2$ and $p=\Lambda\frac{\ln q}q$. For every hub set $I$ and every exceptional colour $f\notin\Phi_I$ toss a coin that shows heads with probability $p$; all coins are independent. We say that $I$ **keeps** $f$ if the coin of $(I,f)$ shows heads and no other hub set $J$ with $I\cap J\ne\emptyset$ has heads at $f$. In this case we introduce a label in the colour $f$, called a **hub**, at which exactly the $L$ members of $I$ have the value 1. Its load is $L\cdot\frac1L=1$. By the definition a filler is in at most one hub of each colour, and in no hub of a colour in $\Phi_z$.

**Lemma 6.** Let $\mathcal T$ be a family of $\mu$ pairwise disjoint hub sets and $\mathcal D$ a set of $\mu$ exceptional colours, where $\frac q2\le\mu\le q$. Both are fixed before the coins are tossed. For large $q$, with probability at least $1-q^{-11}$ there is a bijection $I\mapsto f(I)$ from $\mathcal T$ to $\mathcal D$ such that every $I$ in $\mathcal T$ keeps $f(I)$.

*Proof.* Suppose there is no such bijection. By Hall's theorem there are a number $a$ with $1\le a\le\mu$, a set of $a$ members of $\mathcal T$ and a set of $b=\mu+1-a$ colours of $\mathcal D$ such that none of these hub sets keeps any of these colours. We estimate the probability for given sets. Let $t=\min(a,b)$. As $a+b\gt\mu$, we have $\max(a,b)\ge\frac q4$ and $ab\ge\frac{tq}4$.

By (9) and the remark after it, at most $tq^{0.7}\le\frac12ab$ of the $ab$ pairs $(I,f)$ have $f\in\Phi_I$: if $t=a$, count the colours for each $I$, and if $t=b$, the hub sets for each $f$. For the other pairs the probability that $I$ keeps $f$ is at least $p(1-p)^{K-1}\ge\frac p2$ for large $q$. This event depends only on the coins $(J,f)$ with $J\cap I\ne\emptyset$. For given $I$ there are at most $K^2$ hub sets $I'$ such that some $J$ meets both $I$ and $I'$. So for each colour $f$ we can choose, one after the other, hub sets among those that form one of the remaining pairs with $f$, such that no $J$ meets two of the chosen ones, and such that we choose at least one of every $K^2$. Their events depend on disjoint sets of coins, so they are independent. Different colours are independent anyway. So there are at least $ab/(2K^2)$ independent events, each of probability at least $\frac p2$, and the probability that none happens is at most

$$\left(1-\frac p2\right)^{ab/(2K^2)}\le\exp\left(-\frac{p\cdot ab}{4K^2}\right)\le\exp\left(-\frac{\Lambda t\ln q}{16K^2}\right)=q^{-14t}.$$

The number of choices of the two sets is $\binom\mu a\binom\mu b$. Since $\binom\mu a=\binom\mu{b-1}$ and $\binom\mu b=\binom\mu{a-1}$, it is at most $q^{2t}$. Each $t$ belongs to at most two values of $a$. So the probability that there is no bijection is at most $2\sum_{t\ge1}q^{-12t}\le q^{-11}$. ∎

Let $s=\lceil6D_0\Lambda\ln q\rceil$. We need two more events.

- (E1) *Every hub set keeps at least one colour.* For a given $I$ there are at least $q-q^{0.7}$ colours $f\notin\Phi_I$, and the events for different colours are independent. So $I$ keeps no colour with probability at most $(1-\frac p2)^{q-q^{0.7}}\le q^{-\Lambda/3}\le q^{-11}$. There are at most $D_0v$ hub sets, which is $O(q)$.
- (E2) For every filler $z$ at most $s$ coins of hub sets that contain $z$ show heads. There are at most $D_0q$ such coins. The probability that at least $s$ of them show heads is at most $\binom{D_0q}sp^s\le\left(\frac{eD_0qp}s\right)^s\le\left(\frac e6\right)^s\le2^{-s}\le q^{-11}$. Here $e=2.718\dots$, and we used $D_0qp=D_0\Lambda\ln q\le\frac s6$ and $6D_0\Lambda\ln2\ge11$.

## 7. Pairs of fillers

Near fillers will meet at a hub, by (E1), and fillers with a common line, free line or point meet there with the values $\frac12$ and $\frac12$. All other pairs of fillers are treated as follows: one of the two will have the value 0 at a hub of the other. The next lemma decides which one. It makes no use of the coins. Put $k_z=q-s-|\Phi_z|$.

**Lemma 7.** For large $q$ there are sets $S_z$ of fillers, one for every filler $z$, such that

1. $|S_z|=Lk_z$;
2. $S_z$ contains no filler near $z$, and at least $L$ members of every group none of whose members is near $z$;
3. if $y$, $z$ are not near and have no common line, free line or point, then $y\in S_z$ or $z\in S_y$.

*Proof.* Let $\Gamma$ be the graph on the fillers whose edges are the pairs in 3.

*Step 1, a choice for condition 2.* Let $\beta$, $\beta'$ be two different groups that are not consecutive. Number their members from 0 to $M-1$ or $M$. By Lemma 5 at most one pair in $\beta\times\beta'$ is not an edge of $\Gamma$. The member $i$ of $\beta$ chooses $L$ of the members of $\beta'$ whose numbers are congruent to one of $i+1,\dots,i+L+1$ modulo $M$ (there are at least $L+1$ of them), avoiding the pair that is not an edge, if it occurs. In the same way the member $j$ of $\beta'$ chooses $L$ of the members of $\beta$ whose numbers are congruent to one of $j+1,\dots,j+L+1$ modulo $M$. A pair $(i,j)$ of the first kind has $j-i$ in $\lbrace1,\dots,L+1\rbrace$ modulo $M$, one of the second kind has $i-j$ there. As $M\gt2L+2$, no pair is chosen twice. Each filler is chosen by at most $L+2\le2L$ members of the other group, because only the numbers 0 and $M$ agree modulo $M$.

So every filler chooses exactly $L(Z-3)$ others, all chosen pairs are different edges of $\Gamma$, and every filler lies in at most $3LZ\le\frac{3v}{100}$ chosen pairs. Let $\Gamma'$ be $\Gamma$ without the chosen edges, and

$$o_z=Lk_z-L(Z-3) .$$

*Step 2, an orientation.* We want to assign each edge of $\Gamma'$ to one of its ends such that no $z$ gets more than $o_z$ edges. By Hall's theorem, applied to the edges on one side and $o_z$ places for each $z$ on the other side, this is possible if for every set $X$ of fillers the number $e(X)$ of edges of $\Gamma'$ inside $X$ satisfies

$$e(X)\le\sum_{z\in X}o_z .\qquad(10)$$

(This is a theorem of Hakimi. If a set of edges violates Hall's condition, then so does the set of all edges inside the set $X$ of their ends.)

We have $Lq=\frac v2+L(1-\frac d2)$, and $s+|\Phi_z|$ is $O(q^{0.65})$. So for large $q$, as $LZ\le\frac v{100}$,

$$0.47v\le o_z\le Lk_z\le0.51v .$$

A filler is near at most $3(M+1)$ fillers, and it has a common line, free line or point with at most $2L\omega$ others. So every degree in $\Gamma'$ is at least $v-1-3(M+1)-2L\omega-\frac{3v}{100}\ge0.95v$ for large $q$.

If $|X|\le0.9v$, then $e(X)\le\frac12|X|^2\le0.45v|X|$, and (10) holds. Let $|X|\gt0.9v$, and let $Y$ be the complement, $|Y|\lt0.1v$. The number of edges of $\Gamma'$ that meet $Y$ is at least $0.95v|Y|-\frac12|Y|^2\ge0.9v|Y|$. Hence

$$\sum_{z\in X}o_z-e(X)\ge\left[\sum_zo_z-|\Gamma'|\right]+0.9v|Y|-0.51v|Y| ,$$

where the sum in the bracket is over all fillers and $|\Gamma'|$ is the number of edges. So it remains to show that the bracket is not negative. Exactly $L(Z-3)v$ edges were chosen in Step 1, so the bracket is $\sum_zLk_z-|\Gamma|$.

*Step 3, the count.* Let $\Delta$ be the number of pairs with a common line, free line or point. By Lemma 5 these pairs are not near, and each of them is counted for only one line. So

$$|\Gamma|\le\binom v2-\Delta ,\qquad\Delta=B\sum_l\binom{L\rho_l}2=\frac{BL^2}2\sum_l\rho_l\left(\rho_l-\frac1L\right),$$

with the sum over the lines, free lines and points of one block. The sum of $|\Phi_z|$ over all fillers is $BLE$, as $LE$ fillers of each block get a label in an exceptional colour. Since $Lq=\frac v2+L(1-\frac d2)\ge\frac v2$,

$$\sum_zLk_z\ge\frac{v^2}2-vLs-BL^2E .$$

Together with (8) we obtain

$$\sum_zLk_z-|\Gamma|\ge\frac{BL^2}2\left(\sum_l\rho_l\left(\rho_l-\frac1L\right)-2E\right)-vLs\ge\frac{BL^2\eta}8-vLs .$$

Here $B\ge q^{1.4}/c$ by (2), while $vLs=O(q\ln q)$. So for large $q$ the bracket is positive, and (10) holds.

*Step 4.* Let $S_z$ consist of the fillers chosen by $z$ in Step 1 and the other ends of the edges assigned to $z$ in Step 2. These are at most $L(Z-3)+o_z=Lk_z$ different fillers, none of them near $z$. Add arbitrary fillers that are not near $z$ until there are exactly $Lk_z$; there are enough, because $v-3(M+1)\gt0.51v$. Conditions 2 and 3 hold by Steps 1 and 2. ∎

## 8. End of the proof of the Proposition

Make the choices in this order: the blocks by Lemma 5; the sets $S_z$ of Lemma 7; the sets and tilings of (a) and (b) below; then the coins.

(a) *Main cards.* Let $y_m$ be a main card of a block. Let $S$ be the set of the fillers that do not meet $y_m$ in the main colours of the block or in an exceptional colour that is not free for $y_m$. By Lemma 3 (i) $|S|\le L(q-m_y)$. If $y$ is a card $U_i$, then $S$ contains all fillers in the state $(+)$, and if $y$ is a cell, all in the state $(-)$. By Lemma 5 $S$ contains at least $L$ members of each group. Enlarge $S$ by arbitrary fillers to a set with exactly $L(q-m_y)$ elements. By Lemma 4, applied to $\beta_1,\dots,\beta_Z$, it is the union of a family $\mathcal T$ of $q-m_y$ disjoint hub sets. Let $\mathcal D$ be the set of the $q-m_y$ colours that are free for $y_m$. By Lemma 6, with probability at least $1-q^{-11}$ there is a bijection $I\mapsto f(I)$ from $\mathcal T$ to $\mathcal D$ such that $I$ keeps $f(I)$. Then give $y_m$ in the colour $f(I)$ the value 0 at the hub of $I$. Now $y_m$ has a label in every colour, and it meets every filler of $S$, hence every filler.

(b) *Fillers.* Let $z$ be a filler. The groups that contain no filler near $z$ are consecutive in the cyclic order, since the three others are. By Lemma 7 and Lemma 4 $S_z$ is the union of a family $\mathcal T_z$ of $k_z$ disjoint hub sets, none of which contains a filler near $z$. Consider the coins of the hub sets that contain $z$, and let $\mathcal C_z$ be the set of the colours $f\notin\Phi_z$ such that no hub set containing $z$ has heads at $f$. If (E2) holds for $z$, then $\mathcal C_z$ has at least $q-|\Phi_z|-s=k_z$ elements; let $\mathcal D_z$ be a subset with exactly $k_z$ elements, chosen by a fixed rule that depends only on these coins.

The coins that decide whether a member $I$ of $\mathcal T_z$ keeps a colour are independent of $\mathcal D_z$. These are the coins of the hub sets $J$ with $J\cap I\ne\emptyset$. Such a $J$ contains a filler that is not near $z$. All members of a hub set that contains $z$ are near $z$. So $z\notin J$, and the coins of $J$ were not used for $\mathcal D_z$.

So for given results of the coins at the hub sets that contain $z$ we can apply Lemma 6 to $\mathcal T_z$ and $\mathcal D_z$: its proof uses only coins of hub sets $J$ that meet a member of $\mathcal T_z$. With probability at least $1-q^{-11}$ there is a bijection from $\mathcal T_z$ to $\mathcal D_z$ such that $I$ keeps $f(I)$, and we give $z$ in the colour $f(I)$ the value 0 at the hub of $I$. In this colour $z$ has no other label, because $f(I)\notin\Phi_z$ and $z$ is in no hub of this colour. If $z$ still has no label in some exceptional colour, it gets there the value 0 at a label of its own.

*A good result of the coins exists.* There are $3cNB$ main cards, $v$ fillers and $O(q)$ hub sets, in total $O(q^{1.6})$ events, and each of them fails with probability at most $q^{-11}$. So for large $q$ there is a result of the coins for which (E1), (E2) and all bijections in (a) and (b) hold. Fix it.

*The deck.* Every card has exactly one label and value in each of the $k$ colours. For main cards this is clear from Section 3 and (a). A filler has one label in each main colour by its state for the block, and in an exceptional colour it has a label from exactly one of the following: a block (the colour is in $\Phi_z$, and by Lemma 5 only one block gives a label there), a hub that contains it, its bijection, or a label of its own.

*Loads.* At $P_j$, $A_j$, $F_j$ only the main cards named in Section 2 have positive values, and the load is 1. Lines, free lines and points have load 1 by 4.1. A hub has load 1, because only the members of its hub set have a positive value there. A label of a single card with value 0 has load 0.

*Meetings.* Two main cards meet by Lemma 2. A main card and a filler meet by (a). Let $y$, $z$ be fillers, possibly equal. If they are near, they lie in a common hub set, which keeps a colour by (E1), and they meet at its hub with the values 1 and 1. If they have a common line, free line or point, they meet there. Otherwise by Lemma 7 we may assume $y\in S_z$. Then $y$ lies in a member $I$ of $\mathcal T_z$, has the value 1 at the hub of $I$ in the colour $f(I)$, and $z$ has the value 0 there. So they meet.

*Weight.* $W=2cB+2q-2+d=2(cB+q)-2+d=2k-2+d$. By the remark after (2) every large $k$ occurs. This proves the Proposition. ∎

With the table printed in Section 2 this proves Theorem B, and hence Theorem A, for every $d\lt\frac16$.

The proof goes on for $\frac16\le d\lt\frac14$ on the second page, [Many colours: tables with large cliques](proof-cycles-many-colours-2.md).
