# Many colours: an explicit number of colours from which long even cycles and paths exceed 2(k-1)n and (k-1)m

$R_k(C_{2n})$ is the least number $N$ such that every colouring of the edges of the complete graph $K_N$ with $k$ colours contains a cycle with $2n$ edges, all of one colour. $R_k(P_m)$ is the same for paths on $m$ vertices. Here $k$ is fixed and $n$, $m$ are large. Put

$$k_0=421092986271999999868440949588 .$$

This is about $4.21\cdot10^{29}$, and less than $4.3\cdot10^{29}$.

**Theorem.** For every $k\ge k_0$ there is a deck (Section 1) with $k$ colours and total weight $2k-2+\frac1{2024}$. Hence for every $k\ge k_0$ and all sufficiently large $n$ and $m$ (depending on $k$)

$$R_k(C_{2n})\gt\left(2k-2+\tfrac1{2025}\right)n,\qquad R_k(P_m)\gt\left(k-1+\tfrac1{4050}\right)m .$$

So for these $k$ the formulas $R_k(C_{2n})=2(k-1)n+o(n)$ and $R_k(P_m)=(k-1)m+o(m)$ are false. The page [Many colours](proof-cycles-many-colours.md) proves this, with a larger surplus, for all sufficiently large $k$, without a value for "sufficiently large". The present page gives a value.

Worked out with the help of an AI assistant. No human expert has read this proof.

**What we do not claim.**

- No complete deck is listed. Most of the deck is given by formulas, but the so-called hub colours are chosen by random coins. We prove that a good result of the coins exists; we do not exhibit one.
- We expect that the number $k_0$ is far from the truth. It is what this construction gives with simple estimates.
- Nothing is claimed for any $k\lt k_0$.
- We do not say how large $n$ and $m$ have to be.

**What is used from elsewhere.** From the page [Many colours](proof-cycles-many-colours.md) we use the definition of a deck and Lemma 1, which turns decks into colourings. That page also gives credit for the model. One theorem on prime numbers is quoted in Section 4 (Schoenfeld 1976). Hall's marriage theorem and Chernoff's inequality are standard. Everything else is proved here.

**What is checked by program and what is proved by hand.** The program [code/cycles_many_colours_explicit.py](code/cycles_many_colours_explicit.py) checks the finite facts: that any two cards of the printed table meet, the numbers of one block in Sections 3 and 4, and the numerical conditions (C1) to (C9) at one value $q_0$, with the value of $k_0$. These places are marked "by program". All lemmas are proved by hand, and so is the step from $q_0$ to all larger $q$. Section 10 describes the program.

Contents: 1 decks and plan; 2 table and main cards; 3 fillers of one block; 4 circle and templates; 5 colours of the blocks; 6 hub sets and coins; 7 a matching lemma; 8 all pairs meet; 9 conditions and all $k\ge k_0$; 10 the program.

## 1. Decks and plan

A **deck** with $k$ colours is a finite set of cards. Every card $x$ has a weight $w_x\gt0$, and in each of the $k$ colours it has exactly one label and one value, which is 0, $\frac12$ or 1. Labels of different colours are different. We ask two things.

- **Loads.** For every label the sum of weight times value over the cards with this label, called the load, is at most 1.
- **Meetings.** Two cards *meet* if in some colour they have the same label and values with sum at least 1. Any two cards meet, and every card meets itself, which means that it has a value $\frac12$ or $1$ somewhere.

Lemma 1 of the page [Many colours](proof-cycles-many-colours.md) says: if there is a deck with $k$ colours, $p$ cards and total weight $W$, then for every $n\ge2$ there is a colouring of a complete graph on at least $Wn-p$ vertices with $k$ colours and no one-coloured cycle of length $2n$ or more, and for every $m\ge3$ there is one on at least $\frac W2(m-1)-p$ vertices without a one-coloured path on $m$ vertices.

Let $W=2k-2+\frac1{2024}$. For large $n$ we have $Wn-p\ge(2k-2+\frac1{2025})n$, and for large $m$ we have $\frac W2(m-1)-p\ge(k-1+\frac1{4050})m$, because $\frac12\cdot\frac1{2024}=\frac1{4048}\gt\frac1{4050}$. So the statement about decks implies the one about Ramsey numbers. It remains to construct the decks.

**Constants.** Throughout

$$N=23,\qquad L=4048=2\cdot23\cdot88,\qquad d=\frac2L=\frac1{2024},\qquad M=200 .$$

We have $k=12B+q$ colours: $B$ blocks with 12 **main colours** each, and $q$ **exceptional colours**. The cards are *main cards*, which belong to the blocks and weigh 24 in each block, and *fillers*, each of weight $1/L$ and together of weight

$$W_F=2q-2+d .$$

So the deck has the weight $24B+2q-2+d=2k-2+\frac1{2024}$. The number of fillers is $v=LW_F=2L(q-1)+2$. We assume $q\ge q_0$, where

$$q_0=3200000000000000000=3.2\cdot10^{18},$$

and that $q$ is not divisible by $L+3=4051$, which is a prime number. Further conditions on $q$, called (C1) to (C9), are collected in Section 9. All of them are shown there for every $q\ge q_0$.

## 2. The table and the main cards

The table has 36 cards: $U_i$ for $i$ in $\mathbb Z_{12}$, of weight 1, called *cards U*, and $X_x$ for $x$ in $\mathbb Z_{24}$, called *cells*, of weight $\frac12$. There are labels $P_j$, $A_j$, $F_j$ for $j$ in $\mathbb Z_{12}$, and

- $U_i$ has the value 1 at $P_i$;
- $X_{2i}$ and $X_{2i+1}$ have the value 1 at $A_i$;
- $X_{2i-1}$ and $X_{2i}$ have the value 1 at $F_i$.

The *own* colour of $U_i$, $X_{2i}$, $X_{2i+1}$ is $i$. In the other main colours and at the other labels F the table below is used. Each row lists a card, then the main colours from 0 to 11, then the labels from $F_0$ to $F_{11}$, then a number. In the main colours `*` is the own colour, `P` and `A` mean value 0 at $P_j$ and $A_j$, and `t` means that the card is *third* at $j$. For the labels F, `#` is value 1, `0` is value 0 and `-` means that the card does not have the label.

```
U0  *PPPAAPAAPAt 000--------- 0      X6  Ptt*PAAtPtPP --0#-------0 0
U1  t*PPPAPAAAPA -000-------- 0      X7  PPA*ttttPtPP ----#-0000-- 0
U2  At*PPPAAPAPP --000------- 0      X8  tPtt*PAAAPPt 0--0#------- 1
U3  AAt*PPPPAPAA ---000------ 0      X9  APPA*ttttPPA -----#-00--- 0
U4  PAAt*PPPPAAP ----000----- 0      X10 ttPtt*PAPPPP 00--0#------ 0
U5  PPAAt*PPAAAA -----000---- 0      X11 AAPPA*ttPPPP ------#----- 3
U6  AAPAAt*PPPPP ------000--- 0      X12 PPtPtt*PtAtA -00--0#----- 0
U7  PPPAAAt*PPAA --0----000-- 0      X13 PPAPPA*ttttt 00-----#-000 0
U8  PPAPAPAt*PPA --------000- 1      X14 tttPPtt*PAPP 00-0--0#---- 0
U9  APPAPPAAt*PP ---------000 0      X15 AAtPPPA*ttPP ---0----#--- 2
U10 PAAPPPAPAt*P 0---------00 0      X16 ttPtPAtt*PtP -000---0#--0 0
U11 PPAPAPAPPAt* 00---------0 0      X17 AtPtPtPA*ttP ---0-00--#-0 0
X0  *PAAPPtPPAtt #----------0 1      X18 PttPAAPtt*PA ---0----0#-- 0
X1  *tttPPtPPAPA -#-00------- 0      X19 PAtPttPPA*tt ---000----#- 0
X2  t*PAAPtPPPtt 0#-------0-- 0      X20 tPPAAAPAtt*P -0-------0#- 2
X3  A*tttPttPPAP --#-00-0-0-- 0      X21 tPPtttPAPA*t -0--000----# 0
X4  tt*PAAPAtPtt -0#------000 0      X22 PAPtPAPAttt* ----0-----0# 1
X5  PA*tttPPtPAA ---#-00----- 0      X23 ttPAPtPtAPA* #-0--------- 0
```

There are two **quads**, the sets of cells

$$Q_1=\lbrace X_0,X_{12},X_{16},X_{20}\rbrace,\qquad Q_2=\lbrace X_{11},X_{15},X_{19},X_{23}\rbrace .$$

**Fact 1** (by program). Any two different cards of the table have a common label $P_j$, $A_j$ or $F_j$ at which one of them has the value 1, or they are cells of a common quad.

For a card $y$ let $w_y$ be its weight, $t_y$ the number of colours at which it is third, $\varphi_y$ the number of labels $F_j$ that it has, with value 0 or 1, $\kappa_y$ the number of quads that contain it (0 or 1), and $r_y$ the number at the end of its row. Put

$$m_y=\varphi_y+\kappa_y+r_y,\qquad\rho_y=2-\frac{w_y}N,\qquad s_y=(t_y+r_y)\rho_y .$$

**The main cards.** In each block every card $y$ of the table is replaced by $N$ **copies** $y_m$, $m=1,\dots,N$, of weight $w_y/N$. A block uses $K_1=12+2+N\sum_yr_y=267$ different exceptional colours: one for each $F_j$, one for each quad, and one for each triple $(y,c,m)$ with $1\le c\le r_y$ and $1\le m\le N$. We call these 267 items the *roles* of the block. Different blocks may use the same exceptional colour, but their labels are different. The copy $y_m$ has the following labels and values.

- *Main colours of its block.* In its own colour it has the value 1 at $P_i$ or $A_i$, as in the table. Where the table says value 0 at $P_j$ or $A_j$, it has this label and value. If $y$ is third at $j$, then $y_m$ has the value $\frac12$ at a label $(y,j,m)$ of its own.
- *The colours of the labels F.* If $y$ has the label $F_j$ in the table, then $y_m$ has it, with the same value.
- *The colours of the quads.* There is one label for each quad, and all copies of its four cells have the value $\frac12$ there.
- *The colours* $(y,c,m)$, $1\le c\le r_y$. Here $y_m$ has the value $\frac12$ at a label of its own, and no other main card has a label of this block in this colour.
- *Main colours of other blocks.* Order the blocks, and let $b$ come before $b'$. In every main colour $j$ of $b'$ the cells of $b$ have the value 0 at $A_j$ and the cards U of $b$ have the value 0 at $P_j$. In every main colour $j$ of $b$ the cells of $b'$ have the value 0 at $P_j$ and the cards U of $b'$ have the value 0 at $A_j$.

So far $y_m$ has a label in exactly $m_y$ exceptional colours. The other $q-m_y$ are **free** for $y_m$. The labels $(y,j,m)$ and the labels in the colours $(y,c,m)$ are the **own lines** of $y_m$. There are $t_y+r_y$ of them, and the table shows $t_y\ge1$ for every $y$.

**Lemma 1.** Any two main cards meet, and every main card meets itself.

*Proof.* Two copies of one card in the same block, equal or not, have the value 1 at the same label $P_i$ or $A_i$. Copies of two different cards in the same block meet by Fact 1: either at a common label $P_j$, $A_j$ or $F_j$ where one has the value 1, or at the label of a quad, with the values $\frac12$ and $\frac12$.

Now let the block $b$ come before $b'$. Two cells meet in the own colour of the cell of $b'$: this one has the value 1 at $A_i$, the other the value 0. Two cards U meet in the own colour of the one of $b'$, at $P_i$. A card $U_i$ of $b$ and a cell of $b'$ meet at $P_i$ in colour $i$ of $b$. A cell of $b$ and a card U of $b'$ meet at $A_i$ in the own colour $i$ of the cell. ∎

*Loads.* At $P_i$ only the copies of $U_i$ have the value 1, and their total weight is 1. At $A_i$ these are the copies of two cells, of total weight $\frac12+\frac12$; the same holds for $F_i$. At the label of a quad the load is $4\cdot\frac12\cdot\frac12=1$. No other card with a positive value will be put at these labels.

## 3. The fillers of one block

### 3.1 States

With respect to a given block every filler is in one of the following **states**.

- (+): value 0 at all $A_j$. (−): value 0 at all $P_j$.
- $(a_j)$: value $\frac12$ at a line of the main colour $j$, and value 0 at $A_i$ for all $i\ne j$.
- $(b_j)$: value $\frac12$ at a line of the main colour $j$, and value 0 at $P_i$ for all $i\ne j$.
- $(g_f)$: value 0 at all $P_j$, and value 0 at the label $F_f$ in its exceptional colour.
- $(x_y)$, for a card $y$ with $r_y\gt0$: value $\frac12$ at the line of $y_m$ in a colour $(y,c,m)$. In the main colours the value is 0 at all $A_j$ for a card U, and 0 at all $P_j$ for a cell.

The states other than (+) and (−) are called **special**. A filler is on the *A-side* if its state is (+), $(a_j)$, or $(x_y)$ with $y$ a card U. Otherwise it is on the *P-side*. So in every main colour a filler on the A-side is at $A_j$ or on a line, and one on the P-side is at $P_j$ or on a line.

The lines of a main colour $j$ are the lines $(y,j,m)$, whose fillers are in the state $(a_j)$ for a card U and in the state $(b_j)$ for a cell, and $\ell_j$ **free lines**, which carry no main card and have fillers in the states $(a_j)$ and $(b_j)$ in any mixture. Here

$$\ell_4=\ell_9=\ell_{11}=47,\qquad\ell_8=2,\qquad\ell_j=1\ \text{ for the other }j .$$

Every line is to have load exactly 1. So the fillers on a line of $y_m$ have the total weight $\rho_y=2-\frac{w_y}N$, and those on a free line have the total weight 2.

### 3.2 The numbers

Let $a_j$, $b_j$, $g_f$ also denote the total weight of the fillers in the states $(a_j)$, $(b_j)$, $(g_f)$. We ask for

$$\text{total weight of the P-side}=q+410,\qquad\text{total weight of the A-side}=W_F-q-410=q-412+d,\qquad(1)$$

$$b_i=412-d+s_y-m_y\quad\text{for }y=U_i,\qquad(2)$$

$$a_j+b_j=2\ell_j+N\sum\rho_y,\ \text{ the sum over the cards }y\text{ that are third at }j,\qquad(3)$$

$$g_f=\max\bigl(a_i+410-s_y+m_y\bigr)\ \text{ over the two cells }y\text{ with value 1 at }F_f,\text{ where }i\text{ is the own colour of }y .\qquad(4)$$

Let $E=\sum_fg_f+N\sum_yr_y\rho_y$. This is the weight of the fillers that have a label in an exceptional colour of the block.

**Fact 2** (by program). The numbers defined by (2), (3), (4) are positive multiples of $1/L$, and so are all $\rho_y$. The number $a_j$ is at least the weight needed on the lines $(y,j,m)$ of cards U, and $b_j$ at least the weight needed on those of cells. All blocks have

$$\sum_fg_f=\frac{1369705}{253},\qquad E=\frac{1496205}{253},\qquad 3026\text{ lines},\qquad K_0:=L\left(\sum_j(a_j+b_j)+E\right)=46134464 .$$

If $\rho$ runs over the filler weights of all 3026 lines, then

$$\sum_\rho\rho\left(\rho-\frac1L\right)-2E=\frac{2417}{4048}\gt0 .$$

For every cell $y$ the number in (4) exceeds the value of the bracket for $y$ by less than 1. Finally $m_y\le7$ for all $y$.

By (3) what remains of $a_j$ and $b_j$ for the free lines adds up to $2\ell_j$, so it fills the free lines exactly. $K_0$ is the number of special fillers of a block.

**Lemma 2.** Let $S$ be the set of the fillers that do not meet $y_m$ in the main colours of its block, at a label $F_j$ or on an own line. If $y$ is a card U, then $S$ has the weight $q-m_y$. If $y$ is a cell, then $S$ has a weight between $q-m_y-1$ and $q-m_y$. Moreover

- for $y=U_i$ the set $S$ consists of the A-side and the fillers $(b_i)$, without the fillers on the own lines of $y_m$;
- for a cell $y$ with own colour $i$ and value 1 at $F_f$ it consists of the P-side and the fillers $(a_i)$, without the fillers $(g_f)$ and those on the own lines of $y_m$.

*Proof.* All fillers have the value 0 at $P_j$, $A_j$, $F_j$, and there $y_m$ meets a filler only where $y_m$ has the value 1. On an own line $y_m$ meets all fillers of the line, with the values $\frac12$ and $\frac12$.

Let $y=U_i$. It has the value 1 only at $P_i$. The fillers at $P_i$ are those of the P-side that are not in the state $(b_i)$. So the fillers not at $P_i$ are the A-side and the fillers $(b_i)$. The fillers on the own lines are in states $(a_j)$ with $j\ne i$ or $(x_y)$, so they belong to the A-side. Hence by (1) and (2) the weight of $S$ is

$$(q-412+d)+b_i-s_y=q-m_y .$$

Let $y$ be a cell as above. It has the value 1 at $A_i$ and $F_f$. The fillers at $A_i$ are those of the A-side that are not in the state $(a_i)$. The fillers at $F_f$ are those in the state $(g_f)$, and the fillers on the own lines are in states $(b_j)$ with $j\ne i$ or $(x_y)$. These belong to the P-side, and no filler is in both sets. So $S$ is as stated and has the weight

$$(q+410)+a_i-g_f-s_y .$$

By (4) this is at most $q-m_y$, and by the last but one statement of Fact 2 it is larger than $q-m_y-1$. ∎

## 4. The circle and the templates

### 4.1 The default states

The fillers are the elements of $\mathbb Z_v$, placed on a circle. Recall that $v=2L(q-1)+2$ is even, so elements of $\mathbb Z_v$ are even or odd. For each of the two parities the $\frac v2$ fillers of this parity, in circular order, form a **chain**. In each block only $K_0$ fillers will be special. All others get the *default state*: (+) for even fillers and (−) for odd ones.

The A-side has the right weight (1) if and only if it has $L(q-412+d)$ members. By default it would have $\frac v2=L(q-1)+1$. Let $n_P$ be the number of even fillers on the P-side and $n_A$ the number of odd fillers on the A-side; all of them are special. Then (1) says

$$n_P-n_A=\frac v2-L(q-412+d)=411L-1 .\qquad(5)$$

### 4.2 Two kinds of templates

All fillers on one line get the same parity; we speak of *even* and *odd* lines. We use two kinds of blocks.

| | all | even in kind 1 | even in kind 2 |
|---|---|---|---|
| lines in main colours with a card U | 276 | 138 | 138 |
| lines in main colours with a cell | 2346 | 116 | 115 |
| lines in exceptional colours with a card U | 23 | 11 | 11 |
| lines in exceptional colours with a cell | 230 | 0 | 0 |
| free lines | 151 | 0 | 0 |
| fillers in the states $(g_f)$ | 21915280 | 1969639 | 1977647 |

All other lines and fillers are odd. Which lines of a kind are even does not matter, and neither does it matter which of the fillers $(g_f)$ are even. For a parity $\pi$ (0 for even, 1 for odd) let $h_\pi$ be the number of fillers of parity $\pi$ with a label in an exceptional colour of the block, and

$$\sigma_\pi=\sum\frac{n(n-1)}2-L\cdot h_\pi ,\qquad(6)$$

where the sum is over the lines of parity $\pi$ and $n$ is the number of fillers on the line.

**Fact 3** (by program). Both kinds satisfy (5). Their numbers are

| | $\sigma_0$ | $\sigma_1$ | $h_0$ | $h_1$ | even lines | odd lines |
|---|---|---|---|---|---|---|
| kind 1 | 65729576 | −60837568 | 2056759 | 21882521 | 265 | 2761 |
| kind 2 | 1253164 | 3638844 | 2064767 | 21874513 | 264 | 2762 |

In both kinds $\sigma_0+\sigma_1=\frac{L^2}2\cdot\frac{2417}{4048}=4892008$. We put

$$T=4892008,\qquad h=21882521,\qquad\Gamma=126567144 .$$

Then $\sigma_0\ge\frac T2$ in kind 1 and $\sigma_0\le\frac T2$ in kind 2, the two values of $\sigma_0$ differ by at most $\Gamma$, and $h$ is the largest of the numbers $h_\pi$.

### 4.3 Positions

A **template** is a block of kind 1 or 2 whose special fillers have been placed at $K_0$ different integers in $\lbrace0,1,\dots,\frac v2-2\rbrace$, the **places**, each of the right parity. From a template $\tau$ we obtain the blocks $(\tau,a)$ with $0\le a\lt\frac v2$: in the block $(\tau,a)$ the filler $p+2a$ of $\mathbb Z_v$ takes over the state, and the line if there is one, that $\tau$ has at the place $p$. All other fillers have their default states. Since $2a$ is even, parities are preserved, and (5) holds for every block. A template is *full* if all its $\frac v2$ blocks are used.

Let $J$ be the number of templates. The places are chosen as follows. Put $H_0=2L+6$. Separately for each parity, number the lines of this parity in all templates by different integers $l=0,1,2,\dots$. In Section 5 we shall forbid at most four numbers $l$ for each parity. By Fact 3 each template has at most 2762 lines of one parity, so numbers $l\le2762J+3$ suffice. From now on $P_0$ is not a label but a prime number with

$$2L(2762J+5)\lt P_0\le\left(1+\tfrac1{16597}\right)\cdot2L(2762J+5) .$$

*Quoted theorem* (L. Schoenfeld, Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II, Math. Comp. 30 (1976), Theorem 12): for $x\ge2010760$ there is a prime number between $x$ and $x+\frac x{16597}$. Since $2L(2762J+5)\gt2010760$, such a $P_0$ exists.

A line carries $n\le2L$ fillers. To the filler number $r$ on the line $l$, where $1\le r\le n$, we assign

$$Y(l,r)=r+4L\cdot\bigl((r^2+4Llr)\bmod P_0\bigr),$$

where the residue is taken in $\lbrace0,\dots,P_0-1\rbrace$. Its place is $H_0Y(l,r)$ if the line is even, and $H_0(Y(l,r)+\delta)+1$ if it is odd; here $\delta\ge0$ is an integer that depends only on the template. Finally the fillers in the states $(g_f)$ get places $H_0Y$ or $H_0Y+1$, according to their parity, with consecutive integers $Y$. The first of these is the next integer after the largest of the numbers $Y(l,r)$ on even lines and $Y(l,r)+\delta$ on odd lines of this template. First come the fillers with $f=0$, then those with $f=1$, and so on up to $f=11$.

**Lemma 3.** (i) For one parity consider all differences $Y(l,r')-Y(l,r)$, where $l\le2762J+3$ and $r\ne r'$ are in $\lbrace1,\dots,2L\rbrace$. They are different from each other for different triples $(l,r,r')$, and not 0.

(ii) For a suitable $\delta\le K_0^2$ any two places of a template differ by at least $2L+5$, and all places are at most $\frac v2-2$.

*Proof.* (i) Let $w=r'-r$, so $0\lt|w|\lt2L$. The difference is $w+4L\cdot D$, where $D$ is the difference of the two residues, so

$$D\equiv r'^2-r^2+4Llw=w\bigl(2(r+2Ll)+w\bigr)\pmod{P_0} .$$

The number $w+4LD$ determines $w$ modulo $4L$, hence $w$, and then the integer $D$. The prime $P_0$ is odd and larger than $2L$, so $w$ is invertible modulo $P_0$, and $r+2Ll$ is determined modulo $P_0$. Since $1\le r+2Ll\le2L(l+1)\lt P_0$, the number $r+2Ll$ itself is determined, and with it $l$ and $r$, because $1\le r\le2L$. Then $r'=r+w$ is determined too. The difference is not 0, as $w$ is not divisible by $4L$.

(ii) We show first that $Y(l,r)\ne Y(l',r')$ for different pairs $(l,r)$, $(l',r')$ of one parity. If $r\ne r'$, the two numbers are different modulo $4L$. If $r=r'$ and they are equal, then $4Lr(l-l')\equiv0$ modulo $P_0$, which is impossible, since $P_0$ is a prime that is larger than $2L$ and than all numbers $l$.

So two places on even lines differ by at least $H_0$, and the same is true for two places on odd lines. A place on an even line and one on an odd line differ by $|H_0(Y-Y'-\delta)-1|$, and this is at least $H_0-1=2L+5$ if $Y-Y'\ne\delta$. There are at most $K_0^2$ differences $Y-Y'$, so some $\delta$ in $\lbrace0,1,\dots,K_0^2\rbrace$ is not one of them. The places of the fillers $(g_f)$ belong to numbers $Y$ that are different from each other and larger than all others used; so here too two places differ by at least $H_0-1$.

All numbers $Y(l,r)$ are at most $4LP_0$. So all numbers used for the places are at most $4LP_0+K_0^2+K_0+1$, and (ii) follows from

$$H_0\bigl(4LP_0+K_0^2+K_0+3\bigr)\le\frac v2-2 .\qquad(\mathrm{C1})$$

This condition is one of those shown in Section 9. ∎

Two fillers $p+2a$, $p'+2a$ that come from places $p\lt p'$ of one block have the distances $p'-p$ and $v-(p'-p)$ on the circle. Since $p'-p\le\frac v2-2$, they are also at least $2L+5$ apart on the circle.

### 4.4 Partners

For fillers $z$, $z'$ we call the integer $u$ in $\lbrace0,\dots,v-1\rbrace$ with $z'=z+u$ the *forward distance* from $z$ to $z'$. If $z$ and $z'$ are on a common line of some block and the forward distance from $z$ to $z'$ is less than $\frac v2$, we call $z'$ a **forward partner** of $z$. Two fillers on a common line meet there, with the values $\frac12$ and $\frac12$.

Let $z$ have the parity $\pi$, let $\tau$ be a full template, and let $p\lt p'$ be two places on one line of $\tau$ of parity $\pi$. Then $z=p+2a$ for exactly one $a$ with $0\le a\lt\frac v2$. In the block $(\tau,a)$ the filler $z+(p'-p)$ is on the same line. So it is a forward partner of $z$. Here $p'-p=H_0(Y(l,r')-Y(l,r))$, since $\delta$ cancels on odd lines. By Lemma 3 (i) all these differences are different multiples of $H_0$, also for different templates. This proves the following statement.

(7) From all full templates together, a filler of parity $\pi$ has $\sum\frac{n(n-1)}2$ different forward partners. Here the sum is over all lines of this parity in the full templates, and $n$ is the number of fillers on the line. The partners have the parity of the filler, and their forward distances from it are positive multiples of $H_0$, at most $\frac v2-2$.

## 5. The exceptional colours of the blocks

Number the exceptional colours by $\mathbb Z_q$. Let a template $\tau$ be given. Each of its 267 roles $i$ gets a colour $C_i$ in $\mathbb Z_q$, and in the block $(\tau,a)$ the role $i$ is played by the colour $C_i+a$. The colours of the roles of one template must be different. And we must make sure that no filler gets a label in the same exceptional colour from two blocks.

A place is *labelled* if the state there has a label in an exceptional colour. This label belongs to one role $i$, the role of some $F_f$ or of some $(y,c,m)$; the quads have no fillers. For a labelled place $p$ let $\hat p=\lfloor\frac p2\rfloor$, and call $C_i-\hat p$ in $\mathbb Z_q$ the **number** of the place.

Let $z$ be a filler, as an integer in $\lbrace0,\dots,v-1\rbrace$, and $\hat z=\lfloor\frac z2\rfloor$. It sits at the place $p$ of $(\tau,a)$ if and only if $p$ has the parity of $z$ and $a\equiv\hat z-\hat p$ modulo $\frac v2$. Since $\hat z$ and $\hat p$ are in $\lbrace0,\dots,\frac v2-1\rbrace$, this means $a=\hat z-\hat p$ or $a=\hat z-\hat p+\frac v2$. As $\frac v2=L(q-1)+1\equiv1-L$ modulo $q$, the colour that $z$ gets there is $\hat z$ plus the number of the place, plus 0 or $1-L$. So $z$ never gets the same colour twice if

$$\text{the numbers of two labelled places of equal parity never differ by }0,\ L-1\text{ or }-(L-1)\text{ modulo }q .\qquad(8)$$

This is to hold for all pairs of different labelled places, in the same template or in different ones. We now choose the colours such that (8) holds, even without the restriction to equal parity.

*The roles* $F_f$. The places for $F_f$ in a template have the form $H_0Y$ or $H_0Y+1$ with consecutive $Y$. As $H_0=2(L+3)$, we have $\hat p=(L+3)Y$. So for every choice of the colour the numbers of these places form an arithmetic progression with the difference $L+3$. We go through the templates one after the other, and in each of them through $f=0,1,\dots,11$, and choose the colours such that all numbers together form one progression $0,L+3,2(L+3),\dots$: if $u$ places have been treated before, the colour for $F_f$ is $(L+3)u+\hat p$ with the last place $p$ for $F_f$. Then the last place has the number $(L+3)u$, the place before it the number $(L+3)(u+1)$, and so on. The progression has at most $JL\sum g_f$ terms, and we ask

$$(L+3)JL\sum_fg_f\le\frac q2 .\qquad(\mathrm{C5a})$$

So two of the numbers differ by a nonzero multiple of $L+3$ of absolute value less than $\frac q2$. Modulo $q$ this is not 0 and not $\pm(L-1)$.

The colours of $F_0,\dots,F_{11}$ in one template are different: if $f$ increases, both summands $(L+3)u$ and $\hat p$ increase, and the two increases together are less than $2(L+3)L\sum g_f\lt q$, if $J\ge2$.

*The roles* $(y,c,m)$. Each of these roles has one line, with at most $2L$ places. Let $l$ be the number of the line. Two places on it have numbers that differ by $\pm(L+3)D$ with $D=Y(l,r')-Y(l,r)$. By (C1) $0\lt|D|\lt4LP_0\lt\frac v{2H_0}\lt q$. Since $q$ is not divisible by the prime $L+3$, we get $(L+3)D\not\equiv0$ modulo $q$ for $0\lt|D|\lt q$: if $q$ divides $(L+3)D$, then $q$ divides $D$. For the same reason $(L+3)D\equiv L-1$ holds for at most one residue class of $D$, so for at most two integers $D$ with $|D|\lt q$, and $(L+3)D\equiv-(L-1)$ also for at most two. By Lemma 3 (i) each of these at most four integers $D$ is a difference $Y(l,r')-Y(l,r)$ for at most one number $l$. These at most four numbers $l$ are the ones that we do not use, for either parity. So (8) holds inside each role.

Now choose the colours $C$ of these roles one after the other, for all templates. Let $\Phi=JLE$; this is the number of labelled places in all templates. Each of the at most $2L$ places of the role, together with each of the labelled places treated before, excludes at most three values of $C$ by (8). Moreover $C$ must be different from the colours chosen for the other roles of the same template. So the choice is possible if

$$6L\Phi+K_1\lt q .\qquad(\mathrm{C5b})$$

*The quads.* No filler has a label there. So for each quad we take any colour that is different from the other 266 colours of the template.

This completes the choice of the blocks. For a filler $z$ let $\Phi_z$ be the set of the exceptional colours in which it gets a label from a block.

**Two remarks.** (a) Let $z$ have the parity $\pi$. For each place of parity $\pi$ of a template there is exactly one $a$ such that $z$ sits there in the block $(\tau,a)$. So a full template contributes exactly $h_\pi$ colours to $\Phi_z$, with its number $h_\pi$ from Fact 3, and a template that is not full contributes at most $h$. In particular $|\Phi_z|\le Jh$, and also $|\Phi_z|\le\Phi$.

(b) Every exceptional colour is in $\Phi_z$ for at most $L\Phi$ fillers $z$. For a labelled place of a template $\tau$ gives a label in a given colour only in the blocks $(\tau,a)$ with $a$ in one residue class modulo $q$, and there are at most $L$ such $a$ with $0\le a\lt L(q-1)+1$.

## 6. Hub sets and coins

**Hub sets.** Let $x$ be a filler and $\pi$ its parity. The following sets of $L$ fillers are called **hub sets**.

1. The $L$ consecutive members $x,x+2,\dots,x+2(L-1)$ of a chain.
2. The $L+1$ consecutive members $x,x+2,\dots,x+2L$ of a chain without one of the $L-1$ interior ones.
3. The $L-1$ consecutive members $x,x+2,\dots,x+2(L-2)$ of a chain together with one filler of the other parity, which is one of $x-1,x+1,\dots,x+2L-3$.

These are $1+(L-1)+L=2L$ sets for each $x$, at most $2Lv$ in all. The family is invariant under the rotations of the circle, and each set has $L$ elements. So *every filler lies in at most* $2L^2$ *hub sets*, and every hub set has a common element with at most

$$K=2L^3$$

hub sets, itself included.

**Lemma 4.** Let $S$ be obtained from a whole chain by deleting some fillers and inserting some fillers of the other parity, or from an arc of a chain by deleting some fillers. Let any two of the deleted and inserted fillers be at least $2L+5$ apart, and $|S|\gt2L$. Then any $L$ consecutive elements of $S$, in circular order, or in the order of the arc, form a hub set.

*Proof.* Call the deleted and inserted fillers modified. Between two modified fillers that follow each other there are at least $2L+4$ other elements of $\mathbb Z_v$, so at least $L+2$ of the chain, and all of them are in $S$. Now take $L$ consecutive elements of $S$. We look at the modified fillers that are inserted and among these $L$ elements, or deleted and between the first and the last of them. There is at most one: if there were two, at least $L+2$ elements of $S$ between them would be among our $L$ elements. If there is none, we have a set of type 1. If there is one and it is deleted, we have type 2. If it is inserted, the other $L-1$ elements are consecutive in the chain, and the inserted one lies between two of them, or directly before the first or directly after the last. This is type 3. ∎

**Coins.** For a hub set $I$ let $\Phi_I$ be the union of the $\Phi_z$ with $z\in I$. Let $\lambda\gt0$ be a number, fixed in Section 9, and $p=\lambda/q$; from now on $p$ is this probability and no longer a place. For every hub set $I$ and every exceptional colour $f\notin\Phi_I$ toss a coin that shows heads with probability $p$; all coins are independent. We say that $I$ **keeps** $f$ if the coin of $(I,f)$ shows heads and no other hub set $I'$ with $I\cap I'\ne\emptyset$ has heads at $f$. In this case we introduce a label in the colour $f$, called a **hub**, at which exactly the $L$ members of $I$ have the value 1. Its load is $L\cdot\frac1L=1$. By the definition a filler is in at most one hub of each colour, and in no hub of a colour in $\Phi_z$.

Put $p_1=p(1-5Kp)$.

**Lemma 5.** Let $5Kp\le\frac1{20}$. Let $f$ be a colour and $\mathcal L$ a set of $r$ hub sets that have a coin at $f$, such that every hub set has a common element with at most $D$ members of $\mathcal L$, where $pD\le\frac12$. Then the probability that no member of $\mathcal L$ keeps $f$ is at most $(1-p_1)^r\le e^{-p_1r}$. The same is true under the condition that certain coins at $f$ show heads and certain others show tails, if the hub sets of the former have no common element with any member of $\mathcal L$ and those of the latter are not in $\mathcal L$.

*Proof.* We keep $D$ fixed. For $r\ge1$ let $\gamma(r)$ be the largest probability of this kind, over all sets $\mathcal L$ with $r$ members and all conditions that are allowed. For $r\le0$ put $\gamma(r)=1$. If a set $\mathcal L$ has more than $r$ members, the probability is also at most $\gamma(r)$, since we can pass to a subset. Put $x=1-p_1$. We show $\gamma(r)\le x^r$ by induction on $r$; for $r\le0$ it is true.

Let $r\ge1$. We uncover the coin at $f$ of one member $I$ of $\mathcal L$. If it shows tails, we go on with $\mathcal L$ without $I$, and $I$ has a known tail. The conditional probability is at most $\gamma(r-1)$. If it shows heads, which has probability $p$, we uncover all further coins at $f$ of hub sets that have a common element with $I$. Let $Z$ be the number of heads among the newly uncovered ones. If $Z=0$, then $I$ keeps $f$, because the heads known before belong to hub sets that are disjoint from $I$. If $Z\ge1$, we drop from $\mathcal L$ all members that have a common element with $I$, among them $I$, and all that have a common element with one of the $Z$ hub sets with these heads. These are at most $D(1+Z)$ members. The coins of the remaining members are still unknown, and the known heads belong to hub sets that are disjoint from them. So the conditional probability is at most $\gamma(r-D(1+Z))$. The probability of $Z=i$ is at most $\binom Kip^i\le(Kp)^i$. Hence

$$\gamma(r)\le(1-p)\gamma(r-1)+p\sum_{i\ge1}(Kp)^i\gamma(r-D(1+i)) .$$

Since $x\ge1-p$, we have $x^D\ge1-pD\ge\frac12$. So by induction $\gamma(r-D(1+i))\le x^r2^{1+i}$, and

$$\sum_{i\ge1}(Kp)^i2^{1+i}=\frac{4Kp}{1-2Kp}\le5Kp ,$$

because $2Kp\le\frac1{50}$. Together, using $1-p=x-5Kp^2$,

$$\gamma(r)\le x^r\left(\frac{1-p}x+5Kp^2\right)=x^r\left(1-\frac{5Kp^2}x+5Kp^2\right)\le x^r .$$

This completes the induction. ∎

Coins at different colours are independent. So for different colours the bounds of Lemma 5 can be multiplied.

## 7. A matching lemma

Put $\varepsilon=\frac1{2000}$, $\theta=\frac1{200}$, $\eta=\frac1{10}$, and

$$l_1=p_1\bigl((1-\theta)(1-\varepsilon)-\eta\bigr)q,\qquad l_2=p_1\left(\tfrac12(1-\varepsilon)-\eta\right)q,$$

$$R=\lambda^2e^{2+2pLM-l_1},\qquad z_0=\left(\frac e\theta\right)^2e^{-l_2},\qquad H=2qe^{-l_1}\left(1+\frac{eR}{1-R}\right)+4z_0^{\theta(1-\varepsilon)q} .$$

Let $\mathcal T_1,\dots,\mathcal T_M$ be families of hub sets and $\mathcal D_1,\dots,\mathcal D_M$ sets of exceptional colours, all fixed before the coins are tossed, such that

- the members of each $\mathcal T_o$ are pairwise disjoint, and no hub set is in two of the families;
- $|\mathcal T_o|=|\mathcal D_o|=\mu_o$ with $(1-\varepsilon)q\le\mu_o\le q$;
- $|\Phi_I|\le\eta q$ for every $I$ in $\mathcal T_o$, and every colour is in $\Phi_I$ for at most $\eta q$ members $I$ of $\mathcal T_o$.

**Lemma 6.** Let $5Kp\le\frac1{20}$, $pLM\le\frac12$, $R\le\frac12$ and $z_0\le\frac12$. The probability that for no $o$ there is a bijection $I\mapsto f(I)$ from $\mathcal T_o$ to $\mathcal D_o$ such that every $I$ in $\mathcal T_o$ keeps $f(I)$ is at most $H^M$. The same is true under the condition that all coins of certain hub sets at the colours in the sets $\mathcal D_o$ show tails, if none of these hub sets is in one of the families.

*Proof.* *Step 1, one family.* Let $\mu=\mu_o$, and consider the bipartite graph between $\mathcal T_o$ and $\mathcal D_o$ whose edges are the pairs $(I,f)$ such that $I$ keeps $f$. Suppose that there is no bijection as desired. By Hall's theorem there is a set $A$ on one of the two sides with fewer than $|A|$ neighbours. Among all such sets on both sides take one with the least number $t$ of elements. Let $A'$ be the set of its neighbours, and $A''$ the complement of $A'$ on the other side. Then:

- $|A'|=t-1$. If $A$ had fewer neighbours, we could remove one element of $A$.
- Every element of $A'$ has at least two neighbours in $A$. If some element had only one neighbour, we could remove this neighbour from $A$; the remaining $t-1$ elements would have at most $t-2$ neighbours.
- $t\le\frac{\mu+1}2$. For $A''$ has $\mu-t+1$ elements, and its neighbours are outside $A$, so there are at most $\mu-t$ of them. By the choice of $A$ we get $t\le\mu-t+1$.

So no pair in $A\times A''$ is an edge. We call a pair $(I,f)$ *allowed* if $f\notin\Phi_I$. Each element of $A$ is in at most $\eta q$ pairs that are not allowed. So there is a set of at least $t(\mu-t+1-\eta q)$ allowed pairs, all pairs in $A\times A''$ that are allowed, none of which is an edge.

A *configuration* for $o$ consists of the side, of sets $A$, $A'$ with $|A|=t\le\frac{\mu+1}2$, $|A'|=t-1$, and, if $2\le t\le\theta\mu$, of two elements of $A$ for each element of $A'$. Let $V_o$ be the set of the $2(t-1)$ pairs given by these choices; it is empty if $t=1$ or $t\gt\theta\mu$. Let $N_o$ be the set of the allowed pairs in $A\times A''$. We have shown: if there is no bijection for $o$, then for some configuration all pairs in $V_o$ are edges, so their coins show heads, and no pair in $N_o$ is an edge.

*Step 2, all families.* We sum over all ways to choose one configuration for each $o=1,\dots,M$. Let $V$ and $\mathcal N$ be the unions of the $V_o$ and the $N_o$. These unions are disjoint, and $V\cap\mathcal N=\emptyset$, because no hub set is in two families. We may assume that all pairs in $V$ are allowed. The probability that their coins show heads is $p^{|V|}$. Under this condition we consider, for each colour $f$, the set $\mathcal L_f$ of the hub sets $I'$ with $(I',f)\in\mathcal N$ that are disjoint from all $I$ with $(I,f)\in V$. Every hub set has $L$ elements, so it has a common element with at most $L$ members of each $\mathcal T_o$ and with at most $LM$ members of all families. So each pair in $V$ removes at most $LM$ pairs of $\mathcal N$, and

$$\sum_f|\mathcal L_f|\ge|\mathcal N|-LM|V| .$$

By Lemma 5 with $D=LM$, applied to each colour $f$, the probability that no pair in $\mathcal N$ is an edge is, under the condition, at most $e^{-p_1(|\mathcal N|-LM|V|)}$. The additional tails in the last statement of Lemma 6 are allowed in Lemma 5. So for given configurations the probability is at most

$$\prod_{o=1}^Mp^{|V_o|}e^{pLM|V_o|}e^{-p_1|N_o|} .$$

This is a product over $o$. So the sum over all choices is at most the product of the sums over the configurations for the single $o$. It remains to show that for each $o$

$$\sum p^{|V_o|}e^{pLM|V_o|}e^{-p_1|N_o|}\le H .$$

*Step 3, the sum for one family.* We consider one side; the other gives the same bound. First let $t\le\theta\mu$. Then $p_1|N_o|\ge p_1t((1-\theta)\mu-\eta q)\ge tl_1$. For $t=1$ the sum is at most $\mu e^{-l_1}\le qe^{-l_1}$. For $t\ge2$ we use $\binom\mu j\le(e\mu/j)^j$ and $\binom t2=\frac{t(t-1)}2$. The number of configurations is at most

$$\binom\mu t\binom\mu{t-1}\binom t2^{t-1}\le\frac{e\mu}t\left(\frac{e\mu}t\cdot\frac{e\mu}{t-1}\cdot\frac{t(t-1)}2\right)^{t-1}=\frac{e\mu}t\left(\frac{e^2\mu^2}2\right)^{t-1}\le e\cdot q\left(e^2\mu^2\right)^{t-1}.$$

As $\mu p\le\lambda$, the terms with this $t$ contribute at most

$$e\cdot q\left(e^2\mu^2p^2e^{2pLM}\right)^{t-1}e^{-tl_1}\le e\cdot qe^{-l_1}\left(\lambda^2e^{2+2pLM-l_1}\right)^{t-1}=e\cdot qe^{-l_1}R^{t-1}.$$

The sum over all $t\le\theta\mu$ is at most $qe^{-l_1}(1+\frac{eR}{1-R})$.

Now let $\theta\mu\lt t\le\frac{\mu+1}2$. Then $\mu-t+1\ge\frac\mu2$, so $p_1|N_o|\ge tl_2$. The function $(e\mu/j)^j$ is increasing for $0\lt j\le\mu$. So $\binom\mu t$ and $\binom\mu{t-1}$ are both at most $(e\mu/t)^t\le(e/\theta)^t$, and the terms with this $t$ contribute at most $z_0^t$. As $z_0\le\frac12$, the sum over all $t\gt\theta\mu$ is at most $2z_0^{\theta\mu}\le2z_0^{\theta(1-\varepsilon)q}$. Both sides together give $H$. ∎

## 8. All pairs meet

The blocks are fixed. We list the events that may fail and estimate their probabilities. Let $B$ be the number of blocks and $J\ge2$ the number of templates. All templates are full except possibly one. We use the following conditions.

$$5Kp\le\frac1{2000},\qquad pLM\le\frac1{2000}.\qquad(\mathrm{C4})$$

$$L\Phi\le\eta q .\qquad(\mathrm{C6})$$

By the remarks in Section 5, $|\Phi_I|\le L\Phi\le\eta q$ for every hub set $I$, and every colour is in $\Phi_I$ for at most $L\Phi\le\eta q$ members of a family of disjoint hub sets. So the last condition on the families in Lemma 6 holds for all families of disjoint hub sets. Also $L\ge2M+1$.

Let $m_0=2L^2\lambda$, and let $s$ be an integer with $s\ge1.0005m_0$. The next condition is

$$Jh+s+12\le\varepsilon q .\qquad(\mathrm{C7})$$

### 8.1 Main cards and fillers

Let $y_m$ be a main card, and let $S$ be the set from Lemma 2. By the default states of Section 4.1, $S$ arises from a chain, the even one for a card U and the odd one for a cell, by deleting and inserting special fillers of the block. Indeed, a filler in the state (+) is in $S$ exactly for the cards U, and a filler in the state (−) exactly for the cells. By Lemma 3 (ii) and the remark after it the special fillers are at least $2L+5$ apart.

By Lemma 2 $|S|\le L(q-m_y)$. If $|S|$ is not divisible by $L$, we add to $S$ fewer than $L$ fillers from one own line of $y_m$ until it is; there is an own line, and it carries $L\rho_y\ge L$ fillers, none of them in $S$. Still $|S|\le L(q-m_y)$, since the right side is divisible by $L$, and still $S$ arises from a chain by modifications at special fillers. So Lemma 4 applies. Put $\mu=|S|/L$. By Lemma 2, Fact 2 and (C7)

$$(1-\varepsilon)q\le q-m_y-1\le\mu\le q-m_y .$$

For $o=1,\dots,M$ cut $S$, in circular order and beginning with its element number $o$, into $\mu$ sets of $L$ consecutive elements. Let $\mathcal T_o$ be the family of these sets. The first elements of two such sets, from the same or from different families, are different. Here we use $M\lt L$ and that $L$ divides $|S|$. As $|S|\gt2L$, the sets are different too, so no set occurs in two families. Let $\mathcal D_o=\mathcal D$ be a set of $\mu$ colours that are free for $y_m$. All this is fixed before the coins are tossed. By Lemma 6, with probability at least $1-H^M$ there are an $o$ and a bijection $I\mapsto f(I)$ from $\mathcal T_o$ to $\mathcal D$ such that every $I$ keeps $f(I)$. Then we give $y_m$ in the colour $f(I)$ the value 0 at the hub of $I$. So $y_m$ meets all members of $S$ and hence all fillers. In the other free colours $y_m$ gets the value 0 at a label that no other card has.

### 8.2 Few heads at a filler

Let (E) be the event that for every filler $z$ at most $s$ coins of hub sets that contain $z$ show heads. For a given $z$ there are at most $2L^2q$ such coins, so the expected number of heads is at most $2L^2qp=m_0$. By Chernoff's inequality the probability of more than $(1+\vartheta)m_0$ heads is then at most $e^{-\vartheta^2m_0/3}$ for $0\lt\vartheta\le1$. With $\vartheta=0.0005$ this is $e^{-m_0/(1.2\cdot10^7)}$. So if

$$1.2\cdot10^7\cdot\ln(8v)\le m_0=2L^2\lambda ,\qquad(\mathrm{C3})$$

then (E) fails with probability at most $v\cdot\frac1{8v}=\frac18$.

### 8.3 Pairs of fillers at distance at most $L$

Let $z$ and $z'=z+u$ with $0\le u\le L$. They lie together in at least $\frac L2$ hub sets. If $u=2i$ is even, $i\le\frac L2$, they lie in $L-i$ sets of type 1. If $u=2i+1$ is odd, then $i\le\frac L2-1$, since $L$ is even. A set of type 3 with the chain part $x,x+2,\dots,x+2(L-2)$ and the inserted filler $z'$ contains $z=x+2j$ if $0\le j\le L-2$, and $z'=x+2(j+i)+1$ is an allowed inserted filler if $j+i\le L-2$. So there are $L-1-i\ge\frac L2$ such sets.

Choose $\frac L2$ common hub sets. For a colour $f$ let $r_f$ be the number of those that have a coin at $f$. Since $|\Phi_I|\le\eta q$, we have $\sum_fr_f\ge\frac L2(1-\eta)q$. By Lemma 5 with $D=\frac L2$ the probability that none of the chosen sets keeps any colour is at most $e^{-p_1\frac L2(1-\eta)q}$. If one of them keeps a colour, $z$ and $z'$ meet at the hub, with the values 1 and 1. There are $v(L+1)$ pairs $(z,u)$. For $u=0$ we see that every filler meets itself.

### 8.4 Other pairs of fillers

If $z$ and $z'$ are at distance more than $L$ on the circle, the forward distance from one of them to the other is in $\lbrace L+1,\dots,\frac v2\rbrace$. So it suffices that every filler $z$ meets all fillers at these forward distances. Let $z$ be given, with parity $\pi$.

*The deleted partners.* Let $G'$ be the number of full templates and suppose

$$\frac{G'T}2-\Gamma\ge L(h+s+1) .\qquad(\mathrm{C2})$$

The kinds of the full templates were chosen before the places and colours of Sections 4 and 5, in the following way, which depends only on $G'$. Let the number of full templates of kind 1 be the least one for which the sum of $\sigma_0$ over the full templates is at least $\frac{G'T}2$. This is possible, since $\sigma_0\ge\frac T2$ in kind 1. If this number is 0, the sum is at most $\frac{G'T}2$, since $\sigma_0\le\frac T2$ in kind 2. Otherwise one template of kind 2 instead of kind 1 would make the sum smaller than $\frac{G'T}2$. So in both cases the sum of $\sigma_0$ is at most $\frac{G'T}2+\Gamma$. So the sum of $\sigma_1$ over the full templates is at least $\frac{G'T}2-\Gamma$. By (C2) for both parities the sum of $\sigma_\pi$ over the full templates is at least $L(h+s+1)$.

By (7) and remark (a) of Section 5 the number of forward partners of $z$ is at least

$$\sum\frac{n(n-1)}2=\sum_\tau\sigma_\pi+L\sum_\tau h_\pi\ge L(h+s+1)+L\bigl(|\Phi_z|-h\bigr)=L(|\Phi_z|+s+1) ,$$

where $\tau$ runs over the full templates. Here we used that the one template that may not be full contributes at most $h$ to $|\Phi_z|$. So we can choose a set of exactly $\Delta=L(|\Phi_z|+s+1)$ forward partners of $z$ from (7). We call them deleted. They meet $z$ on lines.

*The families.* Let $o\in\lbrace1,\dots,M\rbrace$. For each of the two parities consider the chain of this parity without the deleted partners. Let $x$ be its first member at forward distance at least $L+1$ from $z$; this distance is $L+1$ or $L+2$, as the deleted partners have forward distances at least $H_0=2L+6$. Begin $o-1$ places before $x$, that is, with the filler $x-2(o-1)$. Its forward distance from $z$ is at least $L+1-2(M-1)\gt0$. Starting there, cut the chain without the deleted partners into sets of $L$ consecutive elements until all members at forward distance at most $\frac v2$ are covered. Since the deleted partners are at least $H_0$ apart and at forward distance at most $\frac v2-2$, the last set ends at forward distance less than $\frac v2+2L+4$. So none of the sets contains $z$. By Lemma 4 all of them are hub sets. Let $\mathcal T_o$ be the family of the sets for both parities. Its members are pairwise disjoint, and for different $o$ all sets are different, because $M\lt L$.

*The number of sets.* There are $\frac v2-L$ fillers at forward distances $L+1,\dots,\frac v2$. So both chains together contain $\frac v2-L-\Delta+2(o-1)$ elements that have to be covered. Covering $n$ elements takes at most $\frac{n+L-1}L$ sets. So

$$|\mathcal T_o|\le\frac1L\left(\frac v2-L-\Delta+2(o-1)+2(L-1)\right)=q-\frac\Delta L+\frac{2(o-1)-1}L\lt q+1-\frac\Delta L=q-|\Phi_z|-s ,$$

where we used $\frac v2=L(q-1)+1$ and $2M\lt L$. On the other hand

$$|\mathcal T_o|\ge\frac1L\left(\frac v2-L-\Delta\right)\gt q-2-\frac\Delta L=q-|\Phi_z|-s-3\ge(1-\varepsilon)q$$

by (C7).

*The colours.* We uncover all coins of the hub sets that contain $z$, and suppose that at most $s$ of them show heads. Let $\mathcal C_z$ be the set of the colours $f\notin\Phi_z$ such that no hub set containing $z$ has heads at $f$. Then $|\mathcal C_z|\ge q-|\Phi_z|-s\ge|\mathcal T_o|$ for all $o$. Let $\mathcal D_o$ be a subset of $\mathcal C_z$ with $|\mathcal T_o|$ elements, chosen by a fixed rule from the uncovered coins. The other coins are still independent. At the colours of $\mathcal C_z$ the uncovered coins show tails, and their hub sets are in none of the families, because these consist of hub sets without $z$. So Lemma 6, with its last statement, applies. With conditional probability at least $1-H^M$ there are an $o$ and a bijection $I\mapsto f(I)$ from $\mathcal T_o$ to $\mathcal D_o$ such that every $I$ keeps $f(I)$. We then give $z$ in the colour $f(I)$ the value 0 at the hub of $I$. In this colour $z$ has no other label, since $f(I)\notin\Phi_z$ and $z$ is in no hub of this colour.

Now $z$ meets every filler at a forward distance from $L+1$ to $\frac v2$: either it is a deleted partner, or it lies in a member $I$ of $\mathcal T_o$ and has the value 1 at the hub of $I$, where $z$ has the value 0. If $z$ still has no label in some exceptional colour, it gets there the value 0 at a label that no other card has.

### 8.5 A good result of the coins exists

There are $36NB=828B\le414Jv$ main cards and $v$ fillers. So the expected number of failures in 8.1 to 8.4 is at most

$$(414Jv+v)H^M+v(L+1)e^{-p_1\frac L2(1-\eta)q}+\frac18 .\qquad(\mathrm{C8})$$

Condition (C8) says that this number is less than 1. Then there is a result of the coins without any failure. Fix it.

*It is a deck.* Every card has exactly one label and value in each colour. For main cards this is clear from Section 2 and 8.1. A filler has one label in each main colour by its state for the block. In an exceptional colour it has a label from exactly one of the following: one block, if the colour is in $\Phi_z$, and only one by (8); a hub that contains it, and only one; its bijection in 8.4; or a label of its own. *Loads:* the labels $P_j$, $A_j$, $F_j$ and those of the quads have load 1 by Section 2, because fillers have the value 0 at $P_j$, $A_j$, $F_j$ and no label at the quads. Lines have load 1 by 3.1, and hubs have load 1. At all other labels the values are 0. *Meetings:* main cards meet by Lemma 1, main cards and fillers by 8.1, fillers by 8.3 and 8.4. The weight is $2k-2+\frac1{2024}$ by Section 1. So we have proved:

**Proposition.** Let $q\ge q_0$ be not divisible by 4051, let $B$ be a positive integer, and let $G'=\lfloor B/\frac v2\rfloor$ and $J=\lceil B/\frac v2\rceil\ge2$ be the numbers of full templates and of templates. If $\lambda\gt0$ and an integer $s\ge1.0005\cdot2L^2\lambda$ satisfy (C1) to (C8), then there is a deck with $k=12B+q$ colours and weight $2k-2+\frac1{2024}$.

The conditions $R\le\frac12$ and $z_0\le\frac12$ of Lemma 6 are counted as part of (C8).

## 9. The conditions, and all $k\ge k_0$

**Choice of the parameters.** Let

$$\beta=\left(1-\tfrac1{2000}\right)\bigl((1-\theta)(1-\varepsilon)-\eta\bigr),$$

let $\lambda(q)$ be the least multiple of $10^{-12}$ that is at least $\frac{1.01\ln q+1}\beta$, and put

$$s(q)=\lceil1.0005\cdot2L^2\lambda(q)\rceil,\qquad G(q)=\left\lceil\frac{2\bigl(L(h+s(q)+1)+\Gamma\bigr)}T\right\rceil .$$

We write $v(q)=2L(q-1)+2$. We shall use $G(q)$ or $G(q)+1$ full templates and at most one that is not full. So (C2) holds by the definition of $G(q)$, and $J\le G(q)+2$. We need one more condition:

$$24L\bigl(G(q)+1\bigr)+2\le\tfrac12v(q) .\qquad(\mathrm{C9})$$

**Upper bounds without rounding.** Put $\lambda^-=\frac{1.01\ln q+1}\beta$ and

$$\lambda^+=\lambda^-+10^{-12},\quad s^+=1.0005\cdot2L^2\lambda^++1,\quad G^+=\frac{2\bigl(L(h+s^++1)+\Gamma\bigr)}T+1,\quad J^+=G^++2 .$$

Then $\lambda^-\le\lambda(q)\le\lambda^+$, $s(q)\le s^+$, $G(q)\le G^+$ and $J\le J^+$. Each of the numbers with a plus sign has the form $\alpha\ln q+\alpha'$ with constants $\alpha,\alpha'\gt0$.

**Fact 4** (by program, with rigorous bounds for logarithms and exponentials). At $q=q_0$ the conditions (C1) and (C3) to (C9) hold if $\lambda$, $s$, $G$, $J$ are replaced by their upper bounds on the sides where they make the condition harder, $\lambda$ by $\lambda^-$ where a lower bound is needed, $P_0$ by its upper bound in Section 4.3, $v$ by $2Lq$ in (C3) and (C8), and, in (C8), $p_1$ by $(1-\frac1{2000})\frac{\lambda^-}q$, $2pLM$ by $\frac1{1000}$. The bounds for $R$ and $z_0$ are then less than $\frac12$, and the quotients of the left and the right side are at most

| (C1) | (C3) | (C4) | (C5a) | (C5b) | (C6) | (C7) | (C8) | (C9) |
|---|---|---|---|---|---|---|---|---|
| 0.62 | 0.40 | 0.03 | 0.16 | 0.50 | 0.83 | 0.04 | 0.13 | $10^{-10}$ |

Moreover $\lambda(q_0)=49.253979963882$, $s(q_0)=1614988469$, $G(q_0)=2708982$, and the bound for $H$ is less than $0.4806$.

**Lemma 7.** With $\lambda=\lambda(q)$ and $s=s(q)$ the conditions (C1) and (C3) to (C9) hold for every $q\ge q_0$ and every $J\le G(q)+2$.

*Proof.* We show that the quotients in Fact 4 do not increase with $q$. We use two simple remarks. For $\alpha,\alpha'\gt0$ the function $(\alpha\ln q+\alpha')/q$ is decreasing for $q\gt e$, and so is $(\alpha\ln q+\alpha')/(q-\alpha'')$ for a constant $\alpha''\ge0$ and $q\gt\max(e,\alpha'')$.

(C1), (C4), (C5a), (C5b), (C6), (C7), (C9): the left side has the form $\alpha\ln q+\alpha'$, divided by $q$ in the case of (C4), and the right side is a constant in (C4), and otherwise a constant multiple of $q$ or $q$ times $L$ minus a constant. So the remarks apply.

(C3): with $v\le2Lq$ the quotient is a constant times $\frac{\ln q+\ln(16L)}{1.01\ln q+1}$. This is decreasing, since $\ln(16L)\gt1$.

(C8): By (C4) $p_1\ge(1-\frac1{2000})\frac\lambda q$. So $l_1\ge\beta\lambda^-=1.01\ln q+1$, and $qe^{-l_1}\le e^{-1}q^{-0.01}$. Further

$$R\le(\lambda^+)^2e^{2+\frac1{1000}-1}q^{-1.01} ,$$

and the right side is decreasing, as $(\alpha\ln q+\alpha')^2/q$ is decreasing for $\ln q\gt2$. The bound for $l_2$ increases with $q$, so the bound for $z_0$ decreases. At $q_0$ both bounds are less than $\frac12$, so they are for all $q\ge q_0$. Let $H^+$ be the resulting bound for $H$. The function $q^{0.01}H^+$ is decreasing. For the first summand of $H$ this is clear, and for the second it holds because $q^{0.01}z^{\theta(1-\varepsilon)q}$ with a fixed $z\le\frac12$ has the logarithmic derivative $\frac{0.01}q+\theta(1-\varepsilon)\ln z\lt0$. Since $M=200$, the first summand of (C8) is at most

$$2Lq(414J^++1)(H^+)^{200}=2L\cdot\frac{414J^++1}q\cdot\bigl(q^{0.01}H^+\bigr)^{200} ,$$

a product of decreasing functions. The second summand is at most $2Lq(L+1)e^{-\alpha\ln q-\alpha'}$ with $\alpha=(1-\frac1{2000})\frac{1.01}\beta\cdot\frac L2(1-\eta)\gt1$ and some $\alpha'\gt0$, so it is decreasing too. ∎

**Growth of the number of templates.** The functions $\lambda(q)$, $s(q)$, $G(q)$ do not decrease. And for $q_0\le q\le q'\le q+24$ we have

$$G(q')\le G(q)+1 .\qquad(9)$$

For $\frac{1.01}\beta(\ln q'-\ln q)\le\frac{1.01\cdot24}{\beta q}\lt10^{-12}$. So $\lambda(q')\le\lambda(q)+10^{-12}$. Then $1.0005\cdot2L^2\lambda$ increases by less than 1, so $s$ increases by at most 1, and $G$ increases by at most 1, because $2L\lt T$.

**All large numbers of colours.** We have

$$k_0=12\bigl(G(q_0)+1\bigr)\cdot\tfrac12v(q_0)+2q_0 .$$

Let $k\ge k_0$. We call an integer $q\ge q_0$ *admissible* if $q\equiv k$ modulo 12 and $q$ is not divisible by 4051. Of two consecutive integers $q$, $q+12$ with $q\equiv k$ modulo 12 at most one is divisible by 4051. So there is an admissible $q_1\le q_0+23$, and after each admissible $q$ there is another one that is at most $q+24$. Consider the inequality

$$12G(q)\cdot\tfrac12v(q)+q\le k .\qquad(10)$$

It holds for $q_1$. By (9) its left side is then at most

$$12\bigl(G(q_0)+1\bigr)\left(\tfrac12v(q_0)+23L\right)+q_0+23\le k_0 ,$$

since $12(G(q_0)+1)\cdot23L+23\le q_0$. The left side of (10) tends to infinity, so there is a largest admissible $q$ with (10). Put $B=\frac{k-q}{12}$. This is an integer, and $B\ge G(q)\cdot\frac12v(q)$. Let $q'\le q+24$ be the next admissible number. It violates (10). So by (9)

$$12B=k-q\lt12\bigl(G(q)+1\bigr)\left(\tfrac12v(q)+24L\right)+24 ,$$

and by (C9)

$$B\lt\bigl(G(q)+1\bigr)\cdot\tfrac12v(q)+24L\bigl(G(q)+1\bigr)+2\le\bigl(G(q)+2\bigr)\cdot\tfrac12v(q) .$$

So the $B$ blocks are given by $G(q)$ or $G(q)+1$ full templates and at most one that is not full, and $J\le G(q)+2$. Clearly $J\ge2$. By Lemma 7 and the definition of $G(q)$ all conditions (C1) to (C8) hold. The Proposition gives a deck with $12B+q=k$ colours and weight $2k-2+\frac1{2024}$. With Section 1 the Theorem is proved. ∎

## 10. The program

Run `python3 code/cycles_many_colours_explicit.py`. It needs only the standard library and takes well under a minute. It calculates with integers and fractions. Logarithms and exponentials come from the module `decimal` with 60 digits, whose functions `ln` and `exp` are correctly rounded; every value is replaced by a lower and an upper bound. It prints one or two lines for each part and ends with `ALL CHECKS HOLD`, or stops with `FAILED` and exit status 1.

Used by the proof:

1. Fact 1, for all 630 pairs of cards, from the labels and values. Every pair in fact meets at exactly one label. The proof does not need "exactly one", but the program insists on it, because then every change of a letter in the table is noticed.
2. Fact 2. In addition all states of fillers of a block are written out with their labels, all loads of a block are added up, and the weight of the fillers that a main card does not meet is found by comparing labels. This confirms Lemma 2 for all 36 cards.
3. Fact 3.
4. Fact 4, the other numerical statements of Section 9, and the value of $k_0$. The conditions are also evaluated at five larger $q$, as a test of Lemma 7.

Tests, not used by the proof:

5. The number of hub sets, the hub sets at a filler and at a pair of near fillers, and Lemma 4 on random examples, for the values 4, 6, 10 in place of $L$; Lemma 5 in eight small cases by listing all results of the coins; the places and colours of Sections 4 and 5 for a small invented block with two full templates, where Lemma 3, the numbers and distances in (7), and the consequence of (8), that no filler gets a colour twice, are verified directly.
6. More than 2000 damaged inputs: every change of one letter in the table, every change of one cell in a quad, changes of the numbers $r_y$, of the numbers of free lines and of the kinds of templates, and two values of $q$ that are too small. All must be rejected.

The program does not construct a complete deck. Lemmas 3 to 7 are proved by hand. The program tests Lemmas 3 to 5 in small cases and Lemma 7 at five values of $q$; it does not test Lemma 6.
