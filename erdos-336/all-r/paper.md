# The maximal exact order of a basis of order $r$: $h(r)=\lfloor r(r+4)/3\rfloor$ for every $r\ge 2$

**Nikhil Kadalge**

*Draft, December 2026. Not peer reviewed.*

## Abstract

A set $A$ of non-negative integers is a basis of order $r$ if every sufficiently large integer is a sum of at most $r$
elements of $A$, and it has exact order $k$ if $k$ is the least integer such that every sufficiently large integer is
a sum of exactly $k$ elements of $A$. Erdős and Graham asked for $h(r)$, the largest exact order of a basis of order $r$
that has an exact order (Erdős problem 336). By results of Plagne (2004), as recorded on the problem page,
$\lfloor r(r+4)/3\rfloor \le h(r) \le r(r+1)/2+\lceil (r-1)/3\rceil$. We determine $h(r)$ exactly for all $r$:
$$h(r)=\left\lfloor \frac{r(r+4)}{3}\right\rfloor \qquad (r\ge 2).$$
The upper bound is proved in the following form: if $B$ is a set of non-negative integers such that every large integer
is a sum of at most $r$ elements of $B$ and the differences of $B$ have greatest common divisor $1$, then every large
integer is a sum of exactly $T(r)=\lfloor r(r+4)/3\rfloor$ elements of $B$. A reduction, valid for every $r$, turns
this statement into a finite combinatorial statement about "pair profiles" (Lemma CX). Lemma CX is proved for every
$r\ge 6$ by a case analysis with several dozen terminal cases. Each case is closed, on its range of $r$, by a proof
written out in full, by an exhaustive or exact finite computation, or by both, and the ranges meet. Every finite
computation in the chain has been carried out by two independently written programs, or by one program whose output
consists of certificates that a separately written checker verifies. The proof is computer-assisted. The
cases $r = 4, 5$ rest on Lean-checked proofs by the author; the case $r = 3$ and the lower bound for $r > 80$ rest on the
literature.

---------------------------------------------------------------------------------------------------------------

## 1. Introduction

### 1.1 The problem

Throughout, $\mathbb N=\{0,1,2,\dots\}$. For $A\subseteq\mathbb N$ and $j\ge1$ let $jA$ be the set of sums of exactly $j$
elements of $A$, repetitions allowed.

- $A$ is a **basis of order $r$** if every sufficiently large integer lies in $A\cup 2A\cup\dots\cup rA$, i.e. is a
  sum of at most $r$ elements of $A$. ("Order $r$" means order *at most* $r$: a basis of order $r-1$ is also a basis
  of order $r$.)
- $A$ has **exact order $k$** if every sufficiently large integer lies in $kA$, i.e. is a sum of exactly $k$ elements
  of $A$, and $k$ is least with this property.
- $h(r)$ is the largest finite $k$ such that some basis $A\subseteq\mathbb N$ of order $r$ has exact order $k$.

This is the function of Erdős problem 336 [EP336], as defined there: for $r\ge2$, $h(r)$ is the maximal finite $k$
for which there is a basis $A\subseteq\mathbb N$ of order $r$ (every large integer is a sum of at most $r$ elements of
$A$) and exact order $k$ (every large integer is a sum of exactly $k$ elements of $A$). The element $0$ may or may not
belong to $A$; this does not change $h(r)$ (Section 2.5). That the maximum exists, i.e. that the exact orders of
bases of order $r$ are bounded, is part of Theorem 1. The relation of $h$ to the function $g$ of Erdős and Graham and
to the function $X$ studied by Plagne is discussed in Section 2.5.

Not every basis of order $r$ has an exact order: the set of odd numbers is a basis of order $2$, and no $kA$ contains integers of both parities. If
$A$ has an exact order, then the differences of $A$ have greatest common divisor $1$ (Section 2.2). Conversely, if the
differences have greatest common divisor $1$ and $A$ is a basis of order $r$, then $A$ has an exact order; for us this
also follows from Theorem 2 below, which bounds it by $T(r)$.

### 1.2 History

The question goes back to Erdős and Graham [EG80], who studied exact orders of bases and proved $h(2)=4$. Nash
[Na93] proved $h(3)=7$. Plagne [Pl04], working with the function $X$ of Erdős and Graham (Section 2.5), proved bounds
which the problem page [EP336] records for $h$: for every $r\ge2$,
$$\left\lfloor\frac{r(r+4)}{3}\right\rfloor \;\le\; h(r)\;\le\;\frac{r(r+1)}{2}+\left\lceil\frac{r-1}{3}\right\rceil .$$
The lower bound comes from periodic examples: for suitable $a$, the set of positive integers congruent to $a$ or $a+1$
modulo $T(r)+1$ is a basis of order $r$ with exact order $T(r)$ (Section 2.3). The upper bound equals the lower bound
for $r=2,3$ ($4$ and $7$), and for $r\ge4$ the two bounds differ, for instance $10\le h(4)\le 11$,
$15\le h(5)\le 17$, $20\le h(6)\le 23$. Plagne also records that a proof of $X(4)=10$, for a closely related function
$X$ of Erdős and Graham, was announced by Li around 1989 and not published. For background on sumsets of the form
$iA\cap(i+1)A$ without Kneser's theorem, in general groups, see [LLP15]. Plagne also remarks [Pl04, p. 1719] that
some specialists expect the true order of growth to be close to the lower bound. The problem page [EP336] asks for
$\lim_{r\to\infty}h(r)/r^2$ and records $1/3\le\liminf\le\limsup\le1/2$ (from the bounds of Grekos and of Nash).

**Related work.** Three recent groups of claims concern $h(r)$.

- *The limit.* C. Snyder posted on the erdosproblems.com forum for problem 336 (proof claim of 15 July 2026) the claim
  that $\lim_{r\to\infty}h(r)/r^2$ exists and equals $1/3$, with a proof formalised in Lean 4 [Sn26]. A second Lean
  proof of the same limit, $h(r)/r^2\to1/3$, was merged in December 2026 into the public repository
  `lefttosolve2/open-math-agents` [OMA26]. These results give the leading term of $h(r)$ but no exact values. (In the
  Lean formalisation of [Sn26], $h(r)$ is the maximum over bases of order *at most* $r$, as here.) The upper bound
  of [Sn26] goes through finite cyclic groups and sets with doubling less than $9/4$; [Sn26] describes its route as
  starting from a 2020 argument of Lev, with two gaps of the printed argument repaired. Lev's structure theorem for
  sets $A$ in finite cyclic groups with $|2A|<\tfrac94|A|$ is [Le20]. A preprint of A. Henriksson [He26] (Zenodo, 8 December 2026)
  claims, with a computer-assisted proof, that the maximum $h(r)$ exists for every $r\ge2$ and that
  $\lim h(r)/r^2=1/3$, together with a structural theorem for bases of large exact order; it gives no exact values.
- *Individual values for $4\le r\le35$.* A series of preprints posted on isitsolved.com between 12 and 14 December 2026
  [IIS26] claims, for each single $r$ with $4\le r\le35$, that $h(r)=\lfloor r(r+4)/3\rfloor$; each preprint treats one
  fixed $r$, and the proofs are computer-assisted. The results are stated there both for $h(r)$ and for $X(r)$. The
  preprints are marked there as not yet reviewed, and they state that the bound for all $r$ remains open.
- *The author's earlier work.* The author determined $h(r)$ for $r=4,\dots,11$, with $h(r)=\lfloor r(r+4)/3\rfloor$ in
  each case: $h(4)=10$, $h(5)=15$, $h(6)=20$, $h(7)=25$, $h(8)=32$, $h(9)=39$, $h(10)=46$, $h(11)=55$. Those proofs are
  elementary and their upper-bound statements are formalised in Lean 4. The cases $r=4,5$ are archived on Zenodo
  [Ka26a], the cases $r=4,5,6$ in a second version of that record [Ka26b], and the cases $r=4,\dots,11$ are in a public
  GitHub repository [Ka26c].

The result of this paper is the statement for **every** $r$ (Theorem 1). It contains each of the individual values
above. The question as posed on the problem page [EP336] asks for $\lim h(r)/r^2$; this limit is a corollary of
Theorem 1, since $T(r)/r^2\to1/3$, but it was already claimed in [Sn26], [OMA26] and [He26]. What is new here is the
exact value of $h(r)$ for every $r$, equivalently the upper bound $h(r)\le\lfloor r(r+4)/3\rfloor$ for every $r$.
At the time of writing the problem page [EP336] lists problem 336 as open.

### 1.3 Result

> **Theorem 1.** For every integer $r\ge2$,
> $$h(r)=\left\lfloor\frac{r(r+4)}{3}\right\rfloor .$$

So we determine $h(r)$ exactly for all $r$. By Plagne's lower bound, Theorem 1 is equivalent to the upper bound
$h(r)\le T(r)$, which we prove in the following form.

> **Theorem 2 (G(r)).** Let $r\ge2$ and $T=T(r)=\lfloor r(r+4)/3\rfloor$. Let $B\subseteq\mathbb N$ satisfy
> - **Reach($r$):** every sufficiently large integer lies in $B\cup2B\cup\dots\cup rB$, and
> - **Spread:** the differences $b-b'$ ($b,b'\in B$) have greatest common divisor $1$.
>
> Then every sufficiently large integer lies in $TB$.

### 1.4 Nature of the proof, and what it rests on

The proof of Theorem 2 has three layers.

1. **A reduction valid for every $r\ge2$** (Section 3, Appendix A). Theorem 2 for a given $r$ follows from a finite
   statement TS1($r$) about the $(r+1)!$ vectors $b=(b_1,\dots,b_r)$ with $b_d\in\{1,\dots,r+1-d\}\cup\{\infty\}$
   ("pair profiles"). By a graph-theoretic reformulation (Theorem C), TS1($r$) is equivalent to **Lemma CX($r$)**: every
   profile whose pair graph is connected generates an $r$-term run of consecutive integers with top at most $T-1$.
   The reduction is fully proved by hand.
2. **Lemma CX($r$) for $r\ge6$** (Sections 4–6). For $r=6,\dots,15$ it is verified by machine-checkable certificates.
   For $r\ge16$, a decision tree sends every minimal connected profile to one of a list of terminal cases ("leaves"); each leaf
   is closed on its range by a proof written out in full, by a finite computation, or by both. The computations are
   exhaustive enumerations with certificates, exact evaluations of explicit bounds, and exhaustive searches in two
   abstract models whose soundness is proved (Section 6.3).
3. **Small $r$** (Section 7). $r=2$ follows from the reduction and a brute-force check of TS1(2) (and is classical);
   $r=3$ rests on the literature; $r=4,5$ rest on the author's Lean-checked proofs, since TS1(4) and TS1(5) are false;
   $r=6,\dots,11$ have two independent proofs (certificates and Lean).

This is a **computer-assisted proof**. Section 6 says exactly what is computed, by which programs, and why the
abstract models used by some of the programs are sound; Section 8 lists what is taken from the literature. Every
finite computation on which the chain depends has been carried out by at least two independently written programs, or
by one program whose certificates are verified by an independently written checker; in addition, every computed range
in the thin strip (Section 4.4) either meets or overlaps a range proved by hand, or covers its leaf completely. The hand proofs are long, and the case analysis has many
branches; the full texts are in Appendices B–E. We do not claim that the argument is short or that it is the natural
one.

### 1.5 Organisation

Section 2 derives Theorem 1 from Theorem 2 and relates $h$ to the functions $g$ and $X$ of the literature. Section 3 states the reduction of Theorem 2 to Lemma CX and the tools used
in every leaf (minimal profiles, the cover form, the Prefix Lemma). Section 4 describes the decision tree, its leaves
and the ranges in which each leaf is proved. Section 5 states the leaves proved by hand and the two lemmas on
compatible label sets. Section 6 describes the computer-assisted part. Section 7 treats $r\le 15$, Section 8
what rests on the literature. The ancillary files are listed after the references. Appendix A contains the full proof
of the reduction; Appendices B–D contain the proofs of the leaves; Appendix E contains the proofs of the two lemmas on
compatible label sets (Section 5.3) and of the soundness theorem for the quotient model (Section 6.3).

---------------------------------------------------------------------------------------------------------------

## 2. The main theorem and its relation to $h(r)$

### 2.1 Notation

$T=T(r)=\lfloor r(r+4)/3\rfloor$. Note $T-r=\lfloor r(r+1)/3\rfloor\ge2$ and $T\ge 2r$ for $r\ge2$. The first values
are

| $r$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $T(r)$ | 4 | 7 | 10 | 15 | 20 | 25 | 32 | 39 | 46 | 55 | 64 | 73 | 84 | 95 | 106 | 119 | 132 |

$[u,v]$ denotes the integer interval $\{u,u+1,\dots,v\}$.

### 2.2 Theorem 2 implies $h(r)\le T(r)$

**Lemma 2.1.** Let $A\subseteq\mathbb N$ have an exact order $k$. Then $A$ satisfies Spread.

*Proof.* Let $d\ge1$ divide every difference of $A$ and fix $a\in A$. Every element of $kA$ is congruent to $ka$
modulo $d$. Since $kA$ contains all large integers, it contains two consecutive integers, so $d=1$. ∎

**Lemma 2.2.** If $kA$ contains all sufficiently large integers and $A\neq\emptyset$, then so does $(k+1)A$.

*Proof.* Fix $a\in A$; for large $n$, $n-a\in kA$, so $n\in(k+1)A$. ∎

*Proof of $h(r)\le T(r)$ from Theorem 2.* Let $A$ be a basis of order $r$ with exact order $k$. Then $A$ satisfies
Reach($r$) (a basis of order $r$ represents every large integer as a sum of between $1$ and $r$ elements; sums of no
elements play no role for large integers) and Spread (Lemma 2.1). By Theorem 2, $TA$ contains all large integers, and
by minimality of $k$ we get $k\le T$. ∎

The argument does not depend on whether "basis of order $r$" asks for every large integer or for every integer to be
represented: Theorem 2 only uses Reach($r$), which both readings imply.

### 2.3 The lower bound

**Proposition 2.3 (Plagne [Pl04]).** For every $r\ge2$ there is a residue $a$ modulo $N=T(r)+1$ such that the $r$
intervals $ja+[0,j]$ $(j=1,\dots,r)$ cover $\mathbb Z/N$. For such $a$, the set
$B=\{n\ge1: n\bmod N\in\{a,a+1\}\}$ is a basis of order $r$ with exact order $T(r)$.

*Why the set has exact order $T$ once $a$ exists.* Modulo $N$, $jB$ consists of the residues $ja+[0,j]$, which
are $j+1$ residues for $j\le T$. So for $j<T$, $jB$ misses at least $N-(j+1)\ge1$ residue class, and $jB$ does not
contain all large integers; $TB$ meets every class, and since $B$ contains all large integers of its two classes,
$TB$ contains all large integers. Reach($r$) is the covering property. ∎

The existence of $a$ for every $r$ is Plagne's theorem, which we cite. Independently of it, a covering residue $a$
was found by direct search for every $r\in[2,80]$ (Section 6.1, item (L)); for instance
$a=2,2,2,6,8,7,9,11,10,12,14,13,15,17$ for $r=2,\dots,15$. For $r>80$ the lower bound rests on [Pl04] alone
(Section 8).

Theorem 1 follows from Theorem 2 and Proposition 2.3.

### 2.4 How each $r$ is covered

| $r$ | proof of Theorem 2 for this $r$ | kind |
|---|---|---|
| 2 | reduction (Section 3) + TS1(2) by brute force over all $3!=6$ profiles; also [EG80], and Plagne's upper bound equals $4=T(2)$ | proved + small computation; literature |
| 3 | Nash [Na93]; also Plagne's upper bound equals $7=T(3)$. TS1(3) is false, so the reduction does not apply | literature |
| 4, 5 | the author's proofs of Theorem 2 for $r=4,5$, formalised in Lean 4 [Ka26a, Ka26b, Ka26c]. TS1(4), TS1(5) are false | proved; Lean (+ the passage of Section 2.2) |
| 6–11 | reduction + TS1($r$) certificates (Section 7); independently, the author's Lean 4 proofs ([Ka26b] for $r=6$; [Ka26c] for $r=6,\dots,11$) | verified by computer; Lean |
| 12–15 | reduction + TS1($r$) certificates | verified by computer |
| 16–18 | reduction + Lemma CX via the decision tree; the main case is settled by exhaustive enumeration | tree (proved + verified by computer) |
| $\ge19$ | reduction + Lemma CX via the decision tree (Sections 4–6) | tree (proved + verified by computer) |

### 2.5 Conventions, and the functions $g$ and $X$

The definition of Section 1.1 leaves two conventions open: whether $0\in A$ is allowed, and whether "basis of order
$r$" means order *at most* $r$ (as on the problem page, and as here) or order *exactly* $r$. Neither affects the value.

Let $h^{+}(r)$ be defined as $h(r)$ but with $A\subseteq\{1,2,3,\dots\}$. Say that $A$ has **order exactly $r$** if
$A$ is a basis of order $r$ but not of order $r-1$ (for $r=1$: $A$ contains all large integers). Let $g(r)$ (resp.
$g^{+}(r)$) be the largest exact order of a set $A\subseteq\mathbb N$ (resp. $A\subseteq\{1,2,\dots\}$) that has order
exactly $r$ and has an exact order.

**Proposition 2.4.** For every $r\ge2$, $h(r)=h^{+}(r)=g(r)=g^{+}(r)=\lfloor r(r+4)/3\rfloor$.

*Proof.* $h^{+}(r)\le h(r)\le T(r)$, since the class of $h^{+}$ is a subclass and by Theorem 1; and the set $B$ of
Proposition 2.3 consists of positive integers, so $h^{+}(r)\ge T(r)$. For $g$: every basis of order $r$ has order
exactly $r'$ for a unique $r'\in[1,r]$, and a basis of order $r-1$ is a basis of order $r$. Hence
$h(r)=\max(g(r),h(r-1))$ for $r\ge2$, where a maximum over an empty class is ignored, and $h(1)=1$ (a basis of order $1$
contains all large integers, so its exact order is $1$). Put $T(1)=1$. Since $r(r+4)-(r-1)(r+3)=2r+3\ge7$, we have
$T(r)>T(r-1)$ for $r\ge2$. So $h(r)=T(r)>T(r-1)=h(r-1)$ (Theorem 1 for $r-1\ge2$, and $h(1)=1$), and therefore the
maximum $h(r)=\max(g(r),h(r-1))$ is attained by $g(r)$: $g(r)=T(r)$. The same argument with $h^{+}$ gives
$g^{+}(r)=T(r)$. ∎

So it does not matter whether $0$ may belong to $A$, nor whether "order $r$" is read as "at most $r$" or "exactly $r$".
(For readings in which every positive integer, not only every large one, must be represented, the upper bound
$h(r)\le T(r)$ still holds by the remark at the end of Section 2.2; we do not consider that reading further.)

**Erdős and Graham's $g$.** Erdős and Graham [EG80, p. 203] denote the largest exact order of a basis of order $r$ by
$g(r)$. Whichever of the readings above is taken (order at most $r$ or exactly $r$; with or without $0\in A$), their
function is one of $h$, $h^{+}$, $g$, $g^{+}$, and Proposition 2.4 gives $g(r)=\lfloor r(r+4)/3\rfloor$ for every $r\ge2$.

**Plagne's $X$.** The function $X$ of Erdős and Graham, studied by Plagne [Pl04], is defined through deletion: it
concerns the order of $A\setminus\{a\}$, where $A$ is a basis of order $r$ and $a\in A$ is an element such that
$A\setminus\{a\}$ is still a basis. This is a different function from $h$. Theorem 1 is a statement about $h$ only; we
claim no value of $X(r)$. From [Pl04] the proof of Theorem 1 uses only the existence of the covering residue $a$ of
Proposition 2.3, which yields a basis of order $r$ with exact order $T(r)$ and hence a lower bound for $h$ itself.
Plagne's upper bound is quoted in Section 1.2 for comparison, and as a second reference for $r=2,3$ (Section 2.4).
The author's earlier write-ups [Ka26c] likewise state their results for $h$ and do not claim values of $X$.

---------------------------------------------------------------------------------------------------------------

## 3. Reduction of Theorem 2 to Lemma CX

The full proofs of this section are in Appendix A (Sections A.2–A.7) and Appendix B, §B.1.

### 3.1 Prefix triples and saturating points

If $0\in B$ then $jB\subseteq(j+1)B$ for all $j$, so $B\cup\dots\cup rB=rB\subseteq TB$ and Theorem 2 is immediate. So
let $B\subseteq[1,\infty)$. For $A\subseteq[1,\infty)$ and $c\ge1$ the **level set** of $c$ is
$\Delta_A(c)=\{j\ge1: c\in jA\}$. Level sets are additive ($\Delta(c)+\Delta(c')\subseteq\Delta(c+c')$) and depend only on
$A\cap[1,c]$.

A **prefix triple** for $r$ is $(A,n_0,x)$ with $2\le n_0\le x$ and $A\subseteq[1,x]$ such that (C) every
$c\in[n_0,x]$ has $\Delta_A(c)\cap[1,r]\neq\emptyset$, and (S) $A\cap[1,n_0]$ has at least two elements and its
differences have gcd $1$. A point $c$ is **saturating** if $\Delta_A(c)\supseteq[T-r,T-1]$.

- (Lemma A.2.3) If $[n_0,\infty)\subseteq B\cup\dots\cup rB$ and $c$ is saturating for $B$, then $c+[n_0,\infty)\subseteq TB$.
- (Lemma A.2.4, run lemma) If $\Delta_A(c)\supseteq[s,s+r-1]$ with $s\le T-r$, then $c+(T-r-s)\min A$ is saturating.
- (Proposition A.2.5) If every prefix triple with $x\ge Cn_0$ has a saturating point $c\le Cn_0$ ("UZ($r,C$)"), then
  Theorem 2 holds for $r$, with $TB\supseteq[(C+1)n_0,\infty)$ for any $n_0$ such that $[n_0,\infty)\subseteq B\cup\dots\cup rB$
  and the differences of $B\cap[1,n_0]$ have gcd 1.

### 3.2 Pair profiles, runs, and 1-badness

A **pair** is $(i,j)$ with $1\le i<j\le r+1$. A **profile** is a vector $b=(b_1,\dots,b_r)$ with
$b_d\in[1,r+1-d]\cup\{\infty\}$; its pair set $P(b)=\{(i,i+d): b_d\le i\le r+1-d\}$ is up-closed, and every up-closed set
of pairs arises in this way. There are $(r+1)!$ profiles. The **profile of a prefix triple at $Y$** records, for each
$d$, the least $i$ such that some $u\le Y$ has $\{i,i+d\}\subseteq\Delta_A(u)$.

The **generators** of $b$ are $g_d=\{b_d,b_d+d\}$ ($b_d<\infty$). An **$r$-run** of $b$ is an interval $[s,s+r-1]$ contained
in a Minkowski sum of copies of generators; $\operatorname{mintop}(b)$ is the least top $s+r-1$ of an $r$-run. The profile is
**$T$-run-free** if $\operatorname{mintop}(b)\ge T$. (Lemma A.4.3) If a prefix triple has no saturating point $c\le x$, its profile at
any $Y$ with $(T-r)Y\le x$ is $T$-run-free.

From $P(b)$ one builds a successor digraph on $[1,r]$ (climbs $h\to h+1$ and drops $h\to s$ for $(s,h+1)\in P(b)$), its
largest self-supporting subset $\Lambda_0=\operatorname{Core}([1,r])$, and an equivalence relation $\sim$ on $\Lambda_0$ (Definition A.5.3).
The profile is **1-bad** if $1\in\Lambda_0$ and $1$ lies in the core of its own $\sim$-class (Definition A.7.1).

- (Theorem A.7.2) For every prefix triple and every $Y$ with $(r^2+3r+1)n_0\le Y\le x$, the profile at $Y$ is 1-bad. The
  proof combines a pruning lemma, a splitting lemma built on a Fine–Wilf-type connectivity lemma for shifts by a set
  of integers with gcd 1 (Lemmas A.3.1, A.3.2), and the trivial fact that an interval $[\alpha,\beta]$ with $\beta>r\alpha$ must
  contain an element of $A$ (Lemma A.6.3).
- (Lemma A.7.3, monotonicity) If $b'\le b$ coordinatewise, then 1-badness passes from $b$ to $b'$, and every run of $b$ gives a
  run of $b'$ with smaller top.

> **TS1($r$).** No profile is both $T$-run-free and 1-bad.

> **Theorem 3.1 (Theorem A.7.4 and Proposition A.2.5).** Let $r\ge2$. If TS1($r$) holds, then Theorem 2 holds for $r$.
> Quantitatively, if $0\notin B$, $[n_0,\infty)\subseteq B\cup\dots\cup rB$ and the differences of $B\cap[1,n_0]$ have
> gcd 1, then $TB\supseteq[(C_r+1)n_0,\infty)$ with $C_r=(T-r)(r^2+3r+1)$.

TS1(2) holds (all 6 profiles checked), TS1(3), TS1(4), TS1(5) are false (Section 7), and TS1($r$) holds for every
$r\ge6$ by the rest of this paper.

### 3.3 The pair graph and Lemma CX

**Definition 3.2.** The **pair graph** $H(P)$ of a profile has vertex set $[1,r]$ and edges
- $\{x,y\}$ for every $(x,y)\in P(b)$ with $y\le r$ (pair edges), and
- $\{s_1,s_2\}$ whenever $(s_1,r+1),(s_2,r+1),(s_1+1,s_2+1)\in P(b)$ (top edges).

A present difference $\delta$ contributes the pair edges $\{x,x+\delta\}$, $x\in[b_\delta,r-\delta]$, and at most one top edge, at
position $b_\delta-1$.

> **Theorem C.** A profile is 1-bad if and only if its pair graph $H(P)$ is connected.

The proof is in Appendix B, §B.1. Combining Theorem C with Lemma A.7.3:

> **Lemma CX($r$).** Every profile $b$ whose pair graph $H(P)$ is connected has $\operatorname{mintop}(b)\le T-1$.

TS1($r$) is equivalent to CX($r$). By Theorem 3.1, **Theorem 2 for $r\ge6$ follows from Lemma CX($r$)**. The rest of the
paper (except Section 7) proves Lemma CX($r$) for every $r\ge6$.

### 3.4 Tools used in every leaf

**Notation.** $D$ is the set of present differences ($b_d<\infty$); $\tau_d=b_d+d$ is the top of $g_d$; $l_d$ is the number
of $H$-edges of difference $d$. A **bounded coprime pair (BCP)** is a pair of coprime $p<q$ in $D$ with
$\max(b_p,b_q)+p+q\le r+2$. A **bottom-1 difference** is a $d\in D$ with $b_d=1$; every connected profile has one (vertex
1 needs an edge).

**Minimal profiles.** Raising a bottom or deleting a difference only removes pairs, so by Lemma A.7.3(ii) it only
increases mintop; it creates no new BCP and no new bottom-1 difference. Hence it suffices to prove CX for **minimal**
connected profiles: those for which raising any single bottom by one, or deleting any single difference, disconnects
$H$. All leaves are applied to minimal profiles.

**Case L.** A connected profile is in **case L** if it has no BCP and every bottom-1 difference $d$ has $2d>r+3$. In case
L we write $n=d_1$ for the least bottom-1 difference and $m=r-n$; then $m\le n-4$. A **label** is a $d\in D$, $d\neq n$,
read as a residue modulo $n$; an **edge label** has $l_d\ge1$, a **helper** has $l_d=0$; a **lift** is a label $n+\rho$,
$1\le\rho\le m$.

**The cover form** (Appendix B, §B.4, fact (C)). Let $b_n=1$, and let $F$ be a multiset of labels whose sub-multiset sums
meet every residue modulo $n$. Let $M$ be the largest, over the residues $t$ modulo $n$, of the least sub-multiset sum
of $F$ that is $\equiv t$. Then $\lceil (M+r)/n\rceil-1$ copies of $g_n=\{1,n+1\}$ together with the generators of
$F$ give an $r$-run with top $\sum_F b+\lceil (M+r)/n\rceil -1+M-n+r$. Hence
$$C(F):=\sum_{d\in F} b_d+M+\left\lceil\frac{M+r}{n}\right\rceil\;\le\;\mathrm{TGT}:=T+n-r\quad\Longrightarrow\quad\operatorname{mintop}(b)\le T-1 .$$
$C(F)$ is increasing in each $b_d$, and the conclusion remains valid if $M$ is replaced by any upper bound. A
**crude count** for a cover with $K$ labels, all with $\tau\le r+1$, is
$C\le K(r+1)+\lceil (K+1)r/n\rceil$.

**The Prefix Lemma** (Appendix B, §B.3). For $\delta\in D$, the upper endpoints of the $H$-edges of difference $\delta$
are exactly $[r-l_\delta+1,r]$, and
$$l_\delta=r+1+t_\delta-b_\delta-\delta,\qquad t_\delta\in\{0,1\},$$
where $t_\delta=1$ if and only if $b_\delta\ge2$ and the two **helpers** $l_\delta$ and $l_\delta+\delta$ both lie in
$D$. In particular $\tau_\delta\le r+2-l_\delta$. *Corollary (the quotient graph).* If $b_n=1$ with $n\le r<2n-3$, let
$Q$ be the graph on $\mathbb Z/n$ with edges $\{y,y+\delta\}$, $0\le y<l_\delta$, for the labels $\delta$. Then
$H$ is connected if and only if $Q$ is connected.

**Arcs.** If $\theta$ is a unit modulo $n$ with representative $A\in[1,n/2)$ and a label $d\equiv j\theta$, then $d$ has
$|j|$ arcs of length $l_d$ on the $\theta$-cycle of $\mathbb Z/n$, starting at $0,A,\dots,(j-1)A$ ($j>0$) or at
$n-|j|A,\dots,n-A$ ($j<0$). **Lemma PC** (Appendix C, §C.13): if $Q$ is connected then the union of all arcs, for any
assignment of the $j$'s, misses at most one point of $\mathbb Z/n$. **The Reach Lemma** (Appendix B, §B.12): an arc starting at $s$
covers the point at distance $L-1$ from $s$ iff $l_d\ge L$, hence $b_d\le r+1-L-d+t_d$, and equality
$b_d=r+2-L-d$ forces $t_d=1$ and the helpers $L$ and $L+d$ in $D$.

**Compatibility.** For two labels $\alpha$ (a unit) and $\gamma\equiv c\alpha$, $K(n,c)$ is the least $x+y$ such that
$\{i+kc: 0\le i\le x,\ 0\le k\le y\}=\mathbb Z/n$; the pair *closes* if the crude count with $K=K(n,c)$ is at most TGT.
Two label classes are **compatible** if the pair does not close in this way (and is not removed by Lemmas GP, A(ii),
E, H, H′ below). The ratio $c$ is **core-related** to $\alpha$ if ($n$ odd) $c\in\{\pm1,\pm2,\pm1/2\}$; ($n$ even, both
units) $c\in\{\pm1,\pm1+n/2\}$; ($\gamma$ of gcd 2) $c\in\{\pm2\}$ and, if $n\equiv2\pmod 4$, $c\in\{\pm(n/2+1)\}$.

---------------------------------------------------------------------------------------------------------------

## 4. Structure of the proof of Lemma CX

### 4.1 The decision tree

Let $P$ be a minimal connected profile, $r\ge6$. The tree below assigns to $P$ the **first** leaf whose condition
holds. Its completeness (every profile lands in a leaf) is a matter of reading the branch conditions: each branch is
the negation of the previous ones, and the last branch of every node is "otherwise". In addition, a classifier
implementing the tree was run on the complete lists of minimal case-L profiles for $r=16,17,18$ and on random
minimised profiles up to $r=80$; every profile landed in exactly one leaf.

```
P minimal connected, r >= 6
├─ r <= 15 .................................................... [T15]  TS1(r) certificates           §7
└─ r >= 16
   ├─ b_1 = 1 ................................................. [T1]   (r−1) copies of g_1           §5.1
   ├─ a BCP exists ............................................ [K]    Theorem K                     §5.1
   ├─ a bottom-1 n with 2 <= n <= (r+3)/2 ..................... [S]    Theorem S                     §5.1
   └─ case L  (n := d1 > (r+3)/2, m := r − n <= n − 4)
      ├─ r ∈ {16, 17, 18} ..................................... [FIN]  exhaustive enumeration        §6.1(B)
      └─ r >= 19
         ├─ 3n <= 2r − 6 ...................................... [L1]   Corollary L1                  §5.1
         └─ 3n > 2r − 6
            ├─ all edge labels ≡ ±a, a a unit ("class S′") .... [S2L]  S1′ + Theorem S2L             §5.1
            └─ not S′
               ├─ a label with gcd(d, n) ∈ [4, n/4] ........... [GPN]  Lemma GP(N)                   §5.1
               ├─ a label with gcd ∈ {3, n/3}, m >= 2 ......... [A2]   Theorem A(ii)                 §5.1
               ├─ a pair (unit α, label γ), γ ≢ ±α, not core-related:
               │    • no relation q² + s² < 64, r >= 273 ...... [GP2]  Lemma GP2                     §5.1
               │    • short relation, m >= 4, r >= 34, γ unit .. [A(i)] Theorem A(i) + Prop. R        §5.1
               │    • short relation, m >= 4, r >= 34, γ gcd 2 . [E2]   Lemma E2 + A(i) count         §5.1
               │    • 19 <= r <= 1200: two-label count closes . [PX]   exact two-label count         §6.1(G)
               │    • r >= 168: relation not of type (S) ....... [PU]   Proposition U                 §5.1
               │    • (r, n) = (20, 16) ........................ [H3]   exhaustive                    §6.1(D)
               │    • otherwise (then m <= 3) .................. → THIN
               ├─ n even, two gcd-2 labels e2 ≢ ±e1 ............ [E]    Lemma E                       §5.1
               ├─ n even, N = n/2 ∈ D .......................... [H]    Lemma H                       §5.1
               ├─ n even, 3N ∈ D, N ∉ D ........................ [H′]   Lemma H′                      §5.1
               ├─ m <= 3 and a non-core label survived ......... [THIN]                               §4.4
               └─ CORE (all labels core-related, no N, no 3N):
                  ├─ r in [19, 26] ............................. [SMALL] exhaustive enumeration      §6.1(C)
                  ├─ n odd: labels ±θ, ±2θ ..................... [OC]   Theorem O                     §5.1
                  ├─ n even, both twists ±θ, ±(θ+N) ............ [TW]   Theorem TW                    §5.1
                  └─ n even, untwisted ±θ, ±2θ ................. [EU]   Theorem OE                    §5.1
```

The reduction step "every label is core-related" (called **R**) uses PX for $19\le r\le1200$ and Proposition U for
$r\ge168$ (Lemma GP2, Theorem A(i) and Proposition R for $r\ge273$ give a third route). The even core reduces to the
untwisted core: for $n\equiv2\pmod 4$ a profile with only twisted labels is impossible ($\gcd D=1$); for $4\mid n$ the
twisted-only case is untwisted for $\theta'=\theta+N$; both twists go to TW, $N\in D$ to H, $3N\in D$ to H′.

### 4.2 Leaves outside the thin strip

"Proved" is the range in which the leaf is proved by a written proof (Appendix B); "verified by computer" is the range
covered by an exact finite computation (Section 6), always by two independently written programs, or one program and an
independent certificate checker. The two ranges overlap or meet in every row.

| leaf | statement (all: mintop $\le T-1$) | proved | verified by computer | proof |
|---|---|---|---|---|
| T15 | TS1($r$), $r=6..15$ | — | certificates, two checkers | §7, App. A.8 |
| T1 | $b_1=1$: $(r-1)g_1\supseteq[r-1,2r-2]$ | all $r$ | — | §B.1 |
| K | a BCP exists | Regime 1 all $r$; Regime 2 $r\ge64$ | Regime 2 exact, $r=6..400$ | §B.2 |
| S | a bottom-1 $n$, $2\le n\le(r+3)/2$ | $r\ge63$ | exact case table $r=16..62$ | §B.4 |
| FIN | case L, $r=16,17,18$ | — | exhaustive, $651{,}638$ / $1{,}609{,}968$ / $4{,}037{,}202$ profiles | §6.1(B) |
| L1 | case L, $3n\le2r-6$ | $r\ge46$ | exact $r=16..300$ | §B.5 |
| S2L | case L, every edge label $\equiv\pm a$ | $r\ge192$ | exact covers $r=14..195$ | §B.5 |
| GPN | a label of gcd in $[4,n/4]$ | $r\ge31$ | exact $r=16..399$ (only exception $(16,16,4)$, in FIN) | §B.6 |
| A2 | a label of gcd $3$ or $n/3$, $m\ge2$ | $r\ge24$ | exact form, $r\ge14$ | §B.7 |
| GP2 | unit pair, no relation of norm $<64$ | $r\ge273$ | — | §B.6 |
| A(i) | short non-core unit relation, $m\ge4$ | $r\ge34$ | Prop. R, every $n\le12000$ | §B.7 |
| E2 | unit $\theta$ + non-core gcd-2 label, $m\ge4$ | even $n\ge28$ | $n=20..26$; exact $K$, $n\le3000$ | §B.9 |
| PX | two-label exact count | — | $19\le r\le1200$ (two programs) | §6.1(G) |
| PU | Proposition U, Basis Lemma | $r\ge168$ | exact $K$, $n\le4000$ | §B.8 |
| E | $n$ even, two gcd-2 labels $e_2\not\equiv\pm e_1$ | $r\ge20$ | $r=19$ | §B.9 |
| H | $n$ even, $N=n/2\in D$ | $r\ge48$ | $r=16..160$ (best split) | §B.10 |
| H′ | $n$ even, $3N\in D$, $N\notin D$ | $r\ge16$ | $r=16..285$ | §B.11 |
| TW | even core, both twists | $r\ge97$ | $r=27..130$; $r\le26$ by SMALL | §B.10 |
| OC | odd core $\pm\theta,\pm2\theta$ | leaves $r\ge48$ | exact leaf covers $r=23..360$; $r\le22$ by SMALL | §B.12 |
| EU | even untwisted core $\pm\theta,\pm2\theta$ | leaves $r\ge63$ | exact leaf covers $r=20..400$; case table $r=19..499$ | §B.13, §B.14 |
| SMALL | core classes, $r=19..26$ | — | exhaustive + checker | §6.1(C) |
| H3 | $(r,n)=(20,16)$ | — | all $1{,}461{,}469$ minimal case-L profiles certified | §6.1(D) |

### 4.3 The thin strip

The **thin strip** is case L with $3n>2r-6$, $m\le3$, and some label not core-related that survived the branches above.
Its subtree:

```
THIN  (r >= 19)
├─ r in [19, 26], every n with m <= 3 ............................ [C1] quotient model, all labels free;
│                                                                       real profiles for r <= 21 and r = 22, n <= 21
└─ r >= 26
   ├─ reduction to compatible label sets (§5.3):
   │     odd n: every label class in ±{θ, 2θ, 3θ} ("E1") or ±{2θ, 3θ, 6θ}; odd 3 | n, m >= 2: ±{θ, 2θ}
   │     even n: ±{θ, θ+N}, ±{θ, θ+N, 2θ}, ±{θ, 2θ}, ±{θ, 2θ, 3θ}, ±{2θ, 3θ, 3θ+N} (Lemma T6)
   │     exceptions: odd n ∈ {23, 25, 29, 31, 35} (computation); n = 26, 28 with ±{θ, 3θ, 9θ} (exhaustive)
   ├─ 3 | n, m <= 1: coset pairs, gcd-3 and gcd-n/3 labels (X1, X2, E3′, CS, CS′, E6-3, counting step);
   │     coset pair r in [27, 52] exhaustive; E3-odd; E3-even (reduction to E1-even with ±3θ cap 2 − m)
   ├─ only core edge labels, arbitrary helpers: Ta (odd 3 ∤ n), Ta′ + LN3-odd (odd 3 | n), Ta-even + LN3
   ├─ E1 at generic A (‖jA‖ >= 10, j = 1..4): short-arc lemma, then Ta / Ta-even
   ├─ E1 sub-shapes: B2 {±θ, ±3θ}; BB {±2θ, ±3θ}; odd ±{2θ, 3θ, 6θ} (Theorem C6h); BB-even; even {±θ, ±3θ}
   └─ E1 at non-generic A:
         valley V2 (3A = n ± c, c <= 9): Theorem V2, D3 leaves, V2 helper step
         A ≈ n/4: Theorem Q4;  even A <= 9: S9e;  ‖2A‖ <= 9: H9;  odd A <= 9
```

Here $\theta$ is a unit with representative $A\in[1,n/2)$, $\|x\|$ is the distance of $x$ to $n\mathbb Z$, and the "A+ caps"
(Theorem A+, §C.1) bound every $\pm3\theta$ arc by $9$, and by $4-m$ when a $\pm\theta$ label is present ($r\ge26$).

### 4.4 Leaves of the thin strip and their ranges

"Q" is the quotient model and "PC" the arc model of Section 6.3; "Q $r$ $a$–$b$" means: every $(n,m)$ with $r$ in that
range, every unit $A$, was run in the quotient model with no failure. Every computed range in this table overlaps or
meets the hand range of the same row, or is the whole range of the row.

| leaf / shape | proved | verified by computer (lower range) | proof |
|---|---|---|---|
| C1: whole strip, small $r$ | — | $r=19..26$, all $n$ with $m\le3$: Q with all labels free; real profiles $r\le21$, $r=22$ ($n\le21$) | §6.1(H) |
| reduction to E1 (relation list) | $r\ge168$ (Prop. U, both parities) | relation tables $r=26..1200$ (two programs) | §5.3, §B.8, §C.5 |
| odd-$n$ lemma | every odd $n$ outside an explicit list | exceptional $(r,n)$ by real profiles and Q | §5.3, §E.1 |
| even-$n$ lemma | every even $n$ outside an explicit list | $n\le2000$ | §5.3, §E.2 |
| Theorem A+ (caps) | $r\ge26$ ($n$ even: $r\ge20$) | exact, periodic in $r$ | §C.1, §C.12 |
| Ta (odd core + helpers, $3\nmid n$) | leaves $r\ge57$ | C2: $r=27..56$ (PC and Q) | §C.2 |
| Ta′ + LN3-odd ($3\mid n$) | $n\ge123$ | C2 $r=27..58$; $n=45..111$ (PC; $m\ge2$ also Q); $n=117$ | §C.3 |
| Ta-even + LN3 | $r\ge100$ | C3 $r=24..35$ (PC, Q); even $n=36..104$ (PC) | §C.5 |
| E1, generic $A$ | odd $r\ge121$, even $r\ge100$ | C4: odd $r=26..120$, even $26..99$ (PC, Q) | §C.2, §C.5 |
| B2 $\{\pm\theta,\pm3\theta\}$, $n$ odd | $r\ge172$ | C5: PC $r=57..345$; Q $r=57..197$; C14 below | §C.3, §C.4, App. D(1) |
| BB $\{\pm2\theta,\pm3\theta\}$, $n$ odd | $r\ge138$ | C6: PC $n=89..391$; Q $r=59..300$; C14 below | §C.3, App. D(3) |
| odd $\pm\{2\theta,3\theta,6\theta\}$, $3\nmid n$ (C6h) | odd $n\ge131$, every $m$ | Q odd $n=29..133$; PC odd $n=23..385$; C1 for $r\le26$ | §C.11, App. D(4) |
| BB-even | $r\ge125$ ($r\ge65$ with a $\pm\theta$ label) | C7: PC $n=24..384$; Q $r=24..300$ | §C.6, App. D(3) |
| even $\{\pm\theta,\pm3\theta\}$ | $n\ge172,137,102,66$ ($m=0..3$) | C8 below (PC, Q) | §C.5 |
| E6, E6-3, CS, CS′, X1, X2, E3′, counting step | as stated in the proofs | — | §C.3, §C.6 |
| valley V2 ($3A=n\pm c$, $c\le9$) | case I as Ta/Ta-even; case II $n>54$; D3 leaves $r\ge27$ (exact evaluation: $r\ge23$) | C13: odd $r=59..120$, even $59..99$ (PC, Q) | §C.7 |
| V2 helper step (case II) | $n\ge144$ | exact count every $n\ge52$ | §C.8, §C.9 |
| Q4 ($A=(n+e)/4$) | $r\ge158$ | C9: PC $r=59..256$; Q $r=59..197$ | §C.8, App. D(2) |
| S9e (even $n$, $A\le9$) | $r\ge126$ | C10 $r=59..125$ (PC, Q) | §C.8 |
| H9 ($\|2A\|\le9$) | $r\ge168$ | C11 $r=59..167$ (PC, Q) | §C.8 |
| odd $A\le9$ | $r\ge91$ | C12 $r=57..90$ (PC, Q) | §C.3 |
| non-generic E1, small $r$ | — | C14 $r=27..58$, every unit $A$ (PC, Q) | §6.1(H) |
| coset pair, $3\mid n$, $m\le1$ | $r\ge53$ | $r=27..52$ exhaustive | §C.6, §6.1(E) |
| E3-odd ($n$ odd, $3\mid n$, $m\le1$) | generic: above $r=141$; non-generic $r\ge142$ via the families | C15 $r=26..141$, every unit $A$ (PC, Q) | §C.14 |
| E3-even ($6\mid n$, $m\le1$) | reduction steps 1–4; step 5 above $r=253$ | $r=30..253$ (two programs, PC; Q for $r\le157$) | §C.10 |
| $n=26,28$, $\pm\{\theta,3\theta,9\theta\}$ | — | $r=26..31$ exhaustive | §6.1(F) |

### 4.5 The seams

The ranges meet as follows (for each leaf: range verified by computer | range proved by hand).

- Non-thin leaves: T15 6–15 | FIN 16–18 | K: computer 6–400, hand 64+ | S: table 16–62, hand 63+ | L1: exact 16–300,
  hand 46+ | S2L: exact 14–195, hand 192+ | GPN: exact 16–399, hand 31+ | A2: exact form 14+, hand 24+ | A(i)/E2: hand
  34+ (E2 $n\ge28$ hand, $n=20..26$ computer), below 34 PX | PX 19–1200 against Prop. U 168+ and GP2 273+ | E: hand 20+,
  $r=19$ checked | H: computer 16–160, hand 48+ | H′: hand 16+ | TW: SMALL 19–26, computer 27–130, hand 97+ | OC: SMALL 19–22,
  exact 23–360, hand 48+ | EU: exact 20–400, hand 63+.
- Thin strip: C1 19–26; A+ caps and the compatible-set lemmas from 26; Ta: C2 27–56, hand leaves 57+; Ta′: C2 27–58,
  $n=45..111$, C2 at $n=117$, hand $n\ge123$ ($r\in\{115,116,121,122\}$ has no odd $n\equiv0\pmod3$ with $m\le3$);
  Ta-even: C3 20–36, $n=36..104$, hand 100+; generic: C4 26–120 odd / 26–99 even, hand 121 / 100; B2: C14 27–58,
  C5 57–345 (Q 57–197), hand 172+; BB odd: C14 27–58, Q 59–300, hand 138+; odd ±{2,3,6}: C1 for $r\le26$, Q odd
  $n=29..133$, hand $n\ge131$; BB-even: Q 24–300, hand 125+; even $\{\theta,3\theta\}$: C8 below the $n$-thresholds;
  Q4: C14 to 58, C9 59–256 (Q 59–197), hand 158+; S9e: C10 59–125, hand 126+; H9: C11 59–167, hand 168+; odd $A\le9$:
  C12 57–90, hand 91+; V2 case I: C13 59–120 / 59–99, hand 121 / 100; case II hand $n>54$, helper step $n\ge52$, D3
  leaves 27+ (only $r\ge27$ is needed; exact evaluation closes them from 23); coset pairs: exhaustive 27–52, hand 53+; E3-odd: C15 26–141, hand above; E3-even: programs 30–253, hand
  above; $n=26,28$: exhaustive 26–31 (all $r$ with $m\le3$).
- Odd $n\le21$ occur only at $r\le24$, inside C1. The exceptional odd $n\in\{23,25,29,31,35\}$ of the odd-$n$ lemma
  occur at $r\in[\max(n,26),n+3]$ and are closed by computation (Section 5.3).

---------------------------------------------------------------------------------------------------------------

## 5. The leaves proved by hand

This section states the leaves that are proved by hand, with the main idea of each proof. The complete proofs are in
Appendix B (leaves outside the thin strip, §B.1–§B.14), Appendix C (thin strip, §C.2–§C.14) and Appendix D (the
final thresholds of five thin-strip leaves). Where a proof has a finite range below its closed-form threshold, that range
is covered by an exact computation (Section 6), as listed in Section 4.

### 5.1 Leaves outside the thin strip

Throughout, $r\ge16$ unless stated, $H(P)$ is connected and $P$ is minimal.

**T1.** If $b_1=1$, then $(r-1)$ copies of $g_1=\{1,2\}$ give the run $[r-1,2r-2]$, top $2r-2\le T-1$. (Any other
$d\in D$ makes $(1,d)$ a BCP, so T1 is also a case of K.)

**Theorem K (a BCP exists; §B.2).** If $D$ contains coprime $p<q$ with $\beta:=\max(b_p,b_q)$ and $\beta+p+q\le r+2$, then
$\operatorname{mintop}\le T-1$ ($r\ge6$). The witness is the seed $(q-1)g_p+p\,g_q$; in the second regime it is followed by
copies of $g_q$ and growth steps controlled by a Growth Lemma (a run of length $l$ grows to length $r$ at cost at
most $\gamma(e)$, $e=r-l$, with $\gamma=2,4,6,9,14,17$ for $e=1..6$ and $\lfloor(e+3)^2/4\rfloor-1$ for $e\ge7$; it needs
$e\le l+1$, $l\ge4$ for $e\ge3$, and $l\ge2$ for $e=2$; its vertex lemma needs $r\ge2x-1$). Regime 1: every $r$; Regime 2:
every $r\ge64$ by hand, $r=6..400$ by an exact scan.

**Theorem S (§B.4).** If $b_n=1$ for some $n$ with $2\le n\le(r+3)/2$, then some multiset $F$ has $C(F)\le\mathrm{TGT}$.
Four cases: a label of gcd $g\ge2$ (cover of the subgroup $g\mathbb Z/n$ plus a spanning tree of the image on $\mathbb Z/g$);
two labels in different unit classes (interval cover with $K\le n/2+1$); all labels $\equiv\pm\alpha$ with a long arc (S1);
all labels $\equiv\pm\alpha$ with two short arcs (S2, using $\max$ rather than the sum of the two halves). Hand for
$r\ge63$; for $16\le r\le62$ an exact table of the four case bounds, using the helper clause of the Prefix Lemma in
three configurations.

**Corollary L1 (§B.5).** Case L with $3n\le2r-6$: the crude cover bound $C\le(n/2+1)(r+1)+r/2+5$ is at most TGT for
$n\le2r/3-2$ when $r\ge46$; exact bounds for $r=16..300$. Class S′ profiles go to S2L.

**S1′ and Theorem S2L (§B.5).** Case L, every edge label a unit $\equiv\pm a$. If some edge label has $l_d\ge n-1$,
then $n-1$ copies of it give $C\le n(r+3-n)\le\mathrm{TGT}$ (S1′). Otherwise a forced structure (Lemma F2) leaves four
covers A, B, B1, B2. Hand $r\ge192$; exact covers for every $r\in[14,195]$.

**Lemma GP, case N (§B.6).** A label $d$ with $4\le g=\gcd(d,n)\le n/4$: $n/g-1$ copies of $d$ and a spanning tree of
the image of $Q$ on $\mathbb Z/g$ give $K=n/g+g-2\le n/4+3$; the crude count closes for $r\ge31$. Exact for
$r\in[16,399]$; the only exception $(r,n,g)=(16,16,4)$ lies in FIN. At $n=25,35$, $r=n..n+3$, exact covers give
$C\le\mathrm{TGT}-24$.

**Theorem A(ii) (§B.7).** A label of gcd $3$ or $n/3$ and $m\ge2$: a cover with $K=n/3+1$; closes for $r\ge24$ by hand,
for $r\ge14$ in exact form.

**Lemma GP2 (§B.6).** For a unit label $\alpha$ and a label $\gamma$, let
$\Lambda=\{(i,j): i\alpha+j\gamma\equiv0\pmod n\}$. If $\Lambda$ has no non-zero vector of Euclidean norm less than $8$,
then a Gauss-reduced basis gives a box cover with $K\le 8\sqrt2-2+n/(2\sqrt6)\le 9.314+0.20413\,n$, and the profile
closes for $r\ge273$.

**Theorem A(i) and Proposition R (§B.7, §B.7).** Unit labels $\alpha,\gamma$ with a short relation $q\gamma\equiv s\alpha$,
$q^2+s^2<64$, not core-related, and $m\ge4$: Proposition R gives a two-label cover with $K\le(n+5)/3$ (coprime $(q,s)$ with
$s^*\ge4$ by a hand bound; $(1,3)$ by an exact count; $(2,3)$ by an explicit cover; coset relations by a lane argument,
both parities), and the count closes for $r\ge34$.

**Lemma E2 (§B.9).** $n=2N$ even, $\theta$ a unit, $e\equiv j\theta$ with $\gcd(j,n)=2$, $j\not\equiv\pm2$ and, for $N$ odd,
$j\not\equiv\pm(N-1)$: then $K(n,j)\le(n+5)/3$, and the A(i) count closes. Hand for every even $n\ge28$.

**Proposition U and the Basis Lemma (§B.8).** Let $\alpha$ be a unit label and $\gamma\equiv c\alpha$ any other label. Exactly
one of: (S) $qc\equiv s$ for some $(q,s)\ne0$ with $q\in\{1,2,3\}$, $|s|\le3$; or (B) $K(n,c)\le n/4+14.5$, so the crude
count closes for every $r\ge168$ and every $m$. The list (S) is: core, $\{N,n/3,2n/3\}$, $\{\pm3,\pm1/3,\pm3/2,\pm2/3\}$ and
the $(3,3)$-cosets $\pm1+jn/3$. Tools: a parallelogram lemma ($K\le|u|_1+|v|_1-2$ for a lattice basis $u,v$), a
primitive-vector lemma, and GP2's bound. The pair of a gcd-2 and a gcd-3 label with no unit is handled by the same
lattice argument. Consequently the reduction R and the relation list of the thin strip hold by hand for $r\ge168$.

**Lemma E (§B.9).** $n$ even, two gcd-2 labels $e_2\not\equiv\pm e_1$: a cover of $2\mathbb Z/n$ in $\mathbb Z/N$ plus an odd
difference; $K\le n/4+2$; closes for $r\ge20$; $r=19$ by its own construction.

**Lemmas H and H′ (§B.10, §B.11).** $n$ even and $N=n/2\in D$ (H), or $3N\in D$, $N\notin D$ (H′): the cover argument of
Theorem S on $\mathbb Z/N$ plus one copy of $N$ (resp. $3N$) as a "fixer", which lifts a cover of $\mathbb Z/N$ to a cover
of $\mathbb Z/n$. In the case S̄2 the best split of the two arc counts is used. H: hand $r\ge48$, exact $r=16..160$;
H′: hand every $r\ge16$.

**Theorem TW (§B.10).** Even core with both twists $\pm\theta,\pm(\theta+N)$ present, $N\notin D$: a two-sheet picture and the
Fixer Lemma; hand $r\ge97$, exact with the best split for $27\le r\le130$.

**Theorem O (odd core; §B.12).** Case L, $n$ odd, $3n>2r-6$, every label (helpers included) $\equiv\pm\theta$ or $\pm2\theta$,
not class S′: $\operatorname{mintop}\le T-1$ for any $m$. The proof uses the PC segment form, the Reach Lemma, a case table on
three key points (seam$_A=n-A-1$, seam$_0=n-1$, $Q=n-2A-1$) and twelve leaf covers L1–L12. Leaves by hand for $r\ge48$;
exact leaf covers for $r\in[23,360]$.

**Theorem OE (even untwisted core; §B.13, §B.14).** The same for $n$ even, labels $\equiv\pm\theta,\pm2\theta$, $N\notin D$;
the case table adapted to even $n$; every leaf proved with all lower-order terms for $r\ge63$; exact leaf covers for
$r\in[20,400]$.

### 5.2 Leaves of the thin strip

**Theorem A+ (§C.1, §C.12).** Case L, $m\le3$. $\operatorname{mintop}\le T-1$ if (1,3) unit labels $\alpha,\gamma\equiv\pm3\alpha$ with
$l_\gamma\ge5,4,3,2$ ($m=0..3$); or (2,3) $2\gamma\equiv\pm3\alpha$ ($n$ odd) or $3\gamma\equiv\pm2\alpha$ ($n$ even) with
$l_\gamma\ge10,9,9,8$; or (gcd 3, $m\le1$) a label of gcd 3 with $l\ge3,2$. Valid for all $r\ge26$ ($n$ even: $r\ge20$),
the margins being quasi-polynomials of period 6. The same holds when $\gamma$ is a lift $n+\rho$. **Consequence (A+
caps):** otherwise every $\pm3\theta$ arc has length $\le9$, and $\le4-m$ when a $\pm\theta$ label is present; a lift
$\equiv\pm3\alpha$ carries at most one edge at $m=3$; at $3\mid n$, $m\le1$ the gcd-3 cap is $2-m$.

**Theorems Ta, Ta′, Ta-even (§C.2–§C.5).** Edge labels $\equiv\pm\theta,\pm2\theta$ only, helpers arbitrary: Theorem O's
(resp. OE's) case table with three patches, new leaves L2* ($(n-A)\times A+(A-1)\times A'$), LQ, LN3 and LN3-odd
($(k-1)\times d+2\times g$, $g\in\{k,2k\}$, $k=n/3$). Ta: hand leaves $r\ge57$; Ta′: $n\ge123$; Ta-even: $r\ge100$.

**Generic $A$ (§C.2).** If $\|jA\|\ge10$ for $j=1..4$ (with a $\pm\theta$ edge label present, so that the $\pm3\theta$ cap is
$\le4-m$), no $\pm3\theta$ arc reaches a key point of Theorem O's table, and Ta/Ta-even apply.

**Sub-shapes (§C.3, §C.4, §C.6, §C.11, Appendix D).** Lemma B2 (odd, edge classes $\{\pm\theta,\pm3\theta\}$): long
arcs and a slack count, then an S1′-type cover or L2*; every $r\ge172$. Lemma BB (odd, $\{\pm2\theta,\pm3\theta\}$): every
$r\ge138$. Theorem C6h (odd $3\nmid n$, $\pm\{2\theta,3\theta,6\theta\}$ with all three classes carrying edges): every
odd $n\ge131$, every $m\le3$, by an absorption count, an Activity Lemma and an area claim. Lemma BB-even: every
$r\ge125$ ($r\ge65$ with a $\pm\theta$ label). Even $\{\pm\theta,\pm3\theta\}$: $(n-A)(A+g)\le((n+g)/2)^2$, valid for
$n\ge172,137,102,66$ ($m=0..3$). E6, E6-3, CS, CS′, X1, X2, E3′ and the counting step close the configurations with
$\pm6\theta$, coset, gcd-3 and gcd-$n/3$ labels.

**Valley V2 (§C.7, §C.8, §C.9).** $3A=n\pm c$, $1\le c\le9$, some $\pm3\theta$ edge label: if $D_3=n-c\in D$ (case II),
key-point reacher tables lead to the leaves D3a–D3d and BL, or force a helper outside E1, which is closed by explicit
covers for every $c\le9$ (every $n\ge52$); otherwise (case I) Theorems O/Ta/Ta′/Ta-even run verbatim, with LN3/LN3-odd
or A(ii) at $A=n/3\pm1$.

**Non-generic families (§C.3, §C.8).** Q4 ($A=(n+e)/4$, $|e|\le9$): a five-row case table; every $r\ge158$. S9e (even
$n$, $A\le9$): $r\ge126$. H9 ($\|2A\|\le9$): $r\ge168$. Odd $A\le9$: $r\ge91$. They use an End-stretch Lemma (a refined
Component Lemma), which needs $|S_i|\ge2\lambda+d+\delta+4$.

**3 | n, m ≤ 1 (§C.6, §C.10, §C.14).** A gcd-$n/3$ label closes for every $r\ge26$; a coset pair for $r\ge53$ (CS);
configurations without a unit close by CS′, X2 or BB-even; unit cliques have at most 6 elements. E3-even reduces to
E1-even with the $\pm3\theta$ cap $2-m$, and the E1-even leaves apply with $3\mid n$. Non-generic E3-odd above $r=141$
lies in the families $A\le9$, H9 ($w=1$), V2 ($c=3$) and Q4 ($e=\pm1$), none of which uses $3\nmid n$.

### 5.3 Compatible label sets

After GPN, A(ii) (when $m\ge2$), Lemmas E, H, H′ and the pair closure (PX for $r\le1200$, Proposition U for $r\ge168$),
two label classes are **compatible** if the pair formed by them survives that closure. The thin-strip leaves need to
know the maximal sets of pairwise compatible classes. We state them here; the proofs are in Appendix E.

**Setting.** Thin strip, case L ($(r+3)/2<n\le r$, $b_n=1$, $m=r-n\le3$), $r\ge26$, $n=d_1$.

**Odd $n$, $3\nmid n$.** Every label is a unit: a proper divisor $g>1$ of $n$ has smallest prime factor $\ge5$, so
$5\le g\le n/5$, and GPN closes any label of gcd $g$. If two unit classes $x,y$ are compatible, then
$$y/x\in\pm\{1,2,1/2,3,1/3,3/2,2/3\}$$
(core ratios $\pm1,\pm2,\pm1/2$; rate-3 ratios $\pm3,\pm1/3$; the $(2,3)$ type $\pm3/2,\pm2/3$). The rule is symmetric
because $K(n,c)=K(n,1/c)$. Every other pair closes by the crude count using only $\tau\le r+1$ (relation tables for
$r\in[26,1200]$, two programs; Proposition U for $r\ge168$). Recomputed from the exact count $K(n,c)$ for every odd
$3\nmid n\in[23,401]$, every $r=n..n+3\ge26$ and every unit $c$: 5,536 surviving $(n,m,c)$, none outside the ratio set.

**Odd $n$, $3\mid n$, $m\ge2$.** Labels of gcd 3 or $n/3$ are closed by A(ii), every other non-unit by GPN (for odd $n$
the only divisor of $n$ in $(n/4,n)$ is $n/3$); coset pairs need $m\le1$. So all labels are units and compatible $x,y$
have $y/x\in\pm\{1,2,1/2\}$.

> **Lemma 5.1 (odd-$n$ lemma).** (a) Let $n$ be odd, $3\nmid n$, $n\notin\{5,7,11,13,17,19,23,25,29,31,35\}$. Then every set of
> pairwise compatible label classes lies in $\pm\{t,2t,3t\}$ or in $\pm\{2t,3t,6t\}$ for some unit $t$. In particular this
> holds for every odd $n\ge37$ with $3\nmid n$.
> (b) Let $n$ be odd, $3\mid n$, $m\ge2$, $n\ne9$. Then every set of pairwise compatible label classes lies in $\pm\{t,2t\}$ for
> some unit $t$.

The proof (Appendix E.1) maps the ratios $2^a3^b$ to $G=(\mathbb Z/n)^*/\{\pm1\}$, shows that a compatible set
is a clique of the triangular lattice once the kernel has no non-zero vector of hexagonal norm $\le3$, and lists the $n$
for which the kernel does have one.

So for odd $n$ the maximal compatible class sets are the shapes routed in Section 4.3: $\pm\{\theta,2\theta,3\theta\}$ (E1, with
its sub-shapes) and $\pm\{2\theta,3\theta,6\theta\}$ when $3\nmid n$; the odd core $\pm\{\theta,2\theta\}$ when $3\mid n$, $m\ge2$.
The case $3\mid n$, $m\le1$ is treated separately (§C.6, §C.10, §C.14).

*The exceptional odd $n$.* Odd $n\le21$ occur only at $r\le24$, inside C1, where no relation list is used. Two
independently written clique enumerations over every odd $n\le401$ find maximal compatible sets outside the shapes
exactly at $n=9,11,13,17,19,23$ (11 sets), $25$ (10), $29$ (14), $31$ (15), $35$ (4), and none for odd $n\in[37,401]$
(for example $n=29$, $\{\theta,2\theta,3\theta,9\theta\}$ with $9\theta\equiv-(2/3)\theta$). For $r\ge26$ the exceptions are the 16
pairs $(r,n)=(26,23)$, $(26..28,25)$, $(29..32,29)$, $(31..34,31)$, $(35..38,35)$. Each is closed by computations that use
no relation list, no $\theta$ classes and no shape reduction (Section 6.1, item (I)):
1. every minimal connected case-L profile with $d_1=n$ and no BCP, with all labels free, enumerated on real profiles and
   certified (failures 0; independent checker: 0 bad);
2. the same restricted to the exotic label sets (173 runs; 17,164 certificates and 2,647 kill witnesses checked, 0 bad);
3. the quotient model with all labels free (Section 6.3), in two variants of one program, at all 16 pairs: no failure.

**Even $n$.** Let $N=n/2$. In the thin strip at $r\ge26$ with $n$ even, after GPN, A(ii), E, H, H′ and the relation
tables, every label class is a unit or has gcd 2 (the divisors $g$ of $n$ with $1<g<n$ are $2$; $3$ and $n/3$, removed by
A(ii) when $m\ge2$; $g\in[4,n/4]$, removed by GPN; $N$, removed by H; no divisor lies in $(n/4,n/3)\cup(n/3,N)$). We assume
$3\nmid n$ or $m\ge2$. The compatibility rules, in the direction used ("only if"), are:
- (UU) units $x,y$ compatible $\Rightarrow$ $y\equiv\pm x,\pm3x,\pm3^{-1}x$, or ($4\mid n$) $y\equiv\pm(1+N)x$;
- (UG) unit $x$ and gcd-2 class $e$ compatible $\Rightarrow$ $e\equiv\pm2x$, or ($N$ odd) $e\equiv\pm(N+1)x$, or $3e\equiv\pm2x$;
- (GG) two distinct gcd-2 classes are never compatible (Lemma E).

These rules hold for every $r\ge26$: for $r\in[26,1200]$ by the relation tables (two programs; in particular the
twisted rate-3 ratios $\pm(3+N)$, $\pm(3^{-1}+N)$ and $3c\equiv\pm2+N$ never survive), and for $r\ge168$ by Proposition U,
whose list (S) for even $n$ and a unit or gcd-2 ratio $c$ consists exactly of $c\in\pm\{1,2,3,1/3,2/3\}$,
$c\equiv\pm(1+N)$ and types with $3\mid n$; (GG) is Lemma E. A recomputation of the exact crude count for every even
$n\in[24,2000]$, $r=\max(n,26)..n+3$, every unit or gcd-2 ratio (2,477,432 pairs; 27,020 survivors) found no survivor
outside these rules. The rules are invariant under multiplication by a unit. Shapes ($\theta$ a unit): $\Sigma_1=\pm\{\theta,\theta+N\}$,
$\Sigma_2=\pm\{\theta,\theta+N,2\theta\}$, $\Sigma_3=\pm\{\theta,2\theta\}$, $\Sigma_4=\pm\{\theta,2\theta,3\theta\}$,
$\Sigma_5=\pm\{2\theta,3\theta,3\theta+N\}$.

> **Lemma 5.2 (even-$n$ lemma).** Let $n$ be even, $n\notin\{2,4,8,10,14,16,20,22,26,28\}$. Every set $S$ of pairwise
> compatible classes containing a unit lies in one of $\Sigma_1,\dots,\Sigma_5$ for some unit $\theta$. At $n=26,28$ the only
> other maximal sets are $\pm\{\theta,3\theta,9\theta\}$. In the thin strip at $r\ge26$ (even $n\ge24$) the exceptions are
> exactly $n=26,28$.
>
> Proved (Appendix E.2); also verified by computer for every even $n\le2000$.

The proof (Appendix E.2) bounds the unit part of $S$ by the twin involution $x\mapsto x+N$ and the rate-3 ratios, and
then adds the at most one gcd-2 class; the computer check is described there. The sets $\pm\{\theta,3\theta,9\theta\}$ at
$n=26,28$ are closed by an exhaustive enumeration for $r\in[26,31]$ (Section 6.1, item (F)).

**Lemma T6** (§C.5). For $4\mid n$ and labels $e\equiv\pm2\theta$, $a\equiv\pm3\theta$, $a'\equiv\pm(3\theta+N)$, the cover
$F=2e+y\,a+a'$ with $y=\lceil(N+6)/3\rceil$ covers $\mathbb Z/n$ and closes for every $r\ge29$ (closed form) and for
$r\in[20,28]$ with the exact least $y$. So the shape $\Sigma_5$ is closed.

---------------------------------------------------------------------------------------------------------------

## 6. The computer-assisted part

### 6.1 What is computed

Every item below is a finite statement. For each we say what is computed, how the result enters the proof, and by
which programs it was obtained. "Two programs" means two independently written programs (different code, written from
the definitions of this paper) whose results agree; "checker" means that the search program outputs certificates —
explicit multisets $k$ of generators together with the run they produce — and a separately written checker rebuilds the
Minkowski sum $S(b,k)=\sum_d k_d\{b_d,b_d+d\}$ from the definition and verifies an $r$-run with top $\le T-1$.

**(A) TS1($r$), $r=6..15$.** A depth-first search over profile prefixes (Appendix A.8) emits a certificate: a list of
N-leaves (prefixes whose completion by 1's is not 1-bad; by Lemma A.7.3(i) no extension is 1-bad) and R-leaves (prefixes
with a multiset having a run; by Lemma A.7.3(ii) every smaller last entry also has one). The emitter is not trusted.
Two checkers verify every certificate, one without using Lemma A.7.3(ii). In addition, TS1($r$) was decided without
certificates by a pure-Python search for $r\le13$ and by a separately written C++ search for $r=14,15$; both report no
run-free 1-bad profile. Certificate sizes range from 76 leaves ($r=6$) to 1,363,557 leaves ($r=15$); SHA-256 values are
listed in Appendix A.8.

**(B) FIN: case L at $r=16,17,18$.** Two independently written enumerators list all minimal connected case-L profiles
(651,638 / 1,609,968 / 4,037,202); the lists are identical as sets at every $r$. Every profile is certified (cover form
or exact branch-and-bound), and every certificate of $r=6..18$ passes the independent checker (missing 0, bad 0). A third
enumerator, using a literal union–find for $H$, a literal BCP test and literal single-raise minimality, and validated
against an unpruned brute force over all profiles for $r=6..10$, reproduces the same sets for every $r=6..18$.

**(C) SMALL: core classes at $r=19..26$.** A class-restricted enumerator lists every minimal case-L profile whose
labels lie in the core classes of one unit $\theta$; counts 4,026 / 5,561 / 5,725 / 8,521 / 10,671 / 14,370 / 9,006 /
12,776 for $r=19..26$, all certified; checker: missing 0, bad 0. A second, independently written restricted
enumerator gives identical sets at every $r=19..26$. That every profile the tree sends to SMALL lies in the restricted
supports is proved by hand (odd $n$: at most two classes $\theta,2\theta$ up to sign, since three would need
$n\mid3,5,6,7$ or $9$; even $n$: units $\pm\theta,\pm(\theta+N)$, gcd-2 labels $\pm2\theta$ and, for $n\equiv2\pmod4$, $\pm(N+1)\theta$).

**(D) H3: $(r,n)=(20,16)$.** All 1,461,469 minimal case-L profiles with $r=20$, $d_1=16$ are enumerated (the list is
reproduced exactly by a second enumerator) and every one is certified (checker: missing 0, bad 0, largest top
$159=T-1$).

**(E) Coset pairs, $3\mid n$, $m\le1$, $r\in[27,52]$.** Pairs killed by a max-bottom witness (Lemma A.7.3(ii)), then every
remaining minimal connected case-L profile with a coset pair enumerated and certified (e.g. 90,371 profiles at $r=51$;
none at $m=1$ after the kills). Every kill line and certificate is verified by the checker; a second enumerator gives
identical sets at every $r$ in the range.

**(F) $n=26,28$, shape $\pm\{\theta,3\theta,9\theta\}$, $r\in[26,31]$.** Exhaustive enumeration (least margin 56); a second
enumerator gives equal counts in all 16 runs, and all 9,048 profiles are certified by a separately written certifier.

**(G) PX: the two-label count for $19\le r\le1200$.** For every $n$ with $2n>r+3$, $3n>2r-6$, every unit label $\alpha$ and
every $\gamma\equiv c\alpha$: $C=K(n,c)(r+1)+\lceil(K+1)r/n\rceil\le\mathrm{TGT}$ unless $c$ is core-related, or $m\le3$, or
$(r,n,m)=(20,16,4)$ with $c\in\{\pm3,\pm5,\pm6\}$. Two programs give identical failure sets and identical values on
$r=19..272$; one of them was run to $r=1200$. Needed only for $r\le167$ (Proposition U covers $r\ge168$ by hand). For
$m\le3$ the corresponding relation tables (unit against every label, $r\in[26,1200]$, both parities) were computed by two
programs.

**(H) Thin-strip cells C1–C15.** For each thin-strip leaf whose closed-form hand range starts above $r=26$, the window
below it is a "cell" (Section 4.4). Each cell is checked by exhaustive search in an abstract model, for every $(n,m)$ of
its range and every unit $A$:
- in the **PC model** (Section 6.3) by Program A (one search routine per cell), and
- in the **quotient model Q** (Section 6.3) by a separately written program, Program B, on the label universe of the cell.
Cell C1 ($r=19..26$, the whole strip) is checked in Q with **all labels free** by a third program, Program C, and on real
profiles for $r=19,20,21$ and $r=22$, $n\le21$, by a real-profile enumerator with certificates (Program D; certificate checker: 0 bad).
Total: 1,369 quotient-model runs, every one with no failure. Where a PC-model range extends beyond the Q range, the
part beyond lies inside the range of a written proof of that leaf (Section 4.5).

**(I) The exceptional odd $n$** of Lemma 5.1: real profiles with all labels free (every minimal profile certified),
real profiles restricted to the exotic sets, and Q with all labels free (Program C and its 64-bit variant), at all 16
pairs $(r,n)$ (Section 5.3).

**(J) Exact finite tables inside hand leaves.** Several hand proofs reduce, below a closed-form threshold, to the
evaluation of explicit bounds over a finite range: Theorem K, Regime 2, $r=6..400$; Theorem S, $r=16..62$; L1,
$r=16..300$; S2L, $r=14..195$; GPN, $r=16..399$; A(ii), $r\ge14$; Proposition R, $n\le12000$; E2, $n\le3000$; H,
$r=16..160$; H′, $r=16..285$; TW, $r=27..130$; Theorem O leaves, $r=23..360$; Theorem OE leaves, $r=20..400$; the V2
helper step, every $n\in[52,144]$; the D3 leaves, $r\in[20,600]$; the per-$A$ slacks of Theorem C6h for odd
$n\in[131,381]$; the threshold arithmetic of Appendix D. Each table was evaluated by two programs.

**(K) Case tables.** Completeness of the case tables of Theorems O and OE was, besides the hand proof, checked by
exhaustive search in the PC model (Theorem O: $r\in[18,200]$ and spot values to 501; Theorem OE: every $r\in[19,499]$ and
$r=500,600,800,1000,1200$), and the case split of Theorem Q4 by an exact monotone check for every $n\in[86,20000]$.

**(L) The lower-bound examples** of Proposition 2.3: a covering residue $a$ exists for every $r\in[2,80]$ (direct search);
for $r\le15$ the examples were also checked on the integers up to $40NT$.

### 6.2 Independence of the programs

For every item of 6.1 the two programs (or the program and the checker) were written separately, from the
definitions of Sections 3–4 and Appendix A, without sharing code. In particular:
- the certificate checkers (two TS1 checkers; the certificate checker for FIN, SMALL, H3, coset, C1 and the
  exceptional odd $n$; separate checkers for the quotient-model programs) rebuild $S(b,k)$ from the definition;
- the real-profile programs (Programs D and E) build the pair graph $H$ literally from the pair edges and top edges,
  without the Prefix Lemma;
- the quotient-model programs B and C are independent of the PC-model programs and of each other.

Validation steps used throughout: reproduction of earlier outputs byte for byte on overlapping ranges; brute-force
validation of each enumeration on small $n$; "teeth" (a lowered target, a removed cover class or a weakened model
produces failures, so the checks are not vacuous).

### 6.3 Soundness of the models

Three kinds of exhaustive search are used.

**(a) Real profiles.** Enumerations of actual profiles with the literal pair graph. They need only the definitions,
"minimal profiles suffice" and Lemma A.7.3(ii) (used for the kill lists). No modelling assumption.

**(b) The PC model.** A search over vectors of arc lengths $(l_d)$ for the labels of a cell, with the following
constraints, all of which are proved: the union of arcs misses at most one point of $\mathbb Z/n$ (Lemma PC for any $j$,
§C.13); lifts $n+\rho$ have arcs at the same starts, of length $\le m+1-\rho$; the A+ caps (§C.1, including lifts, §C.12);
the Prefix and Reach Lemmas for bottoms and helpers; $b_d\ge2$ for $d<n$; no BCP; covers by the cover form. Every profile
of the cell maps to a length vector satisfying all constraints, with bottoms at most the "worst bottoms" $r+2-l_d-d$, so a
cover found at the worst bottoms is a cover for the profile (the cover form is monotone in each $b_d$). The PC model
also inherits the reduction of the cell to its label classes (Section 5.3).

**(c) The quotient model Q.** It replaces PC by the exact condition "$Q$ connected" of the Prefix Lemma, and uses no
$\theta$-arc picture and no A+ cap.

> **Theorem 6.1 (soundness of Q).** Let $b$ be a profile with $H(P)$ connected, in case L, with $n=d_1$ (so $b_n=1$ and
> $b_d\ge2$ for every $d<n$ in $D$), $m=r-n\le3$, and no BCP. Suppose every edge label of $b$ lies in the universe
> $U(A)=\{d\in[1,r]\setminus\{n\}: d\bmod n\in\pm J\cdot A\}$ for some unit $A<n/2$, where $J$ is the class string of
> the run of Program B (for instance $J=123$ is $\pm\{A,2A,3A\}$); for Program C, $U=[1,r]\setminus\{n\}$. If the program reports no
> failure at $(n,m,J)$, then $\operatorname{mintop}(b)\le T-1$. This holds for every $r$. Minimality of $b$ is not used, and
> helpers (labels with $l_d=0$) may lie outside $U(A)$.

The proof (Appendix E.3) translates connectivity of $H(P)$ into connectivity of $Q(l)$ via the Prefix Lemma, bounds the
lengths, uses monotonicity of the cover form in the bottoms, and checks that the search reaches a vector dominated by
the true lengths and that every branch it drops is impossible.

*Inputs of Theorem 6.1.* The Prefix Lemma with the helper clause (§B.3), the cover form (§B.4), Theorem K (for profiles
with a BCP), and, for the class strings of Program B, the reduction of the edge labels to the universe (Section 5.3). At the
level of code, it uses that the cover routines report a cover only when one exists (Section 6.4).

**Comparison of Q with real profiles.** Every real survivor of the real-profile enumeration for $r=19,20,21$ and
$r=22$, $m\ge1$ (93,329 profiles) is $Q$-connected and covered by the quotient-model run. For $r=23..30$, a real-profile
program building the literal $H$ (without the Prefix Lemma) enumerated all minimal connected profiles on the universes
$J=123$ and $J=236$ in 17 cells (42,411 survivors after removing BCP profiles), and checked for each the Prefix formula,
the connectivity of $Q$, the existence of a dominating evaluated vector and the branch conditions: no mismatch in any
cell; every survivor was also certified end to end. A further enumeration of all (not only minimal) profiles, including
helpers outside $U(A)$, in five cells at $r=23..25$ (about 75 million profiles) found every profile matched by a prune
record or an evaluated or refined vector of Program B, and the recorded cover verified at the real bottoms.

### 6.4 The cover routines

The quotient-model programs must compute, for a multiset $F$ with $c_d$ copies of $d$,
$M=\max_{t\in\mathbb Z/n}\min\{\sum a_dd: 0\le a_d\le c_d,\ \sum a_dd\equiv t\}$. Three facts make the code checkable:
(a) any over-estimate of $M$ or of a bottom gives a valid conclusion; (b) $M\ge n-1$ and $\lceil (M+r)/n\rceil\ge1$, so every
early exit "$\sum b+n-1>\mathrm{TGT}$" in a loop where $\sum b$ only grows is exact; (c) every bottom passed to a cover routine
is $\ge1$. Every cover routine of Programs B and C (cost function, Pareto pair tables, quick tests, exact family cost by
min-plus dynamic programming, heavy search, representative maximum, cover searches, kill list) was checked line by line
to compute exactly its quantity. An independent reference implementation, computing least sums by direct enumeration of
count vectors, agrees with the programs on 9,378 cover tests ($r=30,38,100,197,300$), 3,000 family evaluations and the
kill lists of all 47 cells run with Program C; four one-place mutants of the cover code are all detected. Two latent limits, not
reached by any run used here, must be respected by any further run: the refinement loops over $2^k$ subsets require
$k\le30$ labels (every run used has $k\le9$ in Program B and $k\le14$ in Program C), and Program C has fixed buffers ($n\le32$, $n\le64$ for
its 64-bit variant, at most 64 labels, $r\le127$; every run of Program C used has $r\le38$, $n\le35$). Sanitizer builds of both programs give no
reports. Program D stores top edges in arrays of size 400, which suffices for fewer than 29
labels; the runs at $r\ge29$ used arrays of size 4096.

### 6.5 Certificates

The following certificate files are part of the ancillary material (paths in the list of ancillary files):
- TS1 certificates for $r=6..15$ (one leaf per line: `N b_1 … b_e` or `R b_1 … b_d | k_1 … k_d`), with SHA-256 values
  in Appendix A.8;
- FIN certificate lists for $r=6..18$;
- SMALL certificates for $r=19..26$ and the H3 certificates at $(20,16)$;
- the coset-pair certificates and kill lists for $r\in[27,52]$;
- the real-profile certificates of cell C1 ($r\le22$) and of the exceptional odd $n$;
- the result lines of all quotient-model runs (`RES` lines with the failure count).

Each certificate states a profile (or a prefix), a multiset $k$ and the claimed run; checking it needs only integer
arithmetic on sets of size at most $T$.

### 6.6 How to re-run

All programs are single-file C, C++ or Python 3 programs with no dependencies beyond the standard libraries; file names
refer to the list of ancillary files.
- TS1: `g++ -O2 -o programF programF.cpp; ./programF r > cert_r.txt; python3 checker.py r cert_r.txt;
  python3 checker_alt.py r cert_r.txt` (r = 15 takes a few minutes); certificate-free search: `ts1search.cpp`.
- FIN/SMALL/H3: the enumerators in `enumerators/`, the cover program `enumerators/cover.cpp`, and
  `python3 cert_check.py r profiles.txt certificates.txt`.
- Quotient model: `g++ -O2 -o programB programB.cpp; ./programB n m J 1 -1 0 0` with $J\in\{123,23,236\}$, one run per
  $(n,m)$ (seconds to minutes per run for $n\le200$; the class-236 runs near $n=133$ take about five minutes);
  `programC r n 0 0` for cell C1 and the exceptional odd $n$ (`programC64` for $n>32$).
- Real profiles: `programD r n killmode prefix` followed by `cert_check_real.py`.

The complete set of quotient-model runs takes of the order of tens of CPU-hours; every other item takes minutes to a
few hours.

---------------------------------------------------------------------------------------------------------------

## 7. Small $r$

**Brute force over all profiles.** Enumerating all $(r+1)!$ profiles, with an independent implementation of 1-badness
and an exhaustive breadth-first search for runs:

| $r$ | profiles | 1-bad | $T$-run-free and 1-bad | TS1($r$) |
|---|---|---|---|---|
| 2 | 6 | 3 | none | holds |
| 3 | 24 | 12 | $(3,2,1)$ | fails |
| 4 | 120 | 69 | $(4,3,1,\infty)$, $(4,3,1,1)$, $(4,3,2,1)$ | fails |
| 5 | 720 | 459 | $(5,4,2,\infty,1)$, $(5,4,3,2,1)$ | fails |
| 6 | 5040 | 3604 | none | holds |
| 7 | 40320 | 31156 | none | holds |

**$r=2$.** TS1(2) holds, so Theorem 3.1 gives Theorem 2 for $r=2$. This is also the classical $h(2)=4$ [EG80], and
Plagne's upper bound $r(r+1)/2+\lceil(r-1)/3\rceil$ equals $4=T(2)$.

**$r=3$.** TS1(3) is false, so the reduction does not apply. Theorem 2 for $r=3$, i.e. $h(3)=7$, is Nash's theorem
[Na93]; it also follows from Plagne's upper bound, which equals $7=T(3)$ [Pl04]. No proof of this case is given here.

**$r=4,5$.** TS1(4) and TS1(5) are false. Theorem 2 for $r=4$ and $r=5$ is proved in [Ka26a] (see also [Ka26b, Ka26c]) by an elementary argument
(ladder, drift and exchange lemmas on the sets $jB$), formalised in Lean 4 without external libraries. The Lean
statements use `S B j n` ("$n$ is a sum of exactly $j$ elements of $B$", with $0B=\{0\}$), a hypothesis `reach` equal to
Reach($r$), and a hypothesis `spread` ("every $d$ dividing all $b-b'$ with $b'\le b$ is $1$"); these are the hypotheses of
Theorem 2, and the conclusion is that every large $n$ satisfies `S B T n`. The files compile with no `sorry`, and the
theorems depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`. The passage from Theorem 2 to $h(r)$
(Section 2.2) is by hand and is not formalised.

**$r=6,\dots,11$.** Two independent proofs: the certificates of TS1($r$) (below) with the reduction of Section 3, and the
author's Lean 4 formalisations of Theorem 2 for $r=6,\dots,11$ ([Ka26b] for $r=6$; [Ka26c] for $r=6,\dots,11$; for
$r=10,11$ the case analysis is stored as data and checked by a verified checker inside Lean).

**$r=6,\dots,15$.** TS1($r$) is verified by certificates (Section 6.1(A), Appendix A.8):

| $r$ | $T$ | N-leaves | R-leaves | certificate SHA-256 (first 16 hex digits) |
|---|---|---|---|---|
| 6 | 20 | 40 | 36 | 4bfa2827635c68c4 |
| 7 | 25 | 103 | 94 | cc03d95341ae964a |
| 8 | 32 | 257 | 268 | 2468cd54b7adead7 |
| 9 | 39 | 436 | 492 | 513660d592ade9f2 |
| 10 | 46 | 1869 | 2076 | 3601d19bc855356e |
| 11 | 55 | 3396 | 3998 | 5981f8619e7d68cb |
| 12 | 64 | 20510 | 23113 | 542fc47d9617fcc4 |
| 13 | 73 | 41578 | 48864 | af9fdfda93b83d2e |
| 14 | 84 | 288495 | 331452 | 3a90bf2bee5471b4 |
| 15 | 95 | 627056 | 736501 | 64aeb13723219f9b |

With Theorem 3.1 this gives Theorem 2 for $r=6..15$ with the explicit constant $C_r=(T-r)(r^2+3r+1)$; e.g. $C_{12}=9412$,
$C_{15}=21680$.

**$r=16,17,18$.** The tree of Section 4.1 applies; its case-L branch at these $r$ is the exhaustive enumeration FIN
(Section 6.1(B)).

---------------------------------------------------------------------------------------------------------------

## 8. What rests on the literature, on Lean, and on code

**Literature.**
- The lower bound $h(r)\ge T(r)$ for $r>80$: Plagne's construction [Pl04] (Proposition 2.3). For $2\le r\le80$ a
  covering residue was found by direct search, so for these $r$ the lower bound is checked here as well.
- $r=3$: Nash [Na93], or Plagne's upper bound [Pl04]. No independent proof is given here.
- $r=2$ is proved here (Section 7) and is also classical [EG80].
Nothing else is taken from the literature: the reduction (Section 3, Appendix A), Theorem C and every leaf are proved in
this paper, and the Fine–Wilf-type lemma used in the reduction is proved directly (Lemma A.3.1).

**Lean.** $r=4,5$ rest on the author's Lean 4 formalisations [Ka26a, Ka26b, Ka26c] (recompiled; standard axioms only),
together with the short argument of Section 2.2, proved by hand. For $r=6..11$ the Lean formalisations [Ka26b, Ka26c] are a
second, independent route.

**Code.** For $r\ge6$ the proof uses the finite computations of Section 6.1. Their role is of three kinds:
1. *Certificate-producing searches* (TS1 for $r=6..15$; FIN; SMALL; H3; coset pairs; $n=26,28$; real profiles in C1 and at
   the exceptional odd $n$). Here the search programs need not be trusted: the claim rests on the certificate checkers,
   which are short and rebuild everything from the definitions. Completeness of an enumeration (that every profile of the
   class is listed) rests on the enumerator; for each such item two independently written enumerators produce identical
   sets.
2. *Exhaustive searches in an abstract model* (cells C1–C15, E3-even, the exceptional odd $n$ in Q). Here the claim rests on
   the soundness of the model (Section 6.3; proved in Appendix E.3) and on the correctness of the program; each such range is covered by
   two separately written programs in two different models (PC and Q), or by a program and a written proof.
3. *Exact evaluation of explicit bounds* over finite ranges (Section 6.1(G), (J), (K), (L)), each by two programs.

So the proof of Theorem 1 for $r\ge6$ is a computer-assisted proof whose computational part consists of finite checks
that are independently reproducible, and whose hand part consists of the reduction of Section 3 and the leaves of
Section 5. No step uses an unproved conjecture.

---------------------------------------------------------------------------------------------------------------

## Acknowledgements

Worked out with the help of an AI assistant.

## References

- [EG80] P. Erdős, R. L. Graham, On bases with an exact order, *Acta Arith.* 37 (1980), 201–207.
- [Na93] J. C. M. Nash, Some applications of a theorem of M. Kneser, *J. Number Theory* 44 (1993), 1–8.
- [Pl04] A. Plagne, À propos de la fonction X d'Erdős et Graham, *Ann. Inst. Fourier* 54 (2004), 1717–1767.
- [LLP15] V. Lambert, T. H. Lê, A. Plagne, Additive bases in groups, arXiv:1508.02662.
- [Ka26a] N. Kadalge, h(4) = 10 and h(5) = 15: exact orders of additive bases of order 4 and 5, Zenodo (2026),
  version 1, doi:10.5281/zenodo.25119232.
- [Ka26b] N. Kadalge, h(4) = 10, h(5) = 15 and h(6) = 20: exact orders of additive bases of order 4, 5 and 6, Zenodo
  (2026), version 2 of [Ka26a], doi:10.5281/zenodo.25132805. The concept DOI of the record (all versions, resolving to
  the latest) is 10.5281/zenodo.25119231.
- [Ka26c] N. Kadalge, `math-proofs`, directory `erdos-336` (proofs for r = 4, …, 11 and Lean 4 files H4.lean–H11.lean),
  GitHub, December 2026: github.com/nik190799/math-proofs/tree/main/erdos-336.
- [Sn26] C. Snyder, proof claim for problem 336 (limit $h(r)/r^2\to1/3$, with a Lean 4 formalisation), erdosproblems.com
  forum, thread 336, 15 July 2026: www.erdosproblems.com/forum/thread/336/proof-claims#proof-claim-32.
- [OMA26] `lefttosolve2/open-math-agents`, GitHub repository, pull request #176399 (Lean 4 proof of
  $h(r)/r^2\to1/3$), merged 5 December 2026.
- [He26] A. Henriksson, 336 (preprint, file `Erdos-336-exact-order.pdf`), Zenodo, 8 December 2026,
  doi:10.5281/zenodo.24967574.
- [Le20] V. F. Lev, Small doubling in cyclic groups, arXiv:2010.03410 (2020).
- [IIS26] isitsolved.com, preprints 2612.01272 ($r=4$) to 2612.01457 ($r=35$), one for each $r\in[4,35]$, posted
  12–14 December 2026 (marked not yet reviewed).
- [EP336] Erdős problems, problem 336, www.erdosproblems.com/336.

---------------------------------------------------------------------------------------------------------------

## Ancillary files

The programs and data needed to re-run the computations accompany this paper. They are referred to in the text by the
names below. All programs are single-file C, C++ or Python 3 programs without dependencies beyond the standard
libraries; search programs are not trusted where a certificate checker is available.

| name | file(s) | role |
|---|---|---|
| Program A | `programA/` (one search routine per thin-strip cell, with its own result checker) | exhaustive search in the PC model, cells C1–C15, E3-even |
| Program B | `programB.cpp` | exhaustive search in the quotient model Q on the label universe of a cell (class strings 123, 23, 236) |
| Program C | `programC.cpp`, `programC64.cpp` (64-bit variant) | exhaustive search in Q with all labels free (cell C1, exceptional odd $n$) |
| Program D | `programD.cpp`, `programD_odd.cpp` | real-profile enumerator with certificates (cell C1, exceptional odd $n$) |
| Program E | `programE.cpp` | real profiles against Q, $r=23..30$ (Section 6.3) |
| Program F | `programF.cpp`; `ts1search.cpp` | TS1 certificate emitter (untrusted); certificate-free TS1 search |
| TS1 checkers | `checker.py`, `checker_alt.py` | the two independent checkers of the TS1 certificates |
| the certificate checker | `cert_check.py`, `cert_check_real.py` | checker for FIN, SMALL, H3 and coset pairs; variant for the real-profile runs (cell C1, exceptional odd $n$) |
| Q checkers | `qcheck/` | result and certificate checkers for Programs B and C; independent reference for the cover routines |
| enumerators | `enumerators/` | the enumerators of FIN, SMALL, H3, coset pairs and $n=26,28$, the brute-force validators, the cover program |
| tables | `tables/` | exact pair counts (PX), relation tables, Proposition U, clique enumerations (Section 5.3), the exact tables of Section 6.1(J), (K), (L) |
| certificates | `certificates/` | TS1 certificates $r=6..15$; FIN lists and certificates $r=6..18$; SMALL and H3 certificates; coset-pair certificates and kill lists; real-profile certificates; result lines of all quotient-model runs |
| Lean | `lean/H4.lean` … `lean/H11.lean` | the Lean 4 files of [Ka26a, Ka26b, Ka26c] |

Reference checksums: Program B, md5 2ce7607e958353a340157e269e23b927; Program C, md5 24af5e34a130b3c0667a738aec2de2c3.
The TS1 certificates have the SHA-256 values listed in Appendix A.8. The Lean files are checked with `lean H4.lean` etc.
(Lean 4, no Mathlib); the expected output is the single line
`'erdos336_hR' depends on axioms: [propext, Classical.choice, Quot.sound]`. Public copies of the Lean files are in the
directory `erdos-336` of [Ka26c].

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------

## Appendix A. The reduction: full proofs

Conventions. All sets are sets of integers; [u, v] is the integer interval {u, u+1, …, v} (empty if u > v). For a set A
and j >= 1, jA is the set of sums a_1 + … + a_j with a_i ∈ A, repetitions allowed. Throughout, r >= 2 is fixed and
T = T(r) = ⌊r(r+4)/3⌋; note T − r = ⌊r(r+1)/3⌋ >= 2 and T >= 2r. Numbering: A.2–A.7 correspond to the steps of the
reduction; A.8 describes the certificates for TS1(r).

### A.2 Reduction to finite prefixes

#### A.2.1 Levels
For A ⊂ [1, ∞) and an integer c >= 1 the *level set* of c is

    Δ_A(c):= { j >= 1: c ∈ jA }.

(L1) Δ(c) + Δ(c′) ⊂ Δ(c + c′) (concatenate two representations).
(L2) For a ∈ A: Δ(c) + 1 ⊂ Δ(c + a) (special case of (L1), since 1 ∈ Δ(a)).
(L3) **Permanence.** If A, A′ ⊂ [1, ∞) and A ∩ [1, c] = A′ ∩ [1, c], then Δ_A(c) = Δ_A′(c). Indeed all summands of a
representation of c are positive, hence <= c. In particular Δ_A(c) ⊂ Δ_A′(c) whenever A ⊂ A′.

#### A.2.2 Prefix triples
A **prefix triple** (for r) is (A, n0, x) with integers 2 <= n0 <= x and A ⊂ [1, x] such that
- **(C)** every c ∈ [n0, x] has Δ_A(c) ∩ [1, r] ≠ ∅;
- **(S)** Φ:= A ∩ [1, n0] has at least two elements and the differences of Φ have gcd 1.

Notation for a prefix triple: a1:= min A = min Φ (so 1 <= a1 <= n0 − 1); Δ = Δ_A; for c ∈ [n0, x] the **first level**
(or **colour**) is

    λ(c):= min Δ(c) ∈ [1, r].

λ(c) = 1 iff c ∈ A. A point c >= 1 is **saturating** (for A) if Δ_A(c) ⊇ [T − r, T − 1].

#### A.2.3 A saturating point suffices
**Lemma A.2.3.** Let B ⊂ [1, ∞), n0 >= 1 with [n0, ∞) ⊂ B ∪ … ∪ rB, and let c be saturating for B. Then
c + [n0, ∞) ⊂ T·B.

*Proof.* Let n >= c + n0. Then n − c >= n0, so n − c ∈ jB for some j ∈ [1, r]. Since T − j ∈ [T − r, T − 1] ⊂ Δ_B(c),
c ∈ (T − j)B, and n = c + (n − c) ∈ (T − j)B + jB = T·B. ∎

#### A.2.4 The run lemma
An **r-run** in a set S of integers is an interval [s, s + r − 1] ⊂ S; s is its bottom, s + r − 1 its top.

**Lemma A.2.4.** Let A ⊂ [1, ∞), a1 = min A, and suppose Δ_A(c) ⊇ [s, s + r − 1] with s <= T − r (equivalently, top
<= T − 1). Then c″:= c + (T − r − s)·a1 is saturating for A.

*Proof.* By (L2) applied T − r − s times, Δ(c″) ⊇ [s, s + r − 1] + (T − r − s) = [T − r, T − 1]. ∎

#### A.2.5 The uniform statement and the reduction
**UZ(r, C).** Every prefix triple (A, n0, x) for r with x >= C·n0 has a saturating point c <= C·n0.

**Proposition A.2.5.** If UZ(r, C) holds for an integer C >= 1, then every B satisfying Reach(r) and Spread has
T·B ⊇ [N_2, ∞) for some N_2. If 0 ∉ B and n0 is as in Theorem 3.1, one can take N_2 = (C + 1)·n0.

*Proof.* (a) If 0 ∈ B then jB ⊂ (j+1)B for all j, so B ∪ … ∪ rB = rB ⊂ T·B (T >= r), and Reach(r) gives the claim.
(b) Let 0 ∉ B, so B ⊂ [1, ∞).
*Choice of n0.* Fix b_0 ∈ B. The numbers g_m:= gcd{b − b_0: b ∈ B, b <= m} (m > b_0 large enough that the set is not
{0}) form a sequence of positive integers in which each term divides the previous one, so it is eventually constant,
equal to the gcd g of all b − b_0, b ∈ B. Every difference b − b′ = (b − b_0) − (b′ − b_0) is a multiple of g, so g = 1 by
Spread. Hence there is m_0 with gcd of the differences of B ∩ [1, m_0] equal to 1, and then the same holds for
B ∩ [1, n0] for every n0 >= m_0. Take n0:= max(N_1, m_0, 2). (Any n0 with the two properties stated in Theorem 3.1
is admissible in what follows; such n0 is automatically >= 2 because B ∩ [1, n0] has two elements.)
*The triple.* Put x:= C·n0 and A:= B ∩ [1, x]. Then (A, n0, x) is a prefix triple: for c ∈ [n0, x], c ∈ jB for some
j <= r, and by (L3) c ∈ jA, which is (C); and A ∩ [1, n0] = B ∩ [1, n0], which is (S).
*Conclusion.* By UZ(r, C) there is c <= C·n0 with Δ_A(c) ⊇ [T − r, T − 1]; by (L3) Δ_B(c) ⊇ Δ_A(c), so c is saturating
for B, and Lemma A.2.3 gives T·B ⊇ c + [n0, ∞) ⊇ [(C + 1)·n0, ∞). ∎

---------------------------------------------------------------------------------------------------------------

### A.3 A Fine–Wilf lemma and the determinism lemma

The classical Fine–Wilf theorem says that a word with periods p and q and length >= p + q − gcd(p, q) has period
gcd(p, q). What is needed below is the following multi-period consequence with a weaker length bound. It is proved
directly (no appeal to the classical theorem).

#### A.3.1 Connectivity under a set of shifts
**Lemma A.3.1.** Let D be a finite non-empty set of positive integers with gcd(D) = 1, M:= max D, and let W be an
interval of integers with at least 2M elements. Then the graph on W in which y and y + d are adjacent whenever
d ∈ D and y, y + d ∈ W is connected.
Equivalently: a function g on W with g(y) = g(y + d) whenever d ∈ D and y, y + d ∈ W is constant.

*Proof.* It suffices to show that y and y + 1 are joined by a path, for every y with y, y + 1 ∈ W.
Since |W| >= 2M >= 2, there is an interval J = [θ − M, θ + M − 1] ⊂ W of exactly 2M integers containing y and y + 1.
Since gcd(D) = 1 there are integers c_d (d ∈ D) with Σ c_d·d = 1 (the subgroup of Z generated by D is Z). Form the
finite multiset R of *steps*: c_d copies of +d if c_d > 0, |c_d| copies of −d if c_d < 0. The steps sum to 1 and each
has absolute value <= M.
Walk from z:= y, using each step of R exactly once, by the rule:
- (i) if z >= θ and a negative step remains, take a negative step;
- (ii) if z >= θ and only positive steps remain, take any of them;
- (iii) if z < θ and a positive step remains, take a positive step;
- (iv) if z < θ and only negative steps remain, take any of them.

At every moment (sum of the remaining steps) = y + 1 − z, and the walk ends, with z = y + 1, when no step remains.
Claim: every position of the walk lies in J. The start y is in J. Let z ∈ J be the current position and z′ the next.
(i) z′ = z − d >= θ − M and z′ < z: z′ ∈ J.
(ii) the remaining steps are positive with sum y + 1 − z, so the step taken is <= y + 1 − z, i.e. z < z′ <= y + 1: z′ ∈ J.
(iii) z′ = z + d <= θ − 1 + M and z′ > z: z′ ∈ J.
(iv) the remaining steps are negative with sum y + 1 − z, so y + 1 <= z′ < z: z′ ∈ J.
Consecutive positions differ by an element of D and both lie in J ⊂ W, so they are adjacent. ∎

Remark. Only the bound 2M is used below; it is not optimal.
(2) In the application, D is the set of positive differences of Φ ⊂ [1, n0], so M <= n0 − 1 and every window with
at least 2n0 − 2 points (in particular with at least 2n0 − 1 points) is connected.

#### A.3.2 Determinism implies constancy
**Lemma A.3.2.** Let n0 >= 2, Φ ⊂ [1, n0] with at least two elements and differences of gcd 1. Let I = [α, β] with
β − α >= 3n0 − 3, and let f be a function on I such that

    (H) f(x + a) = f(x + a′) for all integers x and all a, a′ ∈ Φ with x, x + a, x + a′ ∈ I.

Then f is constant on W:= [α + n0, β].

*Proof.* Let D be the set of positive differences of Φ; gcd(D) = 1 and max D <= n0 − 1. Let y ∈ W and d = a′ − a ∈ D
(a, a′ ∈ Φ) with y + d ∈ W. Put x:= y − a. Then α <= y − n0 <= x <= y <= β, x + a = y ∈ I and x + a′ = y + d ∈ I, so
(H) gives f(y) = f(y + d). W has β − α − n0 + 1 >= 2n0 − 2 >= 2·max D elements, and Lemma A.3.1 applies. ∎

---------------------------------------------------------------------------------------------------------------

### A.4 Coincidences, pair profiles, run-freeness

Fix a prefix triple (A, n0, x) and an integer Y with n0 <= Y <= x.

#### A.4.1 Pairs and the profile
A **pair** is (i, j) with 1 <= i < j <= r + 1; its *difference* is d = j − i ∈ [1, r], its *bottom* is i, its *top* is j.
A pair (i, j) is **present below Y** if there is a point u ∈ [1, Y] (u < n0 is allowed) with {i, j} ⊂ Δ(u); such a u is a
*witness*. Let P_Y be the set of pairs present below Y.

The **profile of the triple at Y** is the vector b = b(Y) = (b_1, …, b_r),

    b_d:= min{ i: (i, i + d) ∈ P_Y } if some pair of difference d is present below Y, b_d:= ∞ otherwise.

So b_d ∈ [1, r + 1 − d] ∪ {∞}. (In certificates and programs ∞ is written 0.) This is *all* that the profile records
about the triple: for each difference d, the least bottom i <= r + 1 − d such that some single point u <= Y is at the
same time a sum of i and of i + d elements of A.

An (abstract) **profile** is any vector b with b_d ∈ [1, r + 1 − d] ∪ {∞}, d = 1..r; there are (r+1)! of them. Its
pair set is

    P(b):= { (i, i + d): 1 <= d <= r, b_d <= i <= r + 1 − d }.

P(b) is **up-closed**: (i, j) ∈ P(b) and j <= r imply (i+1, j+1) ∈ P(b); and the sets P(b) are exactly the up-closed
sets of pairs. For the profile of a triple,

    P_Y ⊂ P(b(Y)), and P(b(Y)) is the up-closure of P_Y. (4.1)

Only the inclusion P_Y ⊂ P(b(Y)) and the fact that each (b_d, b_d + d) with b_d finite has a witness u_d <= Y are
used below. It is **not** claimed, and not used, that the other pairs of P(b(Y)) are present below Y. Replacing P_Y
by the larger set P(b(Y)) weakens every constraint derived in Sections A.5 and A.6, which is harmless; the purpose is that
profiles are parametrised by r numbers and ordered by a simple order (Lemma A.7.3).

Order: b′ <= b means b′_d <= b_d for all d (with ∞ largest); then P(b) ⊂ P(b′).

#### A.4.2 Generators and runs
For a profile b, the **generators** are the two-element sets g_d:= {b_d, b_d + d} for the d with b_d finite.
A **multiset of generators** is k = (k_1, …, k_r) with k_d >= 0, k_d = 0 when b_d = ∞, and n:= Σ k_d >= 1; its **sum**
is the Minkowski sum S(b, k):= Σ_d (g_d + … + g_d) (k_d times). k **has a run** if S(b, k) contains an r-run
[s, s + r − 1] with top s + r − 1 <= T − 1. The profile b is **T-run-free** if no multiset of generators has a run.
Since every element of S(b, k) is >= Σ k_d·b_d >= n, a run of k has

    n <= s <= T − r. (4.2)

#### A.4.3 The profile of a prefix without saturating point is run-free
**Lemma A.4.3.** Let (A, n0, x) be a prefix triple with no saturating point c <= x, and let n0 <= Y with (T − r)·Y <= x.
Then b(Y) is T-run-free.

*Proof.* Suppose k has a run [s, s + r − 1] for b = b(Y). For each d with k_d > 0 let u_d ∈ [1, Y] be a witness of
(b_d, b_d + d) ∈ P_Y, so g_d ⊂ Δ(u_d). Put c′:= Σ k_d·u_d. By (L1), Δ(c′) ⊇ S(b, k) ⊇ [s, s + r − 1]. By (4.2),
c′ <= n·Y <= s·Y and s <= T − r. By Lemma A.2.4, c″:= c′ + (T − r − s)·a1 is saturating, and since a1 < n0 <= Y,

    c″ <= s·Y + (T − r − s)·Y = (T − r)·Y <= x,

contradicting the hypothesis. ∎

Window bookkeeping for this lemma: witnesses are taken in [1, Y]; at most T − r of them are added; the shift uses at
most T − r − s copies of a1. No other constant enters.

---------------------------------------------------------------------------------------------------------------

### A.5 Successors and compatibility (the type rule)

#### A.5.1 The successor digraph of a profile
For a profile b define the digraph G_b on the vertex set [1, r]:

    Succ_b(h):= { h + 1: h < r } ∪ { s ∈ [1, h]: (s, h + 1) ∈ P(b) } (h ∈ [1, r]).

h → h + 1 is the *climb*; h → s with s <= h is a *drop* (its pair (s, h+1) has difference h + 1 − s >= 1).

**Lemma A.5.1 (transition rule).** Let (A, n0, x) be a prefix triple, n0 <= Y <= x, b = b(Y). If c ∈ [n0, Y], a ∈ Φ and
c + a <= Y, then λ(c + a) ∈ Succ_b(λ(c)).

*Proof.* Let h = λ(c), s = λ(c + a). By (L2), h + 1 ∈ Δ(c + a), so s <= h + 1; also s <= r. If s = h + 1 then h < r and s is
the climb. If s <= h, then s < h + 1 <= r + 1 and {s, h + 1} ⊂ Δ(c + a) with c + a <= Y, so (s, h + 1) ∈ P_Y ⊂ P(b). ∎

#### A.5.2 The type rule
**Lemma A.5.2.** Let (A, n0, x) be a prefix triple, n0 <= Y <= x, b = b(Y). Let x_0 >= n0 and a, a′ ∈ Φ with
y:= x_0 + a + a′ <= Y. Put h = λ(x_0), s_1 = λ(x_0 + a), s_2 = λ(x_0 + a′). Then

    { s_1 + 1, s_2 + 1, h + 2 } ⊂ Δ(y),

and consequently every pair u < v of elements of the set {s_1 + 1, s_2 + 1, h + 2} with v <= r + 1 belongs to P(b).

*Proof.* y = (x_0 + a) + a′ gives s_1 + 1 ∈ Δ(y) by (L2); y = (x_0 + a′) + a gives s_2 + 1 ∈ Δ(y); y = x_0 + a + a′ gives
h + 2 ∈ Δ(y) by (L2) twice. A pair u < v <= r + 1 of these levels is present below Y with witness y. ∎

(The set {s_1 + 1, s_2 + 1, h + 2} may have fewer than three elements; "pair of elements of the set" means two
distinct values. The first level λ(y) of y plays no role.)

**Definition A.5.3 (the relation ~).** Let b be a profile and Λ_0 ⊂ [1, r]. For s_1 ≠ s_2 in Λ_0 write s_1 ≈ s_2 (*compatible*)
if there is h ∈ Λ_0 with s_1, s_2 ∈ Succ_b(h) and such that every pair u < v of elements of {s_1 + 1, s_2 + 1, h + 2} with
v <= r + 1 belongs to P(b). Let ~ be the equivalence relation on Λ_0 generated by ≈.

---------------------------------------------------------------------------------------------------------------

### A.6 Pruning, splitting, and the no-colour-1 lemma

#### A.6.1 Cores and pruning
For a digraph on [1, r] and Λ ⊂ [1, r] call Λ′ ⊂ Λ *self-supporting* if every vertex of Λ′ has an out-neighbour in Λ′ and
an in-neighbour in Λ′. A union of self-supporting subsets of Λ is self-supporting, so there is a largest one,
**Core(Λ)** (possibly empty). Explicitly: Core(Λ) is taken in the digraph G_b of Section A.5.1 *restricted to the
subset* in question, i.e. only arcs h → s with both h and s in the current subset count (Core(Λ) is not Λ intersected
with a core of the whole graph). A self-loop h → h, which is present exactly when (h, h + 1) ∈ P(b) (the drop with
s = h), counts as both an out-neighbour and an in-neighbour of h; so {h} is self-supporting whenever (h, h + 1) ∈ P(b).
The certificate checkers implement exactly this. If Λ_i ⊃ Core(Λ) is a subset of Λ which is not self-supporting, it has a vertex v with no
out-neighbour or no in-neighbour in Λ_i; v ∉ Core(Λ), since a vertex of Core(Λ) has both inside Core(Λ) ⊂ Λ_i. Removing
such vertices one at a time gives a chain

    Λ = Λ_0 ⊋ Λ_1 ⊋ … ⊋ Λ_k = Core(Λ), k = |Λ| − |Core(Λ)|, (A.6.1)

(the chain can only stop at a self-supporting set containing Core(Λ), which is Core(Λ) by maximality).

**Lemma A.6.1 (pruning).** Let (A, n0, x) be a prefix triple, n0 <= Y <= x, b = b(Y), G = G_b. Let Λ ⊂ [1, r] and
n0 <= α <= β <= Y with λ(c) ∈ Λ for all c ∈ [α, β]. Let k = |Λ| − |Core(Λ)|. Then λ(c) ∈ Core(Λ) for all
c ∈ [α + k·a1, β − k·a1].

*Proof.* Induction along (A.6.1): assume λ ∈ Λ_i on [α_i, β_i]:= [α + i·a1, β − i·a1], and Λ_{i+1} = Λ_i ∖ {v}.
If v has no out-neighbour in Λ_i and λ(z) = v for some z ∈ [α_i, β_i − a1], then z + a1 ∈ [α_i, β_i], and by Lemma A.5.1
λ(z + a1) ∈ Succ(v) ∩ Λ_i = ∅, impossible. If v has no in-neighbour in Λ_i and λ(z) = v for some z ∈ [α_i + a1, β_i], then
z − a1 ∈ [α_i, β_i] (so z − a1 >= n0 and g:= λ(z − a1) ∈ Λ_i), and by Lemma A.5.1 v ∈ Succ(g), impossible. In both cases
λ ≠ v on [α_i + a1, β_i − a1]. ∎

#### A.6.2 Splitting
**Lemma A.6.2 (splitting).** Let (A, n0, x) be a prefix triple, n0 <= Y <= x, b = b(Y), Λ_0 ⊂ [1, r] any set, and ~ the
relation of Definition A.5.3 on Λ_0. Let n0 <= α <= β <= Y with λ(c) ∈ Λ_0 for all c ∈ [α, β] and

    β − α >= 4n0 − 3.

Then there is a single ~-class C ⊂ Λ_0 such that λ(c) ∈ C for all c ∈ [α + n0, β − n0].

*Proof.* If Λ_0 = ∅ the lemma is vacuous: [α, β] is non-empty and λ(c) ∈ [1, r] is defined for every c ∈ [α, β] ⊂ [n0, x]
by (C), so the hypothesis λ(c) ∈ Λ_0 cannot hold. Assume from now on Λ_0 ≠ ∅.
Let I′:= [α, β − n0] and f(c):= the ~-class of λ(c), c ∈ I′. Check (H) of Lemma A.3.2: let x_0, x_0 + a,
x_0 + a′ ∈ I′ with a, a′ ∈ Φ, and h, s_1, s_2 as in Lemma A.5.2. Then y = x_0 + a + a′ <= β − n0 + n0 = β <= Y, so Lemma A.5.2
applies; h, s_1, s_2 ∈ Λ_0 because the three points lie in [α, β]; and s_1, s_2 ∈ Succ(h) by Lemma A.5.1. Hence s_1 = s_2
or s_1 ≈ s_2, and f(x_0 + a) = f(x_0 + a′). The length condition of Lemma A.3.2 for I′ is (β − n0) − α >= 3n0 − 3. So f is
constant on [α + n0, β − n0]. ∎

#### A.6.3 The no-colour-1 lemma
**Lemma A.6.3.** Let (A, n0, x) be a prefix triple and n0 <= α′ <= β′ <= x. If λ(c) ≠ 1 for every c ∈ [α′, β′] (that is,
A ∩ [α′, β′] = ∅), then β′ <= r·(α′ − 1). In particular there is no such interval with β′ > r·α′.

*Proof.* By (C), β′ = a_1 + … + a_j with j <= r and a_i ∈ A. Each a_i is positive, hence <= β′, and it is not in
[α′, β′], hence a_i <= α′ − 1. So β′ <= j(α′ − 1) <= r(α′ − 1). ∎

---------------------------------------------------------------------------------------------------------------

### A.7 The finite condition and the main theorem

#### A.7.1 1-bad profiles and TS1(r)
Let b be a profile, G = G_b (Section A.5.1), and
- Λ_0:= Core([1, r]);
- ~ the relation of Definition A.5.3 on Λ_0;
- if 1 ∈ Λ_0: C_1:= the ~-class of 1.

**Definition A.7.1.** b is **1-bad** if 1 ∈ Λ_0 and 1 ∈ Core(C_1).

> **TS1(r).** No profile b (for r) is both T-run-free and 1-bad.

TS1(r) is a statement about the (r+1)! vectors b; it does not mention A, n0 or x.

#### A.7.2 Real profiles are 1-bad
**Theorem A.7.2.** Let (A, n0, x) be a prefix triple for r >= 2 and Y an integer with

    (r² + 3r + 1)·n0 <= Y <= x.

Then the profile b(Y) is 1-bad. (No assumption about saturating points.)

*Proof.* All windows below are sub-intervals of [n0, Y]; Succ, Core, ~ refer to b = b(Y). Recall 1 <= a1 <= n0 − 1.

*Step 1 (pruning).* λ ∈ [1, r] on [n0, Y]. Let k:= r − |Λ_0|. By Lemma A.6.1, λ ∈ Λ_0 on
[α_0, β_0]:= [n0 + k·a1, Y − k·a1].

*Step 2 (splitting).* β_0 − α_0 = Y − n0 − 2k·a1 >= (r² + 3r)·n0 − 2r(n0 − 1) >= (r² + r)·n0 >= 4n0 − 3. By Lemma A.6.2
there is a ~-class C with λ ∈ C on [α_1, β_1]:= [α_0 + n0, β_0 − n0].

*Step 3 (second pruning).* If 1 ∈ Λ_0 and C = C_1, let k′:= |C_1| − |Core(C_1)| <= |Λ_0| = r − k; by Lemma A.6.1 (with
Λ = C_1 on [α_1, β_1]), λ ∈ Core(C_1) on [α_2, β_2]:= [α_1 + k′·a1, β_1 − k′·a1]. In the other cases put k′:= 0 and
[α_2, β_2]:= [α_1, β_1]. In all cases k + k′ <= r, so

    α_2 = 2n0 + (k + k′)·a1 <= 2n0 + r(n0 − 1), β_2 = Y − n0 − (k + k′)·a1 >= Y − n0 − r(n0 − 1).

*Step 4 (colour 1 is needed).* Suppose b is not 1-bad. Then one of the following holds, and in each case λ ≠ 1 on
[α_2, β_2]: (a) 1 ∉ Λ_0 (λ ∈ Λ_0 there); (b) 1 ∈ Λ_0 and C ≠ C_1 (λ ∈ C there, and 1 ∉ C); (c) 1 ∈ Λ_0, C = C_1 and
1 ∉ Core(C_1) (λ ∈ Core(C_1) there). But

    β_2 − r(α_2 − 1) >= Y − n0 − r(n0 − 1) − 2r·n0 − r²(n0 − 1) + r = Y − (r² + 3r + 1)·n0 + r² + 2r > 0,

so β_2 > r(α_2 − 1) (in particular α_2 <= β_2, as r(α_2 − 1) >= α_2 − 1), and n0 <= α_2, β_2 <= Y <= x. This contradicts
Lemma A.6.3. Hence b is 1-bad. ∎

Every constant: the two prunings cost (k + k′)·a1 <= r(n0 − 1) at each end; the splitting costs n0 at each end and needs a
window of length >= 4n0 − 3; Lemma A.6.3 needs β_2 > r(α_2 − 1).

#### A.7.3 Monotonicity
**Lemma A.7.3.** Let b′ <= b be profiles (Section A.4.1).
(i) If b is 1-bad, then b′ is 1-bad.
(ii) If a multiset k has a run for b, then the same k has a run for b′. Hence if b′ is T-run-free then so is b.

*Proof.* (i) P(b) ⊂ P(b′), so Succ_b(h) ⊂ Succ_b′(h) for all h: G_b is a subgraph of G_b′. A set that is self-supporting in
G_b is self-supporting in G_b′; hence Core_b(Λ) ⊂ Core_b′(Λ′) whenever Λ ⊂ Λ′. So Λ_0 ⊂ Λ_0′. If s_1 ≈ s_2 for b (with
h ∈ Λ_0, s_1, s_2 ∈ Λ_0 ∩ Succ_b(h), pairs in P(b)), then s_1 ≈ s_2 for b′ (same h; Λ_0 ⊂ Λ_0′, Succ_b ⊂ Succ_b′,
P(b) ⊂ P(b′)). So each ~-class of b is contained in a ~′-class of b′; in particular, if 1 ∈ Λ_0, then C_1 ⊂ C_1′ and
1 ∈ Core_b(C_1) ⊂ Core_b′(C_1′).
(ii) k_d > 0 implies b_d finite, hence b′_d finite. S(b′, k) = S(b, k) − t with t:= Σ k_d(b_d − b′_d) >= 0. A run
[s, s + r − 1] ⊂ S(b, k) gives the run [s − t, s − t + r − 1] ⊂ S(b′, k) with smaller top. ∎

#### A.7.4 The main theorem
> **Theorem A.7.4.** Let r >= 2 and suppose TS1(r) holds. Then UZ(r, C_r) holds with C_r = (T − r)(r² + 3r + 1): every
> prefix triple (A, n0, x) with x >= C_r·n0 has a saturating point c <= C_r·n0.

*Proof.* Let x′:= C_r·n0 and A′:= A ∩ [1, x′]. By (L3), (A′, n0, x′) is a prefix triple and a point c <= x′ is
saturating for A′ iff it is for A. Suppose A′ has no saturating point c <= x′. Put Y:= (r² + 3r + 1)·n0, so that
n0 <= Y and (T − r)·Y = x′. By Lemma A.4.3 the profile b(Y) of (A′, n0, x′) is T-run-free. By Theorem A.7.2 (Y <= x′) it is
1-bad. This contradicts TS1(r). ∎

**Corollary A.7.5.** If TS1(r) holds, then Theorem 2 of the main text holds for this r, with the constant of Theorem 3.1. (Proposition A.2.5 with
C = C_r.)

---------------------------------------------------------------------------------------------------------------
### A.8 Certificates for TS1(r)

#### A.8.1 The proof tree
Write a profile as (b_1, …, b_r) with 0 for ∞. A *prefix* is (b_1, …, b_e), 0 <= e <= r, b_d ∈ {0} ∪ [1, r + 1 − d]. For a
prefix π let Q(π) be the statement

    Q(π): no profile beginning with π is both T-run-free and 1-bad.

Q(()) is TS1(r) (here () is the empty prefix). Two kinds of leaves establish Q:
- **N-leaf at π = (b_1..b_e):** the profile π·1^{r−e}:= (b_1, …, b_e, 1, …, 1) is not 1-bad. Then no profile b beginning
  with π is 1-bad: π·1^{r−e} <= b (1 is the least possible entry), and Lemma A.7.3(i). So Q(π).
- **R-leaf at π·v = (b_1..b_{d−1}, v), v >= 1, with multiset k = (k_1..k_d):** k has a run for the generators of
  (b_1, …, b_{d−1}, v). Then every profile beginning with (b_1..b_{d−1}, v′), 1 <= v′ <= v, has a run (the generators
  g_1..g_d of such a profile are those of (b_1..b_{d−1}, v′); Lemma A.7.3(ii) for v′ < v). So Q(π·v′) for 1 <= v′ <= v.

An *internal node* π of length e = d − 1 < r has the children π·0, π·(r+1−d), π·(r−d), …, π·1, visited in this order; if
some child π·v is an R-leaf, the children π·v′ with v′ < v are not visited. If Q holds for all visited children that are
not R-leaves, then Q(π) holds, because every profile beginning with π begins with exactly one π·w, w ∈ {0} ∪ [1, r+1−d].
A prefix of length r that is not an N-leaf cannot be internal.

#### A.8.2 Certificate format
A text file, one leaf per line, tokens separated by blanks:

    N b_1 … b_e          (e may be 0: the line "N" alone)
    R b_1 … b_d | k_1 … k_d
    X b_1 … b_r

"X" lines are produced by the emitter for full profiles that it finds run-free and 1-bad; a certificate containing an
X line proves nothing (it occurs only for r <= 5). The tree itself is not stored: it is determined by the set of leaves
through the walk of A.8.1.

**What a verified certificate proves:** TS1(r), given Lemma A.7.3(i) (and nothing else of Sections A.2–A.7; the first checker
re-verifies the run for every v′ < v explicitly, so it does not rely on Lemma A.7.3(ii)).

#### A.8.3 The checkers
The first checker (`checker.py`, about 100 lines) reads the leaves and walks the tree from the empty prefix: at an
N-leaf it decides directly whether π·1^{r−e} is 1-bad (sets of pairs, Succ, Core by repeated deletion, ~ by union–find,
Core of the class of 1) and fails if it is; at an R-leaf it computes the sum set of the multiset by repeated
S ← (S + b_d) ∪ (S + b_d + d) (as bit sets), looks for r consecutive elements s..s+r−1 with 1 <= s and s + r − 1 <= T − 1,
and repeats this for every v′ < v with the same multiset. It rejects files with X lines. A mutation test on the r = 10
certificate (deleted N lines, deleted R lines, decremented multiplicities, truncated N prefixes, incremented R values:
165 mutants) rejected every mutant. The second checker (`checker_alt.py`) was written separately from the same definitions
(plain Python sets; it uses Lemma A.7.3(ii) for v′ < v). Both report identical node and leaf counts and 0 unused lines.

#### A.8.4 The certificates
SHA-256 of the uncompressed certificate files (one leaf per line; no X lines):

| r | T | N-leaves | R-leaves | SHA-256 |
|---|---|---|---|---|
| 6 | 20 | 40 | 36 | 4bfa2827635c68c447005059bbc658087f817bd1c5b87c389bc7dd19247566de |
| 7 | 25 | 103 | 94 | cc03d95341ae964adddd2e7c6cf1c8f300ff53f01bbea813646108e60538e41a |
| 8 | 32 | 257 | 268 | 2468cd54b7adead759b22d42d86770756b7ab44a3a4a1e6b16c36b431c5218f4 |
| 9 | 39 | 436 | 492 | 513660d592ade9f25adfcff9388bb74fd74d4f70e14b7e54079396d5578882fe |
| 10 | 46 | 1869 | 2076 | 3601d19bc855356e896a971b12eae38297f7c7de2f2afdbd697aa3a0b2b2ad4b |
| 11 | 55 | 3396 | 3998 | 5981f8619e7d68cbd5d8eccf88861d4ca6d99dba8fe2e815c5e4a30a3b4a519c |
| 12 | 64 | 20510 | 23113 | 542fc47d9617fcc4bc5f5c00d1dcb577e407332c317839352269cade87b90504 |
| 13 | 73 | 41578 | 48864 | af9fdfda93b83d2e7eebf83087cd7daa302a23e263a3dfe5c6682e0c8e60912e |
| 14 | 84 | 288495 | 331452 | 3a90bf2bee5471b450b93165996f5687ebbfe50a3f36ad53b1e596839242defd |
| 15 | 95 | 627056 | 736501 | 64aeb13723219f9bc71438257052afe1973403ab2d2598e7a6e965331138f7f5 |

The emitter is deterministic and reproduces these files byte for byte.

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------

## Appendix B. Proofs of the leaves outside the thin strip

**Conventions for Appendices B–E.** Notation is that of Section 3.4. Mathematical expressions in these appendices are
written in plain text with Unicode symbols (≤, ≥, τ_d, θ, …). Throughout, r is fixed, T = ⌊r(r+4)/3⌋, P is a profile
with connected pair graph H = H(P), D is its set of present differences, τ_d = b_d + d, and l_d is the number of
H-edges of difference d. In case L, n = d_1 is the least bottom-1 difference, m = r − n, a *label* is a d ∈ D with
d ≠ n read modulo n, and TGT = T + n − r. When a unit θ modulo n is fixed, A ∈ [1, n/2) is its representative,
A′ = n − A, B = 2A, B′ = n − 2A, and δ_d = b_d − m. "The target holds" means that mintop(b) ≤ T − 1, which by the cover
form (Section 3.4, proved in §B.4) follows from C(F) ≤ TGT for one multiset F of labels. A *lift* is a label n + ρ,
1 ≤ ρ ≤ m.

Each statement carries one of the tags [proved] (a complete written proof follows), [verified by computer] (a finite
check, by the programs listed in the Ancillary files; where a range of Section 4 rests on it, the check is part of the
proof), or [proved; also verified by computer]. Subsection numbers (1, 2, …) inside a section refer to that section.

### B.1 Theorem C (1-bad ⟺ H(P) connected)

**Theorem C.** A profile b is 1-bad if and only if its pair graph H(P) is connected. [proved; also verified by computer]

*Proof of ⟹.*
- (i) Every generator of the relation ~ (Definition A.5.3) is an edge or a 2-path of H: the relation R1 relates a drop
  target s of h < r with h + 1, and (s, h + 1) ∈ P with h + 1 ≤ r; the relation R2 at h < r gives the path
  s_1 – (h + 1) – s_2; R2 at h = r is exactly a top edge. Since 1 ∈ Λ_0 (part of the definition of 1-bad), the class C_1
  lies inside the H-component of 1.
- (ii) By Lemma F below, [1, m′] lies in that component, where m′ = min(t_0 − 1, r).
- (iii) Let (b_0, t_0) be a pair of least top, with d_0 = t_0 − b_0. For every y ∈ [t_0, r] we have y − d_0 ≥ b_0, so
  (y − d_0, y) ∈ P is an H-edge. Repeating the step from y lands in [1, t_0 − 1]. So [1, r] is one component.

*Proof of ⟸.*
- H is connected and r ≥ 2, so vertex 1 has an H-edge: (1, y) ∈ P with y ≤ r, or a top edge at 1, i.e. (1, r + 1) ∈ P.
  Either way 1 has an in-neighbour (a drop to 1).
- Vertex r has an H-edge: (x, r) ∈ P gives (x + 1, r + 1) ∈ P, and a top edge gives some (s, r + 1) ∈ P. Either way r
  has a drop.
- The vertices 2, …, r − 1 have a climb in and a climb out. So nothing is pruned and Λ_0 = [1, r]. (For r = 2 both of
  the two preceding arguments are needed.)
- On Λ_0 = [1, r], R1 relates x ~ y for every (x, y) ∈ P with y ≤ r (x is a drop target of y − 1, and y is its climb
  target), and R2 at h = r relates exactly the top edges. So ~ contains the edges of H, hence C_1 = [1, r] and
  Core(C_1) = [1, r] ∋ 1. ∎

Step (ii) uses the following lemma. Let D = {d : b_d < ∞} and t_0 := min_{d∈D}(b_d + d), the least top of a pair of
P(b). If D ≠ ∅, then t_0 ≤ r + 1, since b_d ≤ r + 1 − d.

**Lemma F (forced climb).** If b is 1-bad, then [1, min(t_0 − 1, r)] ⊂ Core(C_1). In particular (by (i), since
Core(C_1) ⊂ C_1), [1, min(t_0 − 1, r)] lies in the H-component of 1. [proved]

*Proof.* If D = ∅, then P(b) = ∅, vertex r has no successor (no climb from r, no drop), and removing r, r − 1, …, 1 in turn shows Λ_0 = ∅, so b is
not 1-bad;
so assume D ≠ ∅ and put m′ = min(t_0 − 1, r). Every pair (x, y) ∈ P(b) has y = x + d with d ∈ D and x ≥ b_d, so y ≥ t_0.
Let 1 ≤ h ≤ m′ − 1. A drop from h is an arc h → s with (s, h + 1) ∈ P(b); its pair has top h + 1 ≤ m′ ≤ t_0 − 1 < t_0,
so there is none. Since h < m′ ≤ r, the climb h → h + 1 exists. Hence Succ_b(h) = {h + 1}.
By 1-badness, 1 ∈ Core(C_1). Core(C_1) is self-supporting in the digraph restricted to C_1 (Section A.6), so each of its
vertices has an out-neighbour in Core(C_1). If h ∈ Core(C_1) and h ≤ m′ − 1, its only out-neighbour is h + 1, so
h + 1 ∈ Core(C_1). Induction from h = 1 gives [1, m′] ⊂ Core(C_1). ∎

The intermediate form **FI**
("[1, min(t_0 − 1, r)] lies in one H-component") and **CX** ("H is connected") are equivalent to 1-badness by the
proof above, and this equivalence is also verified by computer (below).

**Corollaries.** TS1(r) holds if and only if no T-run-free profile has a connected pair graph. Together with Theorem
A.7.4 this is the whole remaining step to Theorem 2. The monotonicity Lemma A.7.3(i) becomes immediate: more pairs give
more edges.

**Edge description of H.**
- A present difference δ contributes the pair edges {x, x + δ}, x ∈ [b_δ, r − δ]: r + 1 − τ_δ edges.
- A top edge adds something new in one place only: the δ-edge at position b_δ − 1. It is present if and only if the two
  differences r + 2 − b_δ and r + 2 − τ_δ are both present. (A top edge {s_1, s_2} has s_i = r + 1 − d_i with
  δ = d_1 − d_2 and b_δ ≤ s_1 + 1; if s_1 ≥ b_δ it is already a pair edge.)

**Computer verification.** Theorem C was compared with the definition of 1-badness on all profiles for r = 4, …, 9
(69, 459, 3604, 31156, 297355, 3088741 1-bad profiles): no disagreement. A run of the TS1 certificate search with the
1-badness test replaced by FI reproduces the search tree node for node for r = 6, …, 15 (for r = 15: 881272 internal
nodes, 736501 R-leaves, 627056 N-leaves; no profile is FI and T-run-free). An independent checker with the N-leaf test
replaced by FI verifies the stored certificates for r = 6, …, 12. So Lemma CX holds for r = 6, …, 12 by certificate and
for r = 13, 14, 15 by search; for r = 4, 5 it fails exactly as TS1 fails.

---------------------------------------------------------------------------------------------------------------

### B.2 Theorem K and the Growth Lemma

**Theorem K.** Let r ≥ 6 and let H(P) be connected. Suppose D contains coprime p < q with β := max(b_p, b_q) and
β + p + q ≤ r + 2. Then mintop ≤ T − 1. [proved for every r in Regime 1 and for r ≥ 64 in Regime 2; Regime 2 for
r = 6, …, 400 verified by computer]

The witness is the seed (q − 1)g_p + p·g_q. In Regime 2 it is followed by j copies of g_q and then by growth steps
controlled by the Growth Lemma. Write s = p + q and R = r + 2 (so the hypothesis reads β + s ≤ R).

**Growth Lemma GL.** Let H(P) be connected. Let l ≥ 1, e := r − l ≥ 1, and assume e ≤ l + 1; for e = 2 assume l ≥ 2,
and for e ≥ 3 assume l ≥ 4. Then growth steps take length l to length r at total cost at most γ(e), where
γ = 2, 4, 6, 9, 14, 17 for e = 1, …, 6 and γ(e) = ⌊(e + 3)²/4⌋ − 1 for e ≥ 7. [proved]

(The condition l ≥ 2 for e = 2 is needed: the only counterexample without it is r = 3, l = 1, b = (3, 2, 1).)
Connectivity is used only through one fact: every vertex has an H-edge. Lemma GL does not refer to the pair (p, q).

**1. Slack of the seed.** The seed consists of q − 1 copies of g_p and p copies of g_q. Its sum set is
(q − 1)b_p + p·b_q + S_0 with S_0 = {ip + jq : 0 ≤ i ≤ q − 1, 0 ≤ j ≤ p}, and M_0 := max S_0 = (q − 1)p + pq.

*Seed claim.* S_0 ⊇ [c, M_0 − c] with c = (p − 1)(q − 1). [proved; also verified by computer]

*Proof.* Since gcd(p, q) = 1, every integer N ≥ c is of the form i′p + j′q with i′, j′ ≥ 0 (Sylvester). Let
i ∈ [0, q − 1] with i ≡ i′ (mod q) and j = j′ + (i′ − i)p/q; then i′ ≥ i, so j ≥ j′ ≥ 0 and N = ip + jq. This
representation with i ∈ [0, q − 1], j ∈ ℤ is unique, as i is determined by N modulo q. Now let c ≤ N ≤ M_0 − c. Then
M_0 − N ≥ c, so M_0 − N = i″p + j″q with i″ ∈ [0, q − 1], j″ ≥ 0, and N = (q − 1 − i″)p + (p − j″)q. By uniqueness,
i = q − 1 − i″ and j = p − j″ ≤ p. So N ∈ S_0. ∎

(Checked by bitset for every coprime p < q ≤ r, r ≤ 24.) The interval [c, M_0 − c] has length
L = M_0 − 2c + 1 = p + 2q − 1 ≥ 4, and the base of the seed is (q − 1)b_p + p·b_q ≤ (s − 1)β.
Put F_0 = (s − 1)β + c + r − 1, σ = T − 1 − F_0, and E = r − L = R − 1 − s − q. Then

  σ ≥ ⌈E + E²/3⌉.

*Proof.* F_0 ≤ sR − s² + pq − 2 and pq ≤ (s² − 1)/4 (if s is even, p and q are odd and distinct, so pq ≤ (s² − 4)/4).
With y = s − 2R/3 this gives 4F_0 ≤ 4R²/3 − 3y² − 9, and 4(T − 1) ≥ 4R²/3 − 12, so 4σ ≥ 3y² − 3. Since 2q ≥ s + 1,
E ≤ R − 3/2 − 3s/2 = −3/2 − 3y/2, so −y ≥ 1 + 2E/3 > 0 when E ≥ 1. Hence σ ≥ 3((1 + 2E/3)² − 1)/4 = E + E²/3, and σ is
an integer. ∎

The bound is attained at (p, q) = (1, 2), r = E + 5 (verified by computer for r ≤ 400). A smaller β only adds
(s − 1)(R − s − β). So mintop ≤ T − 1 as soon as the growth from L (or from L + jq, paying j·b_q ≤ jβ) costs at most σ.
The values of ⌈E + E²/3⌉ are 2, 4, 6, 10, 14, 18, 24, 30, ….

**2. Proof of the Growth Lemma.**
- *Deficit* x means current length r − x.
- The *finisher cost* is f(x) := min{b_d : x ≤ d ≤ r − x}; such a d is usable at deficit x and completes the run. f is
  non-decreasing in x.
- A *step* is a d ≤ e − 1. Since e ≤ l + 1, every step is usable from the start and stays usable.
- k := min{b_d : d ≤ e − 1} (k = ∞ if there is no step), and g is a step attaining it.

*Vertex lemma V.* Let 1 ≤ x ≤ r. Vertex x has an H-edge, of one of the types:
- U-pair {x, x + d}: b_d ≤ x, d ≤ r − x;
- U-top {x, x + d}: b_d = x + 1, d ≤ r − x; it also gives b_{r+1−x} ≤ x and b_{r+1−x−d} ≤ x + d, from (x, r + 1) and
  (x + d, r + 1) ∈ P;
- D-pair {x − d, x}: b_d ≤ x − d;
- D-top: b_d ≤ x − d + 1 ≤ x.
Hence either f(x) ≤ x + 1 (a U-edge with d ≥ x), or some d ≤ x − 1 has b_d ≤ x + 1; equality b_d = x + 1 occurs only for
a U-top edge.

*Lemma V2.* Suppose every d ≤ x − 1 has b_d ≥ x + 1, and r ≥ 2x − 1. Then the cost to finish from deficit x is at most
max(x + 1, 2x − 1) if r ≥ 3x − 2, and at most 2x + 1 always.
*Proof.* Either f(x) ≤ x + 1, or there is a U-top edge with d ≤ x − 1. In the second case, d′ = r + 1 − x − d is usable,
costs at most x + d ≤ 2x − 1, and finishes if r ≥ 3x − 2. Alternatively, take the step d (cost x + 1) and then
r + 1 − x (cost ≤ x); the latter is then usable (this needs d ≤ r − x, which with d ≤ x − 1 needs r ≥ 2x − 1) and
finishes since r ≥ 2x − 1. ∎

In every application below x = e or x = k − 1 ≤ e − 1, and r = l + e ≥ 2e − 1, so r ≥ 2x − 1 holds.

*Cases by k.*
- (A) k ≤ 2: at most e steps, each of cost ≤ 2; total ≤ 2e.
- (B) k ≥ e + 2: Lemma V at x = e gives f(e) ≤ e + 1.
- (C) k = e + 1: Lemma V2 at x = e; total ≤ 2e + 1, or ≤ max(e + 1, 2e − 1) if r ≥ 3e − 2.
- (D) 3 ≤ k ≤ e: for x ≤ k − 2, V gives f(x) ≤ x + 1 (a step-sized edge at x would cost ≤ x + 1 < k). Repeat the step g
  (cost k each); at most e − k + 1 steps reach deficit ≤ k − 1. If the landing deficit is ≤ k − 2, finish at cost
  ≤ f(k − 2) ≤ k − 1; if it is exactly k − 1, use V2 at x = k − 1 (its hypothesis holds by the definition of k). Crude
  total: k(e − k + 3) − 1; refined total: k(e − k + 1) + max(k − 1, V2(k − 1)).

For e ≥ 7 the crude bounds give max(2e, e + 1, 2e + 1, max_k k(e − k + 3) − 1) = ⌊(e + 3)²/4⌋ − 1. For e ≤ 6 the refined
bounds give 2, 4, 6, 9, 14, 17; they use r ≥ 3x − 2 only where this follows from l ≥ 4 (e = 3, k = 4, x = 3: r ≥ 7;
e = 4, 5, k = 4: r ≥ 7; e = 6, k = 5: r ≥ 10). The table of case values was evaluated by computer. ∎

*Comparison γ ≤ ⌈E + E²/3⌉.* For e ≤ 8 directly (2 ≤ 2, 4 ≤ 4, 6 ≤ 6, 9 ≤ 10, 14 ≤ 14, 17 ≤ 18, 24 ≤ 24, 29 ≤ 30); for
e ≥ 9, (e + 3)²/4 − 1 ≤ e + e²/3 is equivalent to e² − 6e − 15 ≥ 0.

*Computer verification of GL.* Against an exact growth computation on all minimal connected profiles with r ≤ 12
(r = 12: 17,975 profiles), and by adversarial searches for each e = 2, …, 8 at r = 18 and for all e at r = 13, 16, 20,
25, 30, 40: no violation.

**3. Proof of Theorem K.**

*Regime 1: E ≤ L + 1.* The case E ≤ 0 (the seed alone, L ≥ r) is Lemma BP below. Otherwise GL applies with
l = L ≥ 4 and e = E ≤ l + 1, and the cost is γ(E) ≤ ⌈E + E²/3⌉ ≤ σ.

**Lemma BP (balanced pair, E ≤ 0).** Let r ≥ 2, let p < q be coprime in D with β = max(b_p, b_q), β + p + q ≤ r + 2
and p + 2q ≥ r + 1. Then (q − 1)g_p + p·g_q has an r-run with top at most F_0 = (s − 1)β + c + r − 1, and F_0 ≤ T − 1.
[proved; also verified by computer for r ≤ 300]

*Proof.* By the seed claim the sum set contains base + [c, M_0 − c], an interval of length L = p + 2q − 1 ≥ r. So it
contains the r-run base + [c, c + r − 1], whose top is at most (s − 1)β + c + r − 1 = F_0. It remains to show
F_0 ≤ T − 1. With β ≤ R − s and c = pq − s + 1, F_0 ≤ sR − s² + pq − 2. As p, q are coprime, pq ≤ (s² − 1)/4 if s is
odd, and pq ≤ (s² − 4)/4 if s is even (then p and q are odd and distinct, so q − p ≥ 2). Put y = s − 2R/3; then
4sR − 3s² = 4R²/3 − 3y². Since T = ⌊(R² − 4)/3⌋, we have 4(T − 1) = 4R²/3 − 12 if 3 | R and 4(T − 1) = 4R²/3 − 28/3
otherwise; in both cases 4(T − 1) ≥ 4R²/3 − 12.
- s even: 4F_0 ≤ 4R²/3 − 3y² − 12 ≤ 4(T − 1).
- s odd and |y| ≥ 1: 4F_0 ≤ 4R²/3 − 3y² − 9 ≤ 4R²/3 − 12 ≤ 4(T − 1).
- s odd and |y| < 1, i.e. |3s − 2R| < 3. If 3 | R, R = 3t, this forces s = 2t, which is even; so R = 3t + ρ with
  ρ ∈ {1, 2}, and the only odd solution is s = 2t + 1. Then pq ≤ t(t + 1). For ρ = 1:
  F_0 ≤ (2t + 1)(3t + 1) − (2t + 1)² + t(t + 1) − 2 = 3t² + 2t − 2 = (R² − 7)/3 = T − 1. For ρ = 2:
  F_0 ≤ (2t + 1)(3t + 2) − (2t + 1)² + t(t + 1) − 2 = 3t² + 4t − 1 = (R² − 7)/3 = T − 1. ∎

Equality F_0 = T − 1 occurs (at (p, q) = (t, t + 1) with β = R − s), so the bound is sharp.

*Regime 2: E ≥ L + 2.* Then r ≥ 3s + 1, so R ≥ 3s + 3.
- Add copies of g_q; each is a growth step (q ≤ L) of cost b_q ≤ β.
- Let j be least with l_j = L + jq ≥ (r − 1)/2. Then E_j ≤ l_j + 1 and E_j ≤ (R − 1)/2.
- Minimality of j gives jβ < (R − s)(R − 1 − 2s)/(2q) ≤ (R − s)(R − 1 − 2s)/(s + 1).
- GL gives γ(E_j) ≤ (E_j + 3)²/4 − 1 ≤ (R + 5)²/16 − 1.
- It suffices that (R − s)(R − 1 − 2s)/(s + 1) + (R + 5)²/16 − 1 ≤ (2R − 3s)²/12 − 3/4 (≤ σ). After multiplication
  by 192(s + 1) it suffices that
    Q(R) = (52s − 140)R² + (−192s² + 264s − 120)R + 144s³ − 240s² − 252s − 252 ≥ 0.
  (This Q is weaker than the exact inequality by 192(R − s), which is conservative.)
- For s ≥ 14: Q(3s + 3) = 36s³ − 348s² − 1872s − 1872 > 0 and Q′(3s + 3) = 120s² − 264s − 960 > 0, so Q ≥ 0 on
  R ≥ 3s + 3. For 3 ≤ s ≤ 13 the largest root of Q is below 65.4 (s = 3 is the worst).
- So Regime 2 is proved for R ≥ 66, i.e. r ≥ 64. (The roots and the algebra of Q were checked by computer.)
- For r = 6, …, 400, every coprime pair, the worst case b_p = b_q = β = R − s and the optimal j:
  σ − (jβ + γ(E_j)) ≥ 0 [verified by computer, two programs]; also for s ≤ 10 up to r = 3000.

Together: Theorem K holds for all r ≥ 6. ∎

**End-to-end check** [verified by computer]. The witness (seed, j copies, exact growth) was built as an explicit multiset,
its sum set computed, and the r-run top found ≤ T − 1: for every pair with p + 2q ≤ r in every minimal connected profile,
r = 6, …, 12 (3,261 cases), and for 1,047 adversarial profiles with r = 12, …, 36.

---------------------------------------------------------------------------------------------------------------

### B.3 The Prefix Lemma

**Lemma P (Prefix Lemma).** Let δ ∈ D and let l_δ be the number of distinct H-edges {x, x + δ}. Their upper endpoints are
exactly [r − l_δ + 1, r], and l_δ = (r + 1 − τ_δ) + t_δ with t_δ ∈ {0, 1}. Hence τ_δ ≤ r + 2 − l_δ. Moreover t_δ = 1 if
and only if b_δ ≥ 2 and the two *helpers* r + 2 − b_δ = l_δ + δ and r + 2 − τ_δ = l_δ both lie in D; the extra edge is
then {b_δ − 1, τ_δ − 1}. For d ∉ D put l_d = 0. [proved; also verified by computer on all profiles, r = 2, …, 10]

*Proof.* Pair edges of difference δ are (x, x + δ) with x ≥ b_δ and x + δ ≤ r; their upper endpoints are [τ_δ, r]. A top
edge {s_1, s_1 + δ} needs (s_1 + 1, s_1 + δ + 1) ∈ P, so s_1 ≥ b_δ − 1; if s_1 ≥ b_δ it is already a pair edge. So the
only new one is s_1 = b_δ − 1 (which requires b_δ ≥ 2), with upper endpoint τ_δ − 1; it needs (s_1, r + 1) and
(s_1 + δ, r + 1) ∈ P, i.e. the differences r + 2 − b_δ and r + 2 − τ_δ in D. Since τ_δ ≤ r + 1, adding τ_δ − 1 keeps the
set of upper endpoints an interval ending at r. ∎

**Corollary (prefix quotient).** Let b_n = 1 with 2 ≤ n ≤ r, and φ(x) = (r − x) mod n. The n-edges make each residue
class modulo n a path, so H is connected if and only if Q is connected, where Q is the graph on Z/n whose edges are, for
every δ ∈ D with n ∤ δ, the pairs {y, y + δ} with 0 ≤ y ≤ l_δ − 1. (The edge with upper endpoint r − y joins φ = y to
φ = y + δ.) With λ := max{l_δ : n ∤ δ}, every Q-edge has an endpoint (its base point) in {0, …, λ − 1}. Differences in one
residue class have nested sets of base points (both start at 0), so their edges never add up.

*Computer verification.* The interval property was checked for every difference and every d_1 with 3d_1 > r on all
minimal connected profiles for r = 6, …, 11 and on 150–226 random connected profiles each for r = 13, 16, 24, 32:
0 failures.

---------------------------------------------------------------------------------------------------------------

### B.4 Theorem S and the cover form

Fix n with b_n = 1 and 2 ≤ n ≤ (r + 3)/2. A label is a d ∈ D with n ∤ d, read as a residue modulo n. Facts used:
- **(P)** The Prefix Lemma: for every label d, τ_d ≤ r + 2 − l_d and l_d = r + 1 − τ_d + t_d; if t_d = 1 then b_d ≥ 2 and
  the helpers l_d and l_d + d are in D. In the coordinate φ, Q has the edges {y, y + d}, 0 ≤ y < l_d, and Q is connected
  because H is.
- **(C) Cover form.** Let F be a multiset of labels whose sub-multiset sums meet every residue modulo n, and let M be
  the largest, over the residues, of the least sub-multiset sum in that residue. Then N_F = ⌈(M + r)/n⌉ − 1 copies of
  g_n = {1, n + 1} together with the generators of F give the run [M − n + 1, M − n + r], with top
  Σ_F b + N_F + M − n + r. This is the statement C(F) ≤ TGT ⟹ mintop ≤ T − 1 of Section 3.4.
- **(Σ)** For any F, Σ_F b + M ≤ Σ_F τ, because M ≤ Σ_F d. If |F| = K ≤ n − 1, then M + r ≤ (K + 1)r ≤ nr, so
  ⌈(M + r)/n⌉ ≤ r. Also τ_d ≤ r + 1 always.

**Theorem S.** If b_n = 1 for some n with 2 ≤ n ≤ (r + 3)/2, then some multiset F has C(F) ≤ TGT. [proved for r ≥ 63;
r = 16, …, 62 verified by computer]

Exactly one of the following four cases holds.

**Case N: some label d has g = gcd(d, n) ≥ 2.** n/g − 1 copies of d cover the subgroup gZ/n. The image of Q on Z/g is
connected, so g − 1 labels, one for each edge of a spanning tree there, have sub-multiset sums meeting every coset. (Orient
the tree edges away from a root v_0 and let W⁻ be the sum of the labels on edges oriented against their label; for each
vertex v, the forward edges on the path to v together with the against-edges off that path have sum ≡ v − v_0 + W⁻.)
Labels without edges may be used for the n/g − 1 copies; only presence in D is needed. So K = n/g + g − 2 ≤ n/2 copies,
and by (Σ), C ≤ K(r + 1) + ⌈(K + 1)r/n⌉ ≤ (n/2)(r + 1) + r.

**Case U: no case N, and there are labels α, β with β ≢ 0, ±α.** Then α is a unit; write β ≡ cα with c ∈ [2, n − 2] and
c′ = min(c, n − c) ∈ [2, n/2]. In α-coordinates, c′ − 1 copies of α and ⌈n/c′⌉ − 1 copies of β give
[0, c′ − 1] ± c′[0, J], an interval of c′(J + 1) ≥ n residues. K = c′ + ⌈n/c′⌉ − 2 ≤ c′ + n/c′ − 1 ≤ n/2 + 1 (convexity;
endpoints c′ = 2 and c′ = n/2). By (Σ), C ≤ (n/2 + 1)(r + 1) + r. Q is not used.

**Case S: every label is ≡ ±α for one unit α.** Write a ∈ [1, n − 1] for α mod n, l_+ := max l_d over d ≡ a (attained at
d_+), l_− := max l_d over d ≡ −a (attained at d_−). Every Q-edge is an edge {e, e + a} of the α-cycle; the label +a gives
the lower endpoints E_+ = [0, l_+ − 1], and a label ≡ −a gives E_− = [n − a, n − a + l_− − 1] (cyclically). For n ≥ 3 the
α-cycle is a simple n-cycle, so Q is connected if and only if |E_+ ∪ E_−| ≥ n − 1.

- **S1: l_+ ≥ n − 1 or l_− ≥ n − 1.** Take n − 1 copies of that representative d; τ_d ≤ r + 3 − n, and by (Σ)
  C ≤ (n − 1)(r + 3 − n) + r.
- **S2: l_+, l_− ≤ n − 2.** Then l_+, l_− ≥ 1 (else S1), so d_± exist. *Shape.* E_− is an arc of length ≤ n − 2, so it
  cannot wrap around E_+; it must contain [l_+, n − 1] except possibly one endpoint. With s = n − a this gives
  (l_+ ≥ n − a and l_− ≥ a − 1) or (l_+ ≥ n − a − 1 and l_− ≥ a). Replacing α by −α swaps the alternatives, so assume
  the second. *Cover.* i copies of d_+ and j copies of d_− with i + j = n − 1 give the residues a·[−j, i], i.e. all of
  them; the least representative of ka is k·d_+ for k ≥ 0 and |k|·d_− for k < 0. So M = max(i·d_+, j·d_−) and
  C = i·τ_+ + j·τ_− − min(i·d_+, j·d_−) + ⌈(M + r)/n⌉ (the saving is that M is the maximum, not the sum).
  *Hand bound.* Take i = n − a, j = a − 1. Then τ_+ ≤ r + 3 − n + a, τ_− ≤ r + 2 − a,
  min(i·d_+, j·d_−) ≥ (a − 1)(n − a) and ⌈·⌉ ≤ r. With u = n − a, v = a − 1 (u + v = n − 1):
  C ≤ u(r + 3 − u) + v(r + 1 − v) − uv + r = (n − 1)(r + 2 − n) + u(n + 1 − u) + r ≤ (n − 1)(r + 2 − n) + (n + 1)²/4 + r.

**Arithmetic.** Use T ≥ (r² + 4r − 2)/3. Each bound minus (n − r) is non-decreasing in n on [2, (r + 3)/2], so it suffices
to put n = (r + 3)/2:
- S2: (5r² + 42r + 5)/16 ≤ (r² + 4r − 2)/3 ⟺ r² − 62r − 47 ≥ 0 ⟺ r ≥ 63;
- U: (r² + 14r + 1)/4 ≤ (r² + 4r − 2)/3 ⟺ r ≥ 27 (case N is smaller);
- S1: (r² + 10r − 3)/4 ≤ (r² + 4r − 2)/3 ⟺ r ≥ 14.
So Theorem S holds for r ≥ 63. ∎

**16 ≤ r ≤ 62** [verified by computer]. For every n ∈ [2, (r + 3)/2] the exact case bounds were evaluated: case N (maximum
over the divisors g), case U (maximum over c), S1, and S2 (worst case over units a, both alternatives, all representatives
d_± ≡ ±a with d_± ≤ r, the least admissible l_±, bottoms at the maximum allowed by (P) and ≥ 1, exact minimum over i).
With the helper clause of (P) (t = 1 only if both helpers are labels, here ≡ 0, ±a) there is no failure for
r = 16, …, 62; the least slack over n and cases is 3, 5, 7, 2, 6, 5, 8 for r = 16, …, 22. Without the helper clause
exactly three S2 configurations fail: (r, n, a) = (16, 9, 4), (19, 11, 5), (21, 12, 5), with excess 1, 3, 1. In each, the
worst case needs d_+ = a with t = 1, but its helper l_+ + d_+ (= 8, 10, 11) is ≡ −1 or 6 modulo n, so it is not ≡ 0, ±a,
contradicting case S; hence t = 0 and the bound passes. The closed S2 form dominates the exact table for r ≤ 120, and the
closed forms pass for every r from 62 to 3000. So Theorem S holds for all r ≥ 16.

---------------------------------------------------------------------------------------------------------------

### B.5 Edge-label classification, S1′, Theorem S2L, Corollary L1

**1. Edge-label classification.** By the Prefix Lemma Q has the edges {y, y + d}, y < l_d, over the labels d; helpers
(labels with l_d = 0) add no Q-edge, and Q is connected using edge labels only. The case N argument of §B.4 needs one
non-unit label d (n/g − 1 copies of d and a spanning tree of the image of Q on Z/g); case U needs two unit labels α, β
with β ≢ 0, ±α. Neither needs d, α or β to carry edges. Let **S′** be the class of case-L profiles in which every edge
label is a unit ≡ ±a for one a. Every case-L profile is in S′ or satisfies the hypotheses of case N or case U. S′ splits
into S1′ (some edge label has l ≥ n − 1) and S2′ (otherwise). (Class counts on the complete minimal case-L lists, N / S1′ /
S2′ / U(c′ = 2) / U(c′ ≥ 3): 9887 / 6 / 16 / 4223 / 325 for r = 12 and 17099 / 6 / 23 / 19150 / 1021 for r = 13.)

**Theorem S2L.** Let r ≥ 8 and let P be in case L with n = d_1. Suppose every edge label is a unit ≡ ±a (mod n) for one
a. Then mintop ≤ T − 1. [proved for r ≥ 192 (S1′: r ≥ 9); r = 14, …, 195 by exact covers and r = 8, …, 25 by an exhaustive
cover-form minimum, verified by computer]

**S1′** [proved for r ≥ 9; r = 8 verified by computer]. Some edge label d has l_d ≥ n − 1. Then τ_d ≤ r + 2 − l_d ≤ m + 3
and d is a unit. n − 1 copies of d give M = (n − 1)d, Σb + M = (n − 1)τ_d ≤ (n − 1)(m + 3) and ⌈(M + r)/n⌉ ≤ m + 3. So
C ≤ n(r + 3 − n), which is ≤ T + n − r for n ≥ (r + 4)/2 if and only if r² − 8r − 8 ≥ 0, true for r ≥ 9.

**Lemma F2 (forced structure of S2′)** [proved; also verified by computer on all S2′ profiles, r = 8, …, 13]. In S2′ with
n > (r + 3)/2, after possibly replacing a by n − a:
- b_a = m + 3, with a top edge (t_a = 1, l_a = n − a − 1);
- n − a ∈ D with b_{n−a} ≤ m + 2;
- n − 1 ∈ D with b_{n−1} ≤ m + 2;
- n − 1 − a ∈ D with b_{n−1−a} ≤ m + 2 + a;
- 1 ≤ a ≤ n − 2.

*Proof.* The shape argument of §B.4 (case S2) uses only Q-edges, so it applies to edge labels; with the symmetry
a ↔ n − a it gives edge labels d_+ ≡ a and d_− ≡ −a with l_+ ≥ n − a − 1, l_− ≥ a, both ≤ n − 2.
- d_+ = a: τ_+ ≤ r + 2 − l_+ ≤ m + 3 + a, and b_+ ≥ 1 gives d_+ ≤ m + 2 + a < n + a.
- d_− = n − a: τ_− ≤ r + 2 − a, and b_− ≥ 1 gives d_− ≤ r + 1 − a < 2n − a. This also gives b_{n−a} ≤ m + 2.
- b_a = m + 3: a and n − a are coprime with sum n, so the absence of a BCP gives max(b_a, b_{n−a}) ≥ r + 3 − n = m + 3.
- The top edge: l_a = r + 1 + t − (m + 3) − a = n − 2 − a + t and l_a ≥ n − a − 1, so t_a = 1.
- Helpers: the Prefix Lemma gives the helpers r + 2 − b_a = n − 1 and r + 2 − τ_a = n − 1 − a; the pairs (m + 2, r + 1) and
  (m + 2 + a, r + 1) lie in P, which gives the two bottom bounds.
- l_+ = n − a − 1 ≥ 1, so a ≤ n − 2. ∎

So every S2′ profile with parameters (n, a) lies, bottom-wise, below
G(n, a) = {a: m + 3, n − a: m + 2, n − 1: m + 2, n − 1 − a: m + 2 + a, n: 1}, and since covers are monotone in the
bottoms, C(P) ≤ C(G(n, a)).

**Covers.** Use bottoms ≤ m + 3 for a and n − a, and ≤ m + 2 for n − 1. Put g = min(a, n − a) and s = n − 2g ≥ 1, so
2g ≡ −s.
- **(A) Split arc.** i copies of a and j = n − 1 − i copies of n − a, with i ∈ {⌊x⌋, ⌈x⌉}, x = (n − 1)(n − a)/n. Then
  M ≤ (n − 1)a(n − a)/n + g and C ≤ (n − 1)(m + 3) + a(n − a) + n/2 + 7/2, so
  T + n − r − C ≥ (3/4)(n − 2r/3)² + s²/4 + 4r/3 − 7n/2 − 7/6, which is ≥ 0 whenever s² ≥ 26r/3 + 14/3 (a conservative
  threshold).
- **(B) Strand cover, s ≥ 3.** I = 2U + 1 copies of g with U + 1 = ⌈(n − g)/s⌉, plus s − 1 copies of n − 1 (≡ −1). The even
  multiples 2ug ≡ −us and the odd ones g − us, each filled by −[0, s − 1], give the arcs −[0, L − 1] and g − [0, L − 1]
  with L = s(U + 1) ≥ n − g ≥ g, which together cover Z/n. M ≤ Ig + (s − 1)(n − 1) and
  C ≤ (r²/2 + 3.5r)/s + (s + 1)(r/2 + 1) + r/2 + (s − 1)(r − 1) + 5/2.
- **(B1) s = 1 (2g = n − 1).** 1 copy of g, ⌈(g − 1)/2⌉ copies of n − 1 and g copies of n − g. The arm +g, laddered by
  n − 1 = 2g, gives the residues kg, k ∈ [0, 2y + 1], at value kg; the arm −g gives k(g + 1), k ≤ g. M ≤ g(g + 1) and
  C ≤ 1.5gr − 2g² + 2.5g + r + 5.25 ≤ 9r²/32 + 1.94r + 6.03, which is ≤ T + n − r for r ≥ 25.
- **(B2) s = 2 (n even, g = n/2 − 1).** 2K + 1 copies each of g and n − g and one copy of n − 1, with K = ⌈(n/2 − 3)/4⌉. The
  even and odd strands, filled by {0, −1}, are the arcs [−2K − 1, 2K] and [g − 2K − 1, g + 2K + 2], which cover Z/n since
  4K ≥ n/2 − 3. C ≤ nr/2 − 3n²/8 + 3n/8 + 3r + 13.75 ≤ r²/6 + 3.25r + 14, which is ≤ T + n − r for r ≥ 19.

**Proof of S2L for r ≥ 192.** If s ≥ s_0 := (26r/3 + 14/3)^{1/2}, use (A); if s = 1, (B1); if s = 2, (B2). For
3 ≤ s < s_0 use (B), and let φ(s) be the target minus the bound in (B). φ is concave in s, so it suffices to check the
ends of [3, 3√r] ⊇ [3, s_0] (s_0 ≤ 3√r for r ≥ 14): φ(3) = r²/6 − 29r/6 − 19/6 ≥ 0 for r ≥ 30, and
φ(3√r) = x⁴/3 − (14/3)x³ + (5/6)x² − (7/6)x − 19/6 with x = √r, whose largest real root is 13.84, so it is ≥ 0 for
r ≥ 192. ∎

(The closed forms alone fail up to r = 90 and are used only for r ≥ 192.)

**Computer verification.** (i) The exact ceilings of (A) (best i near x), (B), (B1) (best j) and (B2), over every r,
n > (r + 3)/2 and unit a: no failure for 26 ≤ r ≤ 1200 (least slack 2 at r = 26, 27, 28, growing like r²/42). (ii) The
explicit multisets were built and the residue cover and the value of C verified for 15,303 triples (r, n, a) with
16 ≤ r ≤ 60. (iii) The exact cover value of G(n, a) for every n > (r + 3)/2 and every unit a ∈ [1, n − 2],
8 ≤ r ≤ 30: max − (T − 1) = 0, −1, −2, −4, −4, −4, −6, −8, −10, …, −39 (tight only at r = 8), which closes
8 ≤ r ≤ 25. With exact covers for every r ∈ [14, 195], S2L holds for all r ≥ 8.

**2. Corollary L1 (case L with d_1 ≤ 2r/3 − 2).** S′ profiles are settled by S1′ and S2L. For the other profiles the crude
bounds apply (K ≤ n/2 + 1 copies, each τ ≤ r + 1): C ≤ (n/2 + 1)(r + 1) + r/2 + 5, which is ≤ T + n − r if and only if
n ≤ 2r/3 − 5/3 − 15/(r − 1). So n ≤ 2r/3 − 2 suffices for r ≥ 46 [proved]. With the exact N/U case bounds every
n ∈ ((r + 3)/2, 2r/3 − 2] passes for 16 ≤ r ≤ 300 [verified by computer] (for r = 17, 18 the range is empty). With Theorem
S: **Lemma CX holds whenever d_1 ≤ 2r/3 − 2 (r ≥ 16), and whenever d_1 > (r + 3)/2 with all edge labels in one class
±a.**

---------------------------------------------------------------------------------------------------------------

### B.6 Lemma GP (cases N, U) and Lemma GP2

**Lemma GP.** Let r ≥ 16, H connected, b_n = 1, (r + 3)/2 < n ≤ r. Suppose either (N) some label d has
4 ≤ g = gcd(d, n) ≤ n/4, or (U) there are labels α (a unit modulo n) and γ ≡ ±c′α with 4 ≤ c′ ≤ n/4. Then
mintop ≤ T − 1, except possibly in the configurations listed below, all with r ≤ 25. [proved for r ≥ 31; r ∈ [16, 399]
verified by computer]

*Proof.* (N): n/g − 1 copies of d cover gZ/n, and a spanning tree of the image of Q on Z/g gives g − 1 labels.
(U): c′ − 1 copies of α and ⌈n/c′⌉ − 1 copies of γ. K := |F| is n/g + g − 2 or c′ + ⌈n/c′⌉ − 2; by convexity
K ≤ n/4 + 3. With τ ≤ r + 1 and d ≤ r, C ≤ K(r + 1) + ⌈(K + 1)r/n⌉; since n > r/2, C ≤ (n/4 + 3)(r + 1) + r/4 + 9. Minus
(T + n − r) this is increasing in n, and at n = r it is ≤ −r²/12 + 13r/6 + 38/3 ≤ 0 for r ≥ 31. The exact K for every
r ∈ [16, 399], every n and every c′ (and g | n) in [4, n/4] passes except at (r, n, c′) = (16, 16, 4), (17, 17, 4),
(18, 17..18, 4), (19, 17..19, 4), (21, 21, 4..5), (22, 21..22, 4..5), (25, 25, 4), (25, 25, 6). ∎

For case N the only exception with r ≥ 16 is (r, n, g) = (16, 16, 4), which lies in FIN; case N has no exception for
r ≥ 19. For n = 25 (g = 5) and n = 35 (g = 5, 7), r = n, …, n + 3, the case-N cover (n/g − 1)×d + (g − 1)×e (K = 8, 10)
closes with margin ≥ 24 when costed exactly (covers checked for every d, e ∈ [1, r]).

**Lemma GP2 (lattice box).** Let α be a unit label, γ another label, and Λ = {(i, j) : iα + jγ ≡ 0 (mod n)} (index n). If
Λ has no non-zero vector with i² + j² < 64, then mintop ≤ T − 1. [proved for r ≥ 273]

*Proof.* Take a Gauss-reduced basis u, v of Λ. The integer points of the half-open parallelogram [0, 1)u + [0, 1)v form a
complete residue system of Z²/Λ ≅ Z/n, and they fit in a box with I = |u_1| + |v_1| − 1 and J = |u_2| + |v_2| − 1. So I
copies of α and J copies of γ (an integer translate does not matter) cover Z/n, with K = |u|_1 + |v|_1 − 2. For a reduced
basis |u|_2·|v|_2 ≤ 2n/√3 and 8 ≤ |u|_2 ≤ |v|_2, hence
K ≤ √2(8 + 2n/(8√3)) − 2 = 9.3137… + 0.204124…·n ≤ 9.314 + 0.20413n.
This is ≤ n/4 + 3 once n ≥ 138, which r ≥ 273 forces (n ≥ 139). Finish as in Lemma GP. ∎

(Checked by computer on 12,430 random triples (n ≤ 400, α, γ): the box covers Z/n every time, and the K bound holds
whenever the shortest vector has length ≥ 8.)

**Structured remainder** [proved, as the contrapositive of GP2 and GP(N)]. For r ≥ 273, case L is open only when every
label d has gcd(d, n) ∈ {1, 2, 3, n/3, n/2}, and every pair of labels α (unit), γ satisfies a relation qγ ≡ sα (mod n)
with 0 < q² + s² < 64.

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------


### B.7 Lemma V′, the Cut inequality, Proposition R, Theorem A

**1. Two constraints.**

**Lemma V′ (window lemma).** Let λ = max over labels of l_d. For every z with max(λ, m + 1) ≤ z ≤ n − 1 there is a label
d < n with d ≤ z < d + l_d. Consequently b_d ≤ r + 1 − z and l_d ≥ z − d + 1. In particular (z = n − 1) some label a < n
has b_a ≤ m + 2 and l_a ≥ n − a. If λ ≥ n, a label with l_d ≥ n has d < n, and then b_d ≤ m + 1. [proved; also verified by
computer on all case-L profiles, r = 8, …, 13]

*Proof.* Q is connected on n ≥ 2 vertices, so z has a Q-edge. Since z ≥ λ, z is not a base point, so z ≡ y + d (mod n) for
a label d and some y < l_d. If d < n and z < d, then y = z − d + n < l_d ≤ r + 2 − b_d − d forces z < m + 2 − b_d ≤ m + 1,
which is excluded. If d = ρ + n > n, then l_d ≤ r + 2 − b_d − d ≤ m + 1 − ρ, so z = y + ρ < m + 1 (or z = y + ρ − n < 0),
also excluded. Hence d < n, d ≤ z and z − d < l_d, and τ_d ≤ r + 2 − l_d gives b_d ≤ r + 1 − z. A label with l_d ≥ n
cannot be a lift (lifts have l ≤ m + 1 − ρ), so d < n and τ_d ≤ r + 2 − n gives b_d ≤ m + 1. ∎

**Cut inequality.** Let θ be a unit. For an edge-label residue class ρ let j(ρ) be the representative of ρθ⁻¹ in
(−n/2, n/2], and let l_ρ be the largest l in the class. Then Σ_ρ |j(ρ)|·l_ρ ≥ n − 1. [proved; also verified by computer
on all case-L profiles, r = 8, …, 13, all units θ]

*Proof.* In the coordinate z = θ⁻¹y an edge of class ρ is {z, z + j}; along its short arc it crosses |j| of the n
boundaries between consecutive points of the cycle. If two boundaries were uncrossed, the two arcs between them would not
be joined by any edge. Labels in one residue class have nested base sets [0, l). ∎

The Cut alone is too weak for the core: four classes ±θ, ±2θ with l = n/6 and τ = 5r/6 satisfy it, and the best
θ-coordinate cover then costs 25r²/72 > r²/3. Lemma V′ excludes that configuration.

**2. Rate dichotomy.** Scale so that α = 1 and γ = c (a unit). A two-label cover is x copies of α and y copies of γ with
{i + kc : i ≤ x, k ≤ y} = Z/n; K = x + y. *Core-related:* for n odd, c ∈ {±1, ±2, ±2⁻¹}; for n even, c ∈ {±1, ±1 + n/2}.

**Proposition R.** For units α, γ with a short relation qγ ≡ sα (mod n), q² + s² < 64:
- if the pair is not core-related, min K ≤ (n + 5)/3 (equality at c = 3 and c = 3/2; the worst is c = 3,
  K = ⌈n/3⌉ + 1);
- if it is core-related, min K ≥ n/2.
[non-core part proved for all n; verified by computer for every n ∈ [5, 12000]]

*Proof of the non-core part.*
- *Coprime relations with s* := max(|q|, |s|) ≥ 3, gcd(q, s) = 1.* q and s are units modulo n (α and γ are), so α = qθ and
  γ = sθ with θ = q⁻¹α. Then s* − 1 copies of α and y = ⌈(n − 1 + (s* − 1)|q|)/s*⌉ copies of γ give θ times an interval of
  length ≥ n (per class modulo s*, the progressions overlap on an interval of length ys* − (s* − 1)|q| + 1). So
  K ≤ n/s* + s* + (s* − 1)|q|/s*. This is the c′ = 3 count for |q| = 1, and it is ≤ (n + 5)/3 for s* ≥ 4 and n ≥ 55.
- *(q, s) = (1, 3)*: the exact count, K = ⌈n/3⌉ + 1.
- *(q, s) = (2, 3)*: an explicit cover. In θ-coordinates α = 2, γ = 3, and 6 ∤ n. If n ≡ 1 (mod 3): x = 2,
  y = (n − 1)/3; the union covers [2, 3y + 2] ∪ {0} with 3y + 2 = n + 1, and K = (n + 5)/3. If n ≡ 2 (mod 3): x = 3,
  y = (n − 5)/3; the union covers [2, 3y + 4] = [2, n − 1] together with 0 and 3y + 6 ≡ 1, and K = (n + 4)/3.
  (Checked by computer for n ≤ 3000.)
- *Coset relations* (shortest relation vector not primitive). For odd n the only coset relations with q² + s² < 64 have
  g = gcd(q, s) ∈ {3, 5} dividing n: (3, 3), (3, 6), (6, 3), (5, 5); equivalently c ≡ e (mod N), N = n/g,
  e ∈ {±1, ±2, ±1/2}, c ≢ e (mod n). *Lane argument.* Write c = e + j′N with g ∤ j′ (g prime). Then
  i + kc = (i + ke) + (kj′ mod g)N, so lane λ = k mod g contributes the values ∪_{k ≡ λ} [ke, ke + x] at offset λj′N.
  For g = 3, e = ±1: take K = N + 1 and 2 ≤ y ≤ N − 1 in the right class modulo 3 (for j′ = 1, y ≡ 1), x = K − y ≥ 2; every
  value in [2, N − 1] has a k-range of length ≥ 3, so it meets all three lanes, and the six boundary residues 0, 1, N,
  N + 1, 2N, 2N + 1 are met by the choice of y modulo 3. So K = n/3 + 1 ≤ (n + 5)/3. For e = ±2 the lanes are unions of
  intervals of step 2g, which overlap once x ≥ 2g − 1, so x + 2y ≥ N + O(1) suffices and K ≈ n/6. For g = 5, e = ±1,
  K = N + O(1) = n/5 + O(1). For e = ±1/2 exchange α and γ: K(c) = K(1/c) and 1/c ≡ ±2 (mod N). For even n the (3, 3)
  coset is treated by the same lane argument in §B.8 ("parity of n is never used"); the other even coset and gcd-2
  relations are covered by Proposition U (§B.8) for r ≥ 168 and by the relation tables (Section 5.3) below. ∎

*Computer verification.* Exact min K (by deleting points from a cyclic list and tracking the largest gap; agrees with
brute force for n ≤ 21) for every n ∈ [5, 12000] and every unit c with a short relation: 0 violations of K ≤ (n + 5)/3 for
non-core pairs (193,394 pairs), 0 violations of K ≥ n/2 for core pairs (27,939 pairs); n = 19 (r = 34, n = (r + 4)/2) is
included. For every odd n ∈ [15, 60000] with 3 | n or 5 | n and every non-core coset c (195,142 pairs) a cover with
K = ⌊(n + 5)/3⌋ and one side ≤ 5 exists.

*Core lower bound* (only the non-core direction is used): for c = ±2 the set lies in an integer interval of length
x + 2y + 1; for c = 1 + n/2 each sum i + k gives at most 2 residues and the sums 0 and K give 1, so 2K ≥ n.

**3. Theorem A (rate-3 patterns).**

**Theorem A.** Let P be in case L (any n ≥ (r + 4)/2). Then C(F) ≤ T + n − r for some F in each of the situations
- (i) some unit pair is short-related and not core-related, and m ≥ 4;
- (ii) some label has gcd(d, n) ∈ {3, n/3}, and m ≥ 2.
[(i) proved for r ≥ 34 given Proposition R; (ii) proved for r ≥ 24, and in exact form for every r ≥ 14 verified by
computer]

*Proof.* Crude count as in §B.4: K copies of labels ≤ r with τ ≤ r + 1 give C ≤ K(r + 1) + ⌈(K + 1)r/n⌉.
(i) K ≤ (n + 5)/3 and n ≥ r/2 give ⌈·⌉ ≤ r/3 + 19/3, so 3C ≤ r² + 7r − mr − m + 24, while 3(T + n − r) ≥ r² + 4r − 2 − 3m.
The difference is ≥ 0 if and only if m(r − 2) ≥ 3r + 26, i.e. m ≥ 3 + 32/(r − 2); for r ≥ 34 this is m ≥ 4.
(ii) Case N of §B.4: n/3 − 1 copies of d and 2 spanning-tree labels of the image of Q on Z/3; for g = n/3, 2 copies of d
and n/3 − 1 tree labels. So K = n/3 + 1, and the same computation needs m(r − 2) ≥ r + 20: m ≥ 2 for r ≥ 24. ∎

*Exact forms* [verified by computer, r ≤ 3000]: for r ≥ 34 the failing m is ≤ 3 for (i) and ≤ 1 for (ii); the exact form
of (i) fails for r ≤ 33 only at r = 14, 17, 20, and the exact form of (ii) holds for every r ≥ 14 with m ≥ 2. Coprime
relations with s* ≥ 4 pass for every m once r ≥ 62 (hand form r ≥ 100).

**Corollary (reduction R).** Let r ≥ 273 and assume case L, so that GP and GP2 apply to every pair of labels (a unit with
any label). Then the target holds, except possibly when
- (Core) all unit labels are pairwise core-related and every non-unit label has gcd 2 or n/2, or
- (Thin) m ≤ 3 (or m ≤ 1 for gcd 3).
[proved]

*Proof.* GP(N) removes labels with gcd in [4, n/4]. For odd n the only divisor of n above n/4 is n/3 (n/2 is not an
integer), so the non-unit gcds left are 3 and n/3, removed by A(ii) when m ≥ 2. A unit pair with no short relation is
closed by GP2 (needs n ≥ 139, which holds since n ≥ (r + 4)/2). A short-related non-core unit pair is closed by A(i)
(m ≥ 4, r ≥ 34). GP, GP2 and A use only "label in D, τ ≤ r + 1", so they apply to helpers (l = 0) and to lifts as well:
the reduction constrains every label, helpers included. In the core, if a label u is core-related to an edge label ≡ ±θ
and to one ≡ ±2θ, then u/θ ∈ S ∩ 2S with S = {±1, ±2, ±1/2}, which is {±1, ±2} unless n | 3, 5, 7 or 9; so u ≡ ±θ or
±2θ for n ≥ 11. ∎

---------------------------------------------------------------------------------------------------------------

### B.8 Basis Lemma and Proposition U (the reduction R for r ≥ 168)

*Setting* (as for the two-label count PX, Section 6.1(G)): α a unit label, γ ≡ cα (mod n) any other label (unit or not,
edge label, helper or lift; only τ ≤ r + 1 is used). Λ_c := {(i, j) ∈ Z² : i + jc ≡ 0 (mod n)} has index n in Z².
K(n, c) := min x + y with {i + jc : 0 ≤ i ≤ x, 0 ≤ j ≤ y} = Z/n. The crude count C(K) = K(r + 1) + ⌈(K + 1)r/n⌉ ≤ TGT
closes the profile.

**Lemma P (parallelogram).** For any basis u, v of Λ_c, K(n, c) ≤ |u|_1 + |v|_1 − 2. [proved]
*Proof.* The integer points of {su + tv : s, t ∈ [0, 1)} are n points, one in each class of Z²/Λ_c, so their values
i + jc are all of Z/n. Their i-coordinates lie in an integer interval with at most |u_1| + |v_1| values (if u_1, v_1 have
the same sign, i ∈ [0, |u_1| + |v_1|); otherwise i lies in an open interval), and likewise for j; translating the box to
[0, x] × [0, y] shifts all values by one constant. ∎

**Lemma BL (basis lemma).** If u = (a, b) ∈ Λ_c is primitive in Λ_c, then
K(n, c) ≤ n/max(|a|, |b|) + (3/2)(|a| + |b|) − 2. [proved]
*Proof.* A primitive vector of a rank-2 lattice extends to a basis u, v with |det(u, v)| = n; the vectors w ∈ Λ_c with
det(u, w) = ±n are exactly v + Zu. On the real line {w : a·w_2 − b·w_1 = n}, min |w|_1 = n/max(|a|, |b|) (ℓ¹/ℓ^∞ duality);
f(t) = |v + tu|_1 is convex with slopes in [−|u|_1, |u|_1], so the integer t nearest to the real minimiser gives
|v|_1 ≤ n/max(|a|, |b|) + |u|_1/2. Apply Lemma P. ∎

**Lemma G.** If Λ_c has no non-zero vector of Euclidean norm < 8, then
K ≤ √2·(8 + n/(4√3)) − 2 = 9.3137… + 0.204124…·n ≤ 9.314 + 0.20413n. [proved]
*Proof.* For a Gauss-reduced basis |u| ≤ |v| with angle φ, sin φ ≥ √3/2 and |u||v| sin φ = n, so |v| ≤ 2n/(√3|u|) and
8 ≤ |u| ≤ (2n/√3)^{1/2}. Then |u|_1 + |v|_1 ≤ √2(|u| + |v|) ≤ √2(t + 2n/(√3t)), convex in t, maximal at t = 8 (at the upper
end 2√X ≤ 8 + X/8 with X = 2n/√3). (For n < 56 the hypothesis is vacuous.) ∎

**Proposition U (classification of c).** Exactly one of the following holds.
- (S) Λ_c contains (−s, q) ≠ 0 with |s|, |q| ≤ 3, i.e. qc ≡ s with q ∈ {1, 2, 3} (q = 0 is impossible for n ≥ 4);
- (B) otherwise, and then K(n, c) ≤ n/4 + 14.5.
[proved]

*Proof of (B).* Let u be a shortest non-zero vector; it is primitive. If |u|_2 < 8, then |u|_∞ ≥ 4 (no (S)), and Lemma BL
gives n/4 + 10 (|u|_∞ = 4, |u|_1 ≤ 8) or n/M + 14.5 with M ≥ 5 (|u|_1 ≤ 11 when |u|_2 < 8; (6, 5) is the worst).
Otherwise Lemma G gives 9.32 + 0.2042n. All are ≤ n/4 + 14.5. ∎

*The list (S)* (all qc ≡ s, q ≤ 3, |s| ≤ 3; n ≥ 12):
- q = 1: c ≡ ±1, ±2, ±3;
- q = 2: c ≡ N := n/2 (Lemma H); c ≡ ±1 + N (twist, or gcd-2 core); for n odd ±1/2 (core) and ±3/2;
- q = 3: c ≡ n/3, 2n/3 (gcd n/3); for 3 ∤ n, ±1/3 and ±2/3; for 3 | n, c ≡ ±1 + jn/3, j ∈ {1, 2} (the (3, 3) coset;
  unit or gcd 3).
So (S) = core ∪ {N, n/3, 2n/3} ∪ {±3, ±1/3, ±3/2, ±2/3} ∪ (3, 3)-cosets, which is exactly the list of surviving types of
the relation tables (Section 5.3). Every other relation type (all (3, 6), (6, 3), (5, 5), (2, 4), (4, 2), (2, 6), …
cosets, every gcd-2 relation other than ±2, ±(1 + N), ±2/3, for all n) is in (B).

*Pairs without a unit.* Proposition U needs a unit α. For the pair of a gcd-2 label e and a gcd-3 label h (n even,
3 | n), gcd(e, h, n) = 1, so Λ(e, h) = {(i, j) : ie + jh ≡ 0} has index n and Lemmas P, BL, G apply verbatim. A vector
(i, j) with |i|, |j| ≤ 3 needs j even (h odd) and 3 | i (3 ∤ e), so it is ±(3, ±2); then 3e ≡ 2εh, and θ := εh − e is a
unit (odd, prime to 3, and any prime dividing θ divides e and h) with 2θ ≡ e and 3θ ≡ εh. So (e, h) is either the
{2θ, 3θ} shape or K ≤ n/4 + 14.5, which closes for r ≥ 168. (Checked by computer for every n = 6k in [24, 150]: short
vectors exist exactly for the shape, and otherwise the exact K is ≤ n/4 + 14.5.)

**Count for (B).** With K ≤ n/4 + 14.5, n ≤ r, r/n < 2 and n = r − m,
C ≤ (r − m)(r + 1)/4 + 14.5(r + 1) + r/4 + 32 and TGT ≥ (r² + 4r − 2)/3 − m, so
TGT − C ≥ r²/12 − 13.67r − 47.2 + m((r + 1)/4 − 1) ≥ 0 for every r ≥ 168 and every m. (At r = 168 the value is +8.8; at
r = 167 it is −5.4.)

**(3, 3) coset at every parity: lane cover.** Let n = 3k and c = 1 + j′k, j′ ∈ {1, 2}; since K(n, −c) = K(n, c) this
covers c ≡ ±1 + jk. We have i + tc = (i + t) + (tj′ mod 3)k. Take K = k + 1, y ∈ [2, k − 1] with y ≡ 1 (j′ = 1) or y ≡ 0
(j′ = 2) modulo 3, and x = k + 1 − y ≥ 2 (this needs k ≥ 5 for j′ = 1; k ≥ 5 holds since n ≥ 15). For a residue w + μk
with w ∈ [2, k − 1], the t-range [max(0, w − x), min(y, w)] has length ≥ 3, so all three lanes μ are hit. For w ∈ {0, 1}
(six residues): t = 0 gives μ = 0; t ∈ {0, 1} at w = 1 gives μ ∈ {0, j′}; i + t = k (t ∈ {y − 1, y}) and i + t = k + 1
(t = y) give μ ≡ (tj′ mod 3) + 1; with the stated class of y all three μ occur for w = 0 and w = 1. The parity of n is
never used, so the lane argument of §B.7 holds verbatim for even n. K = n/3 + 1. Count: for m = 2, TGT − C = k − 4; for
m = 3, 2k − 4 (exact, k ≥ 4); for m ≥ 4, K ≤ (n + 5)/3 and Theorem A(i)'s count applies (r ≥ 34). So the (3, 3) coset
survives only at m ≤ 1, where TGT − C = −5 (m = 1): a genuine thin type.

**Consequence.** For every r ≥ 168 and both parities, the reduction R and the relation list of the thin strip
(Section 5.3) hold by hand: every pair (unit α, γ) is core, N (Lemma H), of gcd n/3 or ±3 with 3 | n (A(ii) for m ≥ 2), a
rate-3 type (Proposition R (1, 3)/(2, 3) covers for m ≥ 4; thin strip for m ≤ 3), a (3, 3) coset (lane cover; thin strip
only for m ≤ 1), or closes by (B). The two-label count PX is then needed only for r ∈ [19, 167]. For non-(S) pairs at
m ≤ 3 (in particular m ≤ 1), where PX as stated in Section 6.1(G) does not apply, the closure for r ≤ 1200 is given by the
relation tables of Section 5.3; it is also confirmed by an exact count: every non-(S) unit pair closes at every m ≤ 3 for
26 ≤ r ≤ 167 (the only failures are at r = 19, 21, 22, 24, 25, handled by cell C1).

*Computer verification.* Two separately written programs: for every n ∈ [7, 20000] and every c, not-(S) implies the box
bound ≤ n/4 + 14.5, and every (S)-relation is in the enumerated list; the (3, 3) lane cover covers Z/n for every
n = 3k ∈ [15, 20000]. Independently, for every n ∈ [12, 4000] and every c: the list (S) is complete, not-(S) implies exact
K ≤ n/4 + 14.5, the BL bound is ≥ the exact K for every primitive u with |u|_2 < 8, and the count closes for r ≥ 168; the
lane cover was also checked for every k ∈ [5, 1000].

---------------------------------------------------------------------------------------------------------------

### B.9 Lemma E, Lemma E2, Lemma PC, the Pair Cover Lemma, Theorem G*

**1. Even n: one gcd-2 class.**

**Lemma E.** Case L, n = d_1 even, r ≥ 20. If two labels e_1, e_2 have gcd(e_i, n) = 2 and e_2 ≢ ±e_1 (mod n), the target
holds. (For r = 19 the configuration is closed by its own construction, verified by computer.) [proved]

*Proof.* N := n/2; u_i := e_i/2 are units of Z/N and c := u_2/u_1 ≢ 0, ±1 (mod N). Case U inside Z/N: c′ − 1 copies of e_1
and ⌈N/c′⌉ − 1 copies of e_2 (c′ = min(c, N − c) ∈ [2, N/2]) have sums covering 2Z/n. D has gcd 1 (H connected) and n is
even, so some odd label o exists; one copy of o covers the odd coset. K ≤ c′ + N/c′ ≤ n/4 + 2 copies, each τ ≤ r + 1,
M ≤ Kr, so C ≤ (n/4 + 2)(r + 1) + r/4 + 7 (using n > r/2). Then C − n ≤ r²/4 + 1.5r + 9 and
T + n − r − n ≥ r²/3 + r/3 − 2/3; the difference is ≥ 0 if and only if r² − 14r − 116 ≥ 0, i.e. r ≥ 20. ∎

**Lemma E2.** Let n = 2N be even, θ a unit, e ≡ jθ with gcd(j, n) = 2, j ≢ ±2, and (for N odd) j ≢ ±(N − 1). Then
K(n, j) ≤ (n + 5)/3, and with Theorem A(i)'s count (m ≥ 4, r ≥ 34) the target holds. [proved for every even n ≥ 28;
n ∈ {20, 22, 24, 26} verified by computer]

*Proof.* Write j = 2u; gcd(j, n) = 2 means u is a unit modulo N. The points kj (mod 2N) are 2·(ku mod N). If
S_y := {ku mod N : 0 ≤ k ≤ y} has largest cyclic gap G in Z/N, the even points of {kj} have gaps 2G in Z/2N, so the least x
with {i + kj : i ≤ x, k ≤ y} = Z/2N is x = 2G − 1, and K = min_y (y + 2G(y) − 1). K(u) = K(−u), so let a ∈ [1, N/2] be the
representative of ±u. The exclusions are: j ≡ ±2 ⟺ a = 1; j ≡ ±(N − 1) (N odd) ⟺ a = (N − 1)/2, the only a with
d := N − 2a = 1.
- *Case 1, 2 ≤ a ≤ N/3.* Take y = ⌈N/a⌉ − 1: the points 0, a, …, ya with ya < N ≤ (y + 1)a give G ≤ a and
  K ≤ ⌈N/a⌉ + 2a − 2. For a ≤ (N − 3)/3, K < N/a + 2a − 1 =: g(a), convex, with g(2) = N/2 + 3 and
  g((N − 3)/3) = 3N/(N − 3) + (2N − 9)/3, both ≤ (2N + 5)/3 for N ≥ 9. For a = (N − 2)/3, ⌈N/a⌉ = 4 (N > 8) and
  K ≤ (2N + 2)/3; for a = (N − 1)/3, K ≤ (2N + 4)/3; a = N/3 is not a unit.
- *Case 2, N/3 < a < N/2*, so 2 ≤ d = N − 2a < N/3 and 2a ≡ −d (mod N). The points are k = 2t ↦ −td and k = 2t + 1 ↦ a − td.
  With y = 2T′, T′ := ⌈a/d⌉: the first progression (t ≤ T′) fills [N − T′d, N] with spacing d, the second (t ≤ T′ − 1)
  fills [a − (T′ − 1)d, a] with spacing d; a − (T′ − 1)d ≤ d and (N − T′d) − a ≤ d (as N − a = a + d), so G ≤ d and
  K ≤ 2⌈a/d⌉ + 2d − 1. If N/5 ≤ d: (N − d)/(2d) = a/d ≤ 2 and K ≤ 2d + 3 ≤ (2N + 5)/3 if and only if d ≤ (N − 2)/3; the value
  d = (N − 1)/3 would need N − d = (2N + 1)/3 even, which is impossible. If d < N/5: K < N/d + 2d (convex), with values
  N/2 + 4 and 2N/5 + 5 at d = 2 and d = N/5, both ≤ (2N + 5)/3 for N ≥ 14. ∎

*Computer verification.* Exact K for every even n ∈ [20, 3000] and every unit u (684,154 pairs): E2 holds for all
non-excluded u; the hand bound is ≥ the exact K always and ≤ (n + 5)/3 for every N ≥ 14; every excluded u fails
(n ≥ 30), so the exclusion list is exact. E2 is used only for n ≥ (r + 4)/2 with r ≥ 34, i.e. n ≥ 19.

*Consequence.* After Lemmas E, E2 and the core hypothesis, the even core has the classes: for 4 | n, units ±θ, ±(θ + n/2),
gcd 2: ±2θ, and n/2; for n ≡ 2 (mod 4), units ±θ, one gcd-2 class among ±2θ, ±(θ + n/2), and n/2. The odd core has the
classes ±θ, ±2θ (all units).

**2. Lemma PC (positional form of the Cut).**

**Lemma PC.** Let n ≥ 5, θ a unit, and every label ≡ ±θ or ±2θ (any parity of n). Give each label d with l_d ≥ 1 its gap
arcs in φ-coordinates: for d ≡ θ, [0, l_d); for d ≡ −θ, [−θ, −θ + l_d); for d ≡ 2θ, [0, l_d) and [θ, θ + l_d); for d ≡ −2θ,
[−2θ, −2θ + l_d) and [−θ, −θ + l_d). If Q is connected, the union of all gap arcs misses at most one point of Z/n.
[proved; also verified by computer]

*Proof.* Positions k ∈ Z/n correspond to the points kθ, and k ↦ k + 1 is a Hamiltonian cycle. The gap g_k between k and
k + 1 is labelled by the point kθ. A Q-edge {y, y + jθ} (y < l_d, j ∈ {±1, ±2}) joins positions at cyclic distance
|j| ≤ 2 < n/2, and its short way crosses exactly the gaps listed. If two gaps were uncrossed, the two arcs of the cycle
between them would have no edge between them. ∎

Lemma PC holds for any assignment of j_d with d ≡ j_d·θ, only θ being a unit; this covers |j| ≤ 3 and |j| ≤ 6 as used in
the thin strip, and lifts (§C.13). Counting gives the Cut inequality; PC also sees the overlaps of the arcs. (Checked by
computer on every odd-core profile at r = 16, 17 (1542 (profile, θ) pairs) and 900 random minimal odd-core profiles at
r = 24, 30, 40 (1774 pairs): 0 failures; shortening the longest arc by 1 produces failures in 828 and 1030 of these, so
PC is often tight.) *Normal form* (odd n): the gap arcs are [0, max(l_A, l_B)), [A, A + l_B), [n − A, n − A + max(l_{A′},
l_{B′})), [n − 2A, n − 2A + l_{B′}). PC is a necessary condition for connectivity; it is not sufficient.

**3. Pair Cover Lemma and Theorem G*.**

**Pair Cover Lemma (PCL).** Let θ be a unit, p ≡ jθ, q ≡ −j′θ (j, j′ ∈ {1, 2}), and kn := jq + j′p with k ≥ 1 an integer.
Put V := (n − 1)pq/(kn), x := ⌈V/p⌉, y := ⌈V/q⌉. If j = j′ = 2, add one fill f ≡ ±θ. Then [proved; also verified by
computer]
- the residues (θ-coordinates) {ji − j′i′} contain an interval of ≥ n integers: [−y, x] for (1, 1); [−y, 2x] for (2, 1)
  (i′ fills the parity, y ≥ 1); [−2y, x] for (1, 2); [−2y, 2x + 1] for (2, 2) with f; the lengths are
  ≥ Vkn/(pq) + 1 = n;
- M ≤ V + p + q (+ f): use i′ = 0 (or i′ ≤ 1) on the + side and i = 0 (or i ≤ 1) on the − side;
- so C(F) ≤ Φ/k + τ_p + τ_q [+ τ_f] + ⌈(M + r)/n⌉, with Φ := pq + b_p·q + b_q·p.

**Theorem G*.** Case L (any parity of n), n > max((r + 3)/2, 2r/3 − 2). Let u be a unit label and v a label with
v ≡ −2u (mod n), u, v < n, 2u + v = kn (k = 1: u < n/2, v = n − 2u; k = 2: u > n/2, v = 2(n − u)). If b_u, b_v ≤ m + w,
the target holds for r ≥ r_0(w): [proved; also verified by computer]
- k = 2: C ≤ n²/4 + 3(m + w)n/4 + 2(m + w) + 7n/4 + 4.5; r_0 = 40, 51, 62, 84, 107 for w = 2, 3, 4, 6, 8 (leading term
  (r − m)(r + 2m)/4 ≤ 9r²/32, margin 5r²/96);
- k = 1: C ≤ max over A of [A(n − 2A)] + (m + w)(n − A) + 2(m + w) + 9n/8 + 4, the maximum being taken over the whole
  bracket; r_0 = 23, 29, 35, 47 for w = 2, 3, 4, 6.
(The closed forms were compared with T + n − r for r ≤ 4000, and the explicit multisets built and evaluated exactly for
all r = 20, …, 90, all n, all units A, w ∈ {2, 4}: 30378 + 45418 cases, exact C below the closed bound by ≥ 27.75 and
18.5.)

**Lemma GS (generic shape forces G*).** Odd core, normal form θ = A < n/2, and n > 2r/3 − 2 (the hypothesis of G*).
Suppose in the PC union the point A′ − 1 (or A′ − 2 if A′ − 1 is the missed point) is covered by the arc [A, A + l_B), and
the point n − 1 (or n − 2) by the arc [A′, A′ + l_{A′}). Then l_B ≥ n − 2A − 2 and l_{A′} ≥ A − 2; these come from the
representatives < n (a representative ≥ n has l ≤ m + 1 − ρ, too short), so b_B ≤ m + 4 and b_{A′} ≤ m + 4 by the prefix
bound, and Theorem G* (k = 2, w = 4) gives the target for r ≥ 62. [proved]

---------------------------------------------------------------------------------------------------------------

### B.10 The two-sheet picture, the Fixer Lemma, Lemma H, Theorem TW

**1. Two-sheet picture.** Let n be even, N = n/2, θ a unit. Position coordinates: the residue kθ corresponds to k ∈ Z/n.
Since θ is odd, Nθ ≡ N, so the classes are steps: ±θ = ±1, ±(θ + N) = ±(1 + N), ±2θ = ±2, N = N. Write a residue as
R(t, ε) = tθ + εN with an integer position t and a bit ε ∈ {0, 1}; then R(t + N, ε) = R(t, ε + 1). The *twist* of a label
of class ±θ̄ (mod N) is its bit (0 for ±θ, 1 for ±(θ + N)). Reduction modulo N sends Q to the graph Q̄ on Z/N with edges
{ȳ, ȳ + d̄}, base points y < l_d; Q connected implies Q̄ connected, and the label N gives loops in Q̄. A family of
sub-multiset sums whose image covers Z/N covers Z/n as soon as every class modulo N is hit with both bits: covering Z/N
needs about half the copies, and one extra "fixer" copy restores Z/n.

**Fixer Lemma.** Let F be i copies of an arm p ≡ +θ̄ (mod N) and j copies of an arm q ≡ −θ̄, with twists e_p, e_q. The sums
are R(i′ − k′, e_p·i′ + e_q·k′), 0 ≤ i′ ≤ i, 0 ≤ k′ ≤ j. [proved; also verified by computer for every even n ≤ 60]
- (N-label) If i + j ≥ N − 1, F plus one copy of N covers Z/n.
- (same twist e) If i + j ≥ N, F plus one copy of any label f ≡ ±θ̄ with twist 1 − e covers Z/n. *Proof.* All sums have
  bit e·t at position t (e(−k) ≡ ek). The copy of f adds the points (t′, et′ + 1) for t′ ∈ [−j + s, i + s], s = ±1 (since
  −es − e ≡ 0). The intersection of the two position intervals has i + j ≥ N points, a full residue system modulo N, and
  on it the two bits differ. ∎
- (different twists) If i + j ≥ N + 1 and i, j ≥ 1, F alone covers Z/n: at position t the bit is e_p·t + k′, and every
  t ∈ [−j + 1, i − 1] (N points or more) has two consecutive values of k′. ∎
- (doubling interval) If a family covers an integer interval of N + 1 positions, all with bit 0, then one copy of a label
  at step ±1 with bit 1, or one copy of N, covers the rest (same intersection argument).
(One copy fewer — N − 1 arms with a ±1 fixer, or ⌊N/2⌋ − 1 doublers — fails in 56 cases with n ≤ 60.)

**2. Lemma H.**

**Lemma H.** Let P be in case L, n = d_1 even, N = n/2 ∈ D. Then C(F) ≤ T + n − r for some F, for every r ≥ 16. [proved
for r ≥ 48; r = 16, …, 160 verified by computer]

*Proof.* Let L := D ∖ {n, N, 3N}. No label of L is ≡ 0 (mod N): d ≡ 0 (mod N) and d ≤ r < 2n force d ∈ {N, n, 3N}. (Labels
3N, when 3N ≤ r, give loops in Q̄ and are dropped; profiles with 3N ∈ D, N ∉ D are treated by Lemma H′, §B.11.) Run the case
split of Theorem S on Z/N (Q̄ is connected) and add one copy of N (Fixer Lemma, first item). Since n ≥ (r + 4)/2 and n ≤ r,
N ∈ [(r + 4)/4, r/2].
- **N̄**: some d ∈ L with g = gcd(d̄, N) ∈ [2, N/2]: N/g − 1 copies of d and g − 1 tree labels of the image of Q̄ on Z/g,
  K ≤ N/2 copies, plus N.
- **Ū**: two units modulo N with β̄ ≢ ±ᾱ: c′ − 1 copies of α and ⌈N/c′⌉ − 1 of β, K ≤ N/2 + 1, plus N. Crude count (each
  τ ≤ r + 1, M ≤ Σd): C ≤ (r/4 + 2)(r + 1) + r/2 + 7 ≤ T + n − r if and only if r² − 23r − 92 ≥ 0, i.e. r ≥ 27.
- **S̄**: every label of L is ≡ ±ā (mod N), ā a unit. Every Q̄-edge is an ā-cycle edge; arcs E_± as in Theorem S
  (E_+ = [0, l_+), E_− = [−ā, −ā + l_−) in Z/N, l_± the largest l over the class modulo N). Q̄ connected implies
  |E_+ ∪ E_−| ≥ N − 1.
  - S̄1 (l_+ or l_− ≥ N − 1): N − 1 copies of that representative (τ ≤ r + 3 − N) plus N.
  - S̄2: the shape argument on Z/N gives (after ā ↦ −ā) l_+ ≥ N − a − 1, l_− ≥ a. Take i copies of d_+ and N − 1 − i copies
    of d_−, plus N, with the best i. For the closed form take i = N − a: then Σb + M ≤ u(r + 3 − u) + v(r + 1 − v) − uv +
    τ_N with u = N − a, v = a − 1, and M ≤ (r + 2)²/4 + N, so C ≤ (N − 1)(r + 2 − N) + (N + 1)²/4 + 1.5r + 5 (S̄1 is smaller).
    With T ≥ (r² + 4r − 2)/3, target − bound ≥ r²/3 − Nr + (3/4)N² − 1.5N − r/6 − 3.92, decreasing in N on N ≤ r/2, and at
    N = r/2 equal to r²/48 − 0.92r − 3.92 ≥ 0 for r ≥ 48.
So Lemma H holds for r ≥ 48 by hand. For 16 ≤ r ≤ 160 the exact worst case of every case bound (all divisors, all c, S̄1,
and S̄2 with the best split, over all units a modulo N, all representatives d_± ≡ ±a (mod N), all l ≥ the shape minimum,
t ∈ {0, 1} with the helper clause of the Prefix Lemma) has no failure [verified by computer]; the least slack is 1, 5, 2,
5, 7, 11, 4 at r = 16, …, 22. (The prescribed split i = N − a fails at r = 16 (C = 107 > 106) and r = 18; without the
helper clause the best split fails only at (r, n) = (16, 16), (18, 18), (22, 22).) The closed forms were checked for
r ≤ 3000. ∎

Neither the absence of a BCP, nor n > 2r/3 − 2, nor the core hypothesis is used. In the setting of Lemma H a second
bottom-1 difference δ with gcd(δ, n) = n/2 is δ ∈ {N, 3N}; both are handled by Lemma H and Lemma H′.

**3. Theorem TW.**

**Theorem TW.** Even core, all labels in ±θ, ±(θ + N), ±2θ, N ∉ D, and both twists occur among the labels of class
±θ̄. Then the target holds for r ≥ 27. [proved for r ≥ 97; 27 ≤ r ≤ 130 verified by computer (exact worst-case bounds,
best split for 27 ≤ r ≤ 42); r = 19, …, 26 by SMALL, Section 6.1(C)]

*Proof.*
- **Z-U** (some label β ≡ ±2θ): 1 copy of an untwisted α ≡ ±θ, ⌊N/2⌋ copies of β, 1 copy of a twisted f. The first two
  give an interval of N + 1 positions with bit 0 (c′ = 2 in Z/N, extended by one); f fixes the bit (Fixer Lemma, last
  item). K ≤ N/2 + 2 and the crude count of Lemma H gives r ≥ 27.
- **Z-S** (no ±2θ label): all labels are ≡ ±θ̄ (mod N), so Q̄ is an S-type cycle on Z/N as in S̄. S̄1: N copies of the long
  representative plus a fixer of the other twist. S̄2: the split (u, v) plus one extra copy of d_+ and a fixer of the other
  twist (same twists), or plus one extra copy of each arm (different twists). The extra cost is ≤ 2r + 3, so
  C ≤ (N − 1)(r + 2 − N) + (N + 1)²/4 + 2.5r + 10, and target − bound ≥ r²/48 − 1.92r − 8.92 at the worst N = r/2: r ≥ 97.
- For 27 ≤ r ≤ 130 the exact worst-case case bounds pass, with the best split (i + j = N plus a fixer, or i + j = N + 1
  with i, j ≥ 1) for 27 ≤ r ≤ 42, where the prescribed split fails (r = 27, …, 40, 42). Every such check enforces N ∉ D.
  In detail: the exact worst-case bounds with the prescribed split pass for r = 41 and every r ∈ [43, 130], and with
  the best split for every r ∈ [27, 60] (least slack 2); together they cover [27, 130]. A second, separately written
  evaluation of the same case bounds (best split) covers r ∈ [27, 120]. Both ranges overlap the hand range r ≥ 97.
  The bounds fail for r ≤ 26 (e.g. r = 26, n = 26, case Z-S2); r = 19, …, 26 is covered by the exhaustive enumeration
  SMALL (Section 6.1(C)). ∎

---------------------------------------------------------------------------------------------------------------

### B.11 Lemma H′ (3N in place of N)

**Lemma H′.** Case L, n = d_1 even, N = n/2, 3N = n + N ≤ r, 3N ∈ D (N ∈ D or not). Then C(F) ≤ T + n − r for some F, for
every r ≥ 16. [proved for every r ≥ 16; r = 16, …, 285 also verified by computer]

*Proof.* Run the proof of Lemma H with the fixer copy of N replaced by one copy of 3N, and L := D ∖ {n, N, 3N}.
1. Residues: g_{3N} = {b, b + 3N} ≡ {b, b + N} (mod n), the residue pattern of g_N, so the Fixer Lemma (first item) applies
   unchanged; it uses only the residue N of the step. If the sums of F meet every residue modulo N, those sums with and
   without +3N meet every residue modulo n.
2. No label of L is ≡ 0 (mod N), as in Lemma H; Q connected implies Q̄ connected on Z/N, since 3N-edges (like N-edges)
   reduce to loops.
3. Cost: τ_{3N} = b_{3N} + 3N ≤ r + 1, the same bound as for τ_N, so Σ_F b + M is bounded as before (b_{3N} ≤ r + 1 − 3N,
   M grows by 3N instead of N). M grows by at most 2N = n relative to Lemma H, so ⌈(M + r)/n⌉ grows by at most 1. The crude
   N̄/Ū counts (K(r + 1) + ⌈(K + 1)r/n⌉) use only τ ≤ r + 1 and d ≤ r and are unchanged. So the case bounds for S̄1, S̄2 grow
   by at most 1, the others by 0.
4. Range: in the S̄2 closed form, target − bound ≥ r²/3 − Nr + (3/4)N² − 1.5N − r/6 − 3.92 is decreasing in N for N ≤ r/2.
   With 3N ≤ r, N ≤ r/3, so the minimum is at N = r/3: r²/12 − 2r/3 − 3.92; minus the extra 1, r²/12 − 2r/3 − 4.92 ≥ 0 for
   r ≥ 12.66. With N ≤ r/3 the crude N̄/Ū counts also pass for every r ≥ 16 in the window (checked for r = 16, …, 3000). So
   Lemma H′ holds by hand for every r ≥ 16, given the r-independent case analysis of Lemma H; it does not need Lemma H's
   range r ≥ 48. ∎

*Computer verification.* S̄1 and S̄2 recomputed with fixer 3N (b_fix ≤ r + 1 − 3N, M increased by 3N), with the helper
values N, n and 3N allowed in the helper clause, representatives d_± ≠ 3N, and N̄, Ū as in Lemma H: every r = 16, …, 285
and every even n with 2n > r + 3 and 3N ≤ r, no failure (least slack 19); without any helper clause, r = 16, …, 120, no
failure. The column of Lemma H is reproduced (least slack 1, 5, 2, 5, 7, 11, 4 at r = 16, …, 22).

---------------------------------------------------------------------------------------------------------------

### B.12 Theorem O (odd core)

**Theorem O.** Case L, n = d_1 odd, n > 2r/3 − 2, every label (helpers included) ≡ ±θ or ±2θ, edge labels in both classes
(not class S′). Then some F has C(F) ≤ T + n − r, for any m. [leaves proved for r ≥ 48; exact leaf covers for every
r ∈ [23, 360] verified by computer]

(The hypothesis "every label core-related" is supplied by the reduction R (Corollary in §B.7, for r ≥ 273 and m ≥ 4;
Proposition U, §B.8, for r ≥ 168; the two-label count PX for r ≤ 1200). Theorem O itself needs neither m ≥ 4 nor
r ≥ 273.)

**Notation.** A ∈ [1, (n − 1)/2] is the representative of ±θ; the values are B = 2A, A′ = n − A, B′ = n − 2A (all < n)
and the lifts ρ + n (ρ ≤ m). δ_d := b_d − m. Arc starts: A: 0; B: 0 and A; A′: n − A; B′: n − 2A and n − A.

**Reach Lemma.** If an arc of d with start s covers the point P, put L = ((P − s) mod n) + 1. Then
b_d ≤ r + 1 − L − d + t_d, and if b_d = r + 2 − L − d then t_d = 1 and the helpers L and L + d are in D (Prefix Lemma: the
helpers are r + 2 − b_d and r + 2 − τ_d). Under the hypothesis of Theorem O, L, L + d ∈ {A, 2A, n − A, n − 2A, n} when
< n. [proved]

**Segment form of PC.** The starts {0, A, n − 2A, n − A} cut Z/n into four segments; inside a segment the union of arcs is
an initial interval, so every segment end point e − 1 is covered, except at most one, whose segment then has e − 2 covered
(or is a single point). Single-point segments occur exactly for A = 1, (n − 1)/3, (n + 1)/3 and (n − 1)/2.

**Key points.** seam_A := n − A − 1 (the point before the A′ start), seam_0 := n − 1, Q := n − 2A − 1 (the point before the
B′ start); ε ∈ {0, 1} marks the (at most one) missed key point, whose reacher then needs only P − ε. The ε-rule is not
applied at a single-point segment (A ∈ {1, (n − 1)/2}); these values are treated under "Special" below.

**Leaves** (closed by explicit covers; leading costs at scale r = 1 with ν = n/r, a = A/r):

| leaf | condition | cover | leading cost | margin |
|---|---|---|---|---|
| L1 | δ_B, δ_{A′} ≤ 3 | PCL (B, A′), k = 2 (Theorem G*) | a(ν − a) + m(ν + a)/2 | ≥ 5/96 |
| L3 | δ_A ≤ 3, δ_{B′} ≤ A + 3 | PCL (A, B′), k = 1 | (a + m)(ν − a) ≤ 1/4 | ≥ 1/12 |
| L4 | δ_B ≤ 3, δ_{B′} ≤ A + 3 | PCL (B, B′) + fill, k = 2 | a(ν − a) + mν/2 | ≥ 1/12 |
| L5 | δ_B, δ_{B′} ≤ A + 3 | PCL (B, B′) + fill | 3aν/2 − 2a² + mν/2 ≤ 9ν²/32 + mν/2 | ≥ 5/96 |
| L6 | δ_A ≤ 3 − A | (n − 1)·A | νm | ≥ 1/12 |
| L7 | δ_B ≤ 3 − A | ((n − 1)/2)·B + fill | ν(m + a)/2 | ≥ 1/12 |
| L8 | δ_{B′} ≤ A + 3, 2A ≥ n − m − 2 | ((n − 1)/2)·B′ + fill | ν(ν + 3m)/4 | ≥ 5/96 |
| L9 | δ_{B′} ≤ 3 + 3A − n | ((n − 1)/2)·B′ + fill | ν(m + a)/2 | ≥ 1/12 |
| L11 | b_{2n−2A} ≤ m + A − n + 3 | ((n − 1)/2)·(B′ + n) + fill | (ν/2)(m + ν − a) ≤ νm (a ≥ ν − m) | ≥ 1/12 |
| L12 | δ_{A′} ≤ 3 + A − n | (n − 1)·A′ | νm | ≥ 1/12 |

(fill = any ±θ edge label, b_f + f ≤ r + 1; one exists since not all edge labels are ±2θ.) The leading margins are proved
by hand (all ≥ 5r²/96); the lower-order terms are ≤ 8r + 12 by hand, and ≤ about 2.3r by computer. The leaf arithmetic was
evaluated at the worst bottoms for every r ∈ [48, 2500], all n and A: no failure (the last failing r per leaf is L1 36,
L4 27, L5 47, L8 24, none for the others, r ≥ 20) [verified by computer].

**Proof of Theorem O (case table).** [proved; also verified by computer]

*Step 1 (long reaches).* Any reach of a key point by: A wrapping to seam_0 (δ_A ≤ 3 − A: L6); B's first arc to seam_A or
its second arc wrapping to seam_0 (δ_B ≤ 3 − A: L7); B's second arc wrapping to Q in case II (δ_B ≤ 3 + A − n: L7); B′'s
first arc all round or second arc wrapping to Q or seam_A (δ_{B′} ≤ 3 + 3A − n: L9); A′ all round to seam_A (L12); B′ + n's
second arc to seam_0, first arc to seam_A, or wrapping to Q (L11). No other lift ρ + n reaches seam_A, seam_0 or Q once
n ≥ 30 (arcs of ρ + n have length ≤ m + 1 − ρ; checked case by case). So assume the key points are reached by the "short"
options:
- seam_A: (a1) A, δ_A ≤ 1 + ε + t; (a2) B (second arc), δ_B ≤ 1 + ε + t; (a3) B′ (first arc), δ_{B′} ≤ 1 + ε + t + A;
- seam_0: (z1) A′, δ_{A′} ≤ 1 + ε + t; (z2) B′ (first arc), δ_{B′} ≤ 1 + ε + t; (z3) B′ (second arc),
  δ_{B′} ≤ 1 + ε + t + A.

*Step 2 (seam_A by A or B).* (a2, z1) → L1; (a1, z2), (a1, z3) → L3; (a2, z2), (a2, z3) → L4.
(a1, z1) (valley V1, the split arc): the absence of a BCP for (A, A′) needs max(δ_A, δ_{A′}) ≥ 3. With ε = 0 both are ≤ 2
(t = 1 is allowed, with helpers A′, n resp. A, n). If seam_A is missed (ε_A = 1), δ_A = 3 needs t_A = 1 with helpers
n − A − 1 and n − 1; n − 1 is a core value if and only if A ∈ {1, (n − 1)/2}. For A = (n − 1)/2: n − 1 = B ∈ D,
b_B ≤ r + 1 − (n − 1) = m + 2 → L1. For A = 1: n − 2 = B′ ∈ D, δ_{B′} ≤ 3 → L3. If seam_0 is missed, δ_{A′} = 3 needs
helpers A − 1 and n − 1, never both core (n > 5). Otherwise a contradiction. For A = 1 with seam_0 missed, no A′ or B′
edge label exists (both would have an arc starting at n − 1), so seam_A = n − 2 is reached by A (L = n − 1,
δ_A ≤ 2 = 3 − A: L6) or by B (δ_B ≤ 2: L7).

*Step 3 (seam_A only by B′).* δ_{B′} ≤ A + 3, and the arc of A + n reaching Q (b ≤ m + 3 + A − n, hence A ≥ n − m − 2)
gives L8. Q is reached (otherwise see the special cases):
- (q1) by A, δ_A ≤ 1 + ε + t + A (valley V2). No BCP for (A, B′) needs max(δ_A, δ_{B′}) ≥ A + 3. With ε = 0 both are
  ≤ A + 2 (helpers of A: n − 2A, n − A; of B′: A, n − A; t = 1 allowed): contradiction. δ_A = A + 3 needs ε_Q = 1,
  t_A = 1 and helpers n − 2A − 1, n − A − 1, both core if and only if A = (n − 1)/3; then n − A − 1 = B ∈ D and
  δ_B ≤ A + 2 → L5. δ_{B′} = A + 3 needs ε_A = 1, t_{B′} = 1 and helpers A − 1, n − A − 1, never both core.
- (q2) B's second arc (case I): δ_B ≤ A + 3 → L5. (q3) B's first arc: δ_B ≤ 3 → L4.
- (q4) A′ wrapping: δ_{A′} ≤ 3 + 2A − n, and b_{A′} ≥ 2 gives 2A ≥ n − m − 1 → L8. (q5), (q6) B′ wrapping → L9.

*Special.* Q's segment a missed single point: case I, A = (n − 1)/3 (use the point A − 1: by A, δ_A = A + 3 is forced by the
absence of a BCP, with t_A = 1 and helper B = 2A → L5; B's first arc → L4; A′ wrapping → A ≤ m + 1 → L8; B′ wrapping → L9);
case II, A = (n − 1)/2 (use the point A − 1 and Q = 0 as above: every option lands in L1, L3, L4, L8 or L9, or gives a
BCP). seam_A itself a missed single point: case II, A = (n − 1)/2 (the point A − 1 plays seam_A: A gives δ_A ≤ 3 with
helpers A, B → as in Step 2; B′ gives δ_{B′} ≤ A + 3 → as in Step 3); A = 1 (case I, all segments but one are single
points): every option lands in L3, L4, L6 or L7. ∎

*Helper arithmetic used above* (checked by computer for every odd n < 1200): n − 1 is core ⟺ A ∈ {1, (n − 1)/2};
n − A − 1 and n − 2A − 1 are both core ⟺ A = (n − 1)/3; {A − 1, n − A − 1} and {A − 1, n − 1} are never both core.

*Computer verification of the case table.* In the PC model (PC, prefix bounds, the top-edge dichotomy, core helpers, no
BCP), for every r ∈ [30, 150], r = 160, …, 400 in steps of 20, and r = 273, 274, 275, 302, 351, every feasible pattern
satisfies some leaf condition. All 293 / 478 / 639 odd-core profiles at r = 16 / 17 / 18 whose labels are all core
satisfy a leaf condition (with "+1" in place of "+3" only 459 of 1410 do; with "+2" all do). Of the 2660 profiles with a
non-core helper, 64 satisfy no leaf; these are the profiles the reduction R is for. Adversarial searches on real profiles
(connected, case L, no BCP, all labels core, maximising the leaf excess) give best excess −1 at r = 24, 30, 40, 50, 60,
62, 70, 80 (two independent programs). Completeness of the case table was also checked exhaustively in the PC model for
r ∈ [18, 200] and spot values to 501 (Section 6.1(K)).

---------------------------------------------------------------------------------------------------------------

### B.13 Theorem OE (even untwisted core): the case table

**Theorem OE.** Case L, n = d_1 even, every label ≡ ±θ or ±2θ (θ a unit, untwisted), N ∉ D, edge labels in both classes.
Then some F has C(F) ≤ T + n − r, for any m. [case table proved; leaves proved with all lower-order terms for r ≥ 63
(§B.14); exact leaf covers for every r ∈ [20, 400] and the case table for every r ∈ [19, 499] verified by computer]

**1. Where oddness of n entered Theorem O.** Here A ∈ [1, n/2) is the representative of ±θ; A is odd, B = 2A and
B′ = n − 2A are even non-units (gcd(B, n) = gcd(B′, n) = 2), and A, A′ = n − A are odd units.

| use in Theorem O | even n |
|---|---|
| PC, segment form, Reach Lemma, Prefix Lemma | parity-free (PC holds for any n) |
| no BCP for (A, A′) and for (A, B′) (the two uses in the proof) | still coprime: gcd(A, n − A) = gcd(A, n − 2A) = gcd(A, n) = 1 |
| no BCP for (B, B′) | not available (gcd ≥ 2); the proof never uses it |
| single (n − 1)·d | only for units A, A′, A + n, A′ + n; leaves L6, L12 use A, A′ only |
| ±2θ ladder ((n − 1)/2)·B + fill | (n/2 − 1)·B + one ±θ fill: the sums 2i (i ≤ n/2 − 1) give all even positions, the fill ±1 all odd ones; L7, L8, L9, L11 become cheaper |
| PCL (2, 2) without fill | invalid (B, B′ generate 2Z/n only); always (2, 2) + f, interval [−2y, 2x + 1]; L4, L5 already include the fill |
| PCL (2, 1), (1, 2), (1, 1) | parity-free (the i′ or i ≤ 1 fills the parity inside the pair) |
| fill exists | automatic: Q connected forces a ±θ edge label (±2θ steps preserve the parity of positions) |
| helper arithmetic (special A) | redone below; (n − 1)/2 is not an integer, so the sub-cases A = (n − 1)/2 disappear |

**Helper arithmetic, even n** [proved; also verified by computer for all 202,859 pairs (n, A) with even n ≤ 2000]. The core
values are C = {A, 2A, n − A, n − 2A} (and n); odd values must be A or n − A, even values 2A or n − 2A.
- (i) n − 1 ∈ C ⟺ A = 1.
- (ii) n − A − 1 and n − 2A − 1 are both in C ⟺ A = (n − 1)/3 (then n − 2A − 1 = A and n − A − 1 = 2A; this needs
  n ≡ 4 (mod 6)).
- (iii) A − 1 and n − A − 1 are never both in C (A − 1 ∈ C ⟺ A = (n + 1)/3, and then n − A − 1 = 2A − 2 ∉ C for n > 5).
- (iv) A − 1 and n − 1 are never both in C.
Single-point segments: A = 1 (starts 0, 1, n − 2, n − 1), A = (n − 1)/3 (segment {A} = {Q}), A = (n + 1)/3 (case II, the
segment {A − 1} = {n − 2A}, not a key point). n − 2A = 1 is impossible for even n. For even n the lift threshold of Step 1
("no other lift reaches a key point") holds for n ≥ 20.

**2. The case table (proof of Theorem OE).** Leaves as in Theorem O with the even-n covers of the table above (L1: PCL (B, A′),
type (2, 1), k = 2; L3: PCL (A, B′), type (1, 2), k = 1; L4, L5: PCL (B, B′) + fill, k = 2; L6: (n − 1)·A; L7: (n/2 − 1)·B +
fill; L8, L9: (n/2 − 1)·B′ + fill; L11: (n/2 − 1)·(B′ + n) + fill; L12: (n − 1)·A′). Key points as in Theorem O.
- *Step 1 (long reaches)*: as in Theorem O (arithmetic of arc lengths only, parity-free): L6, L7, L9, L12, L11, L8. The
  reach of Q by B + n's second arc (case I) needs n ≤ 0.6r + 0.8, which in case L with n even and A an odd unit happens only
  for r ≤ 29.
- *Step 2 (seam_A by A or B)*: (a2, z1) → L1; (a1, z2), (a1, z3) → L3; (a2, z2), (a2, z3) → L4. (a1, z1): no BCP for
  (A, A′) (A + A′ = n, so a BCP exists if and only if max b ≤ m + 2) needs max(δ_A, δ_{A′}) ≥ 3; with ε = 0 both are ≤ 2, a
  contradiction. ε at seam_A: δ_A = 3 forces t_A = 1 and helpers n − A − 1, n − 1 ∈ D; by (i) A = 1, which is a
  single-point case and is treated under "Special" (with seam_A missed, Q = n − 3 is reached by A (δ_A ≤ 3) or by B (≤ 3),
  and combined with the reacher of seam_0 this gives L1, L3 or L4). The odd sub-case A = (n − 1)/2 → L1 does not occur.
  ε at seam_0: helpers A − 1, n − 1, never both core by (iv).
- *Step 3 (seam_A only by B′, δ_{B′} ≤ A + 3)*: (q1) A reaches Q: no BCP for (A, B′) (A + B′ = n − A) needs
  max(δ_A, δ_{B′}) ≥ A + 3. δ_A = A + 3 forces ε at Q, t_A = 1 and helpers n − 2A − 1, n − A − 1; by (ii) A = (n − 1)/3,
  and then n − A − 1 = B ∈ D, δ_B ≤ A + 2 → L5. δ_{B′} = A + 3 forces helpers A − 1, n − A − 1: never, by (iii). (q2) B's
  second arc → L5; (q3) B's first arc → L4; (q4) A′ wraps and b ≥ 2 gives 2A ≥ n − m − 1 → L8; (q5, q6) B′ wraps → L9.
- *Special A*: A = (n − 1)/3 with Q a missed single point: use the end A − 1 (A → δ_A = A + 3 forced, helper B → L5; B's
  first arc → L4; A′ wraps → A ≤ m → L8; B′ wraps → L9), parity-free as in Theorem O. A = 1: every option lands in L3, L4,
  L6 or L7 (Theorem O's argument; also verified in every PC-model run). A = (n + 1)/3: the single-point segment is not a
  key point; nothing changes. ∎

*Computer verification.* An independent PC-model program finds no state escaping every leaf for every r ∈ [19, 499] and
r = 500, 600, 800, 1000, 1200; L3, L4, L6, L12 are each redundant given the others. Every leaf multiset was built
explicitly for r = 30, 40, 41, 50, 60 (worst bottoms, fill with b_f + f = r + 1): every residue covered (1952 covers) and
exact C below the target (least exact margin 6 at r = 30, 36 at r = 40). The leaf arithmetic at the worst bottoms for every
r ∈ [20, 2500], every even n and every unit A: the last failing r per leaf is L1 35, L4 25, L5 39, none for the others.

---------------------------------------------------------------------------------------------------------------

### B.14 Theorem OE: every leaf with all lower-order terms (r ≥ 63)

**Setting.** Case L, n even, 2n ≥ r + 4, 3n ≥ 2r − 5 (so 0 ≤ m = r − n ≤ (r + 5)/3), A an odd unit, 1 ≤ A ≤ n/2 − 1,
B = 2A, A′ = n − A, B′ = n − 2A; fill f ≡ ±θ with b_f + f ≤ r + 1, f ≤ r. Cost C(F) = Σ_F c_d b_d + M + ⌈(M + r)/n⌉, target
TGT = T + n − r ≥ G := (r² + 4r − 2)/3 − m (T = ⌊r(r + 4)/3⌋, r(r + 4) ≡ 0 or 2 mod 3). Facts used everywhere: r/n < 2,
(f + r)/n < 4, ⌈x⌉ < x + 1, A(n − A)/n ≤ n/4, A(n − 2A) ≤ n²/8, (n − 1)/n < 1. PCL counts: x = ⌈V/p⌉ < V/p + 1,
y = ⌈V/q⌉ < V/q + 1, V = (n − 1)pq/(kn). Representatives are one-sided: every residue is reached with i = 0 or i′ = 0 (or
i, i′ ≤ 1 for the parity), hence M ≤ max(xp, yq) + (one extra p, q or f where the parity needs it), with xp < V + p and
yq < V + q. In the leaf conditions: L7: b_B ≤ m + 3 − A, so τ_B ≤ m + 3 + A and A ≤ m + 2; L9: τ_{B′} ≤ m + 3 + A; L8:
τ_{B′} ≤ r + 3 − A; L11: τ ≤ r + 3 − A ≤ 2m + 5.

| leaf | cover | strict bound U_L(A) on C | maximum over A, W_L(r, n) | margin G − W_L ≥ | r_0 |
|---|---|---|---|---|---|
| L1 | PCL (B, A′), k = 2, b ≤ m + 3 | (m + 3)((n + A)/2 + 2) + A(n − A) + n + A + n/4 + 4.5 | n²/4 + 3mn/4 + 4n + 2m + 10.5 (A → n/2) | 5r²/96 − 29r/12 − 35/3 | 51 |
| L3 | PCL (A, B′), k = 1, b_A ≤ m + 3, b_{B′} ≤ m + A + 3 | (n − A + 2)(m + 3) + A(n − A) + n + n/8 + 4 | (r + 3)²/4 + 2m + 9n/8 + 10 | r²/12 − 23r/12 − 385/24 (m ≤ (r + 5)/3) | 30 |
| L4 | PCL (B, B′) + f, k = 2, b_B ≤ m + 3, b_{B′} ≤ m + A + 3 | (n/2 + 2)(m + 3) + A(n − A + 1) + n + r + n/8 + 7 | n²/4 + nm/2 + 25n/8 + 2m + r + 11 (A = n/2 − 1) | r²/12 − 67r/24 − 35/3 | 38 |
| L5 | PCL (B, B′) + f, k = 2, both b ≤ m + A + 3 | (n/2 + 2)(m + A + 3) + A(n − 2A) + 9n/8 + r + 7 | 9n²/32 + nm/2 + 27n/8 + 2m + r + 13.5 (A = 3n/8 + 1/2) | 5r²/96 − 73r/24 − 85/6 (m = 0 worst) | **63** |
| L6 | (n − 1)·A, b_A + A ≤ m + 3, A ≤ m + 2 | (n − 1)(m + 3) + m + 5 | same | r²/12 − r/2 − 79/12 | 13 |
| L12 | (n − 1)·A′, b_{A′} + A′ ≤ m + 3, n − A ≤ m + 2 | (n − 1)(m + 3) + m + 5 | same | as L6 | 13 |
| L7 | (n/2 − 1)·B + f, b_B + B ≤ m + 3 + A, A ≤ m + 2 | (n/2 − 1)(m + 3 + A) + r + A + 6 | (n/2 − 1)(2m + 5) + r + m + 8 | r²/12 − 19r/12 − 651/48 | 26 |
| L11 | (n/2 − 1)·(2n − 2A) + f, τ ≤ r + 3 − A, A ≥ n − m − 2 | (n/2 − 1)(r + 3 − A) + r + n − A + 6 | (n/2 − 1)(2m + 5) + r + m + 8 | as L7 | 26 |
| L9 | (n/2 − 1)·B′ + f, τ_{B′} ≤ m + 3 + A | (n/2 − 1)(m + 3 + A) + r + n/2 − A + 6 | (n/2 − 1)(m + 2 + n/2) + r + 7 (A = n/2 − 1) | r²/12 − 2r/3 − 23/3 | 15 |
| L8 | (n/2 − 1)·B′ + f, τ_{B′} ≤ r + 3 − A, 2A ≥ n − m − 2 | (n/2 − 1)(m + n + 3 − A) + r + n/2 − A + 6 | (n/2 − 1)(r + 2m + 8)/2 + r + m/2 + 7 | 5r²/96 − 37r/24 − 187/24 | 34 |

**Derivations** [proved]:
- **L1.** V = (n − 1)A(n − A)/n < A(n − A); x < (n − A)/2 + 1, y < A + 1; Σcb ≤ (m + 3)(x + y). Residues t ∈ [−y, 2x]: t ≥ 0
  uses i = ⌈t/2⌉ ≤ x and i′ ≤ 1, t < 0 uses i′ = −t ≤ y, so M < V + B + A′ = V + n + A; (M + r)/n < n/4 + 1/2 + 1 + 2, so
  ⌈·⌉ < n/4 + 4.5. dU/dA = (m + 3)/2 + n + 1 − 2A > 0, so A → n/2. With n = r − m: n²/4 + 3mn/4 = (r² + rm − 2m²)/4 and
  4n + 3m = 4r − m; G − W = r²/12 − 8r/3 − 67/6 + m²/2 − (r/4 − 1)m, whose minimum over real m (at m = r/4 − 1) is
  5r²/96 − 29r/12 − 35/3; this is ≥ 0 if and only if 5r² − 232r − 1120 ≥ 0, i.e. r ≥ 50.9 (Theorem G*, w = 3).
- **L3.** p = A (j = 1), q = B′ (j′ = 2), kn = n. x < n − 2A + 1, y < A + 1; t ∈ [0, x]: i = t; t ∈ [−2y, −1]:
  i′ = ⌈−t/2⌉ ≤ y, i ≤ 1; so M < V + A + B′ ≤ A(n − 2A) + n − A. Σcb < (n − 2A + 1)(m + 3) + (A + 1)(m + A + 3) =
  (n − A + 2)(m + 3) + A² + A; ⌈·⌉ < A(n − 2A)/n + 1 + 2 + 1 ≤ n/8 + 4. Summing gives U_3. A(n − A − m − 3) ≤ (n − m − 3)²/4 and
  (n − m − 3)²/4 + n(m + 3) = (r + 3)²/4. G − W_3 = r²/12 − 31r/24 − 155/12 − 15m/8 ≥ r²/12 − 23r/12 − 385/24 (m ≤ (r + 5)/3);
  2r² − 46r − 385 ≥ 0 for r ≥ 29.5.
- **L4.** k = 2, V < A(n − 2A), x < n/2 − A + 1, y < A + 1. The interval [−2y, 2x + 1] (the fill fixes the parity, i or
  i′ = 0) gives M < max(xB, yB′) + f < V + n + f. Σcb + M < (n/2 + 2)(m + 3) + A² + A + A(n − 2A) + n + (b_f + f), with
  b_f + f ≤ r + 1; (M + r)/n < n/8 + 1 + 4, so ⌈·⌉ < n/8 + 6. A(n + 1 − A) is increasing for A < (n + 1)/2, and A ≤ n/2 − 1
  gives ≤ n²/4 + n/2 − 2. With n = r − m: G − W_4 = r²/12 − 67r/24 − 35/3 + m²/4 + m/8; 2r² − 67r − 280 ≥ 0 for r ≥ 37.3.
- **L5.** As L4 with b_B ≤ m + A + 3: Σcb < (x + y)(m + A + 3) + b_f, x + y < n/2 + 2. The A-part
  (n/2 + 2)A + A(n − 2A) ≤ (3n/2 + 2)²/8 = 9n²/32 + 3n/4 + 1/2. With n = r − m: 9n²/32 + nm/2 = (9r² − 2rm − 7m²)/32 and
  27n/8 + 2m + r = 35r/8 − 11m/8; G − W_5 = 5r²/96 − 73r/24 − 85/6 + m(r/16 + 3/8) + 7m²/32 ≥ 5r²/96 − 73r/24 − 85/6;
  5r² − 292r − 1360 ≥ 0 for r ≥ 62.7.
- **L6/L12.** Σcb + M ≤ (n − 1)τ ≤ (n − 1)(m + 3); ⌈·⌉ < (n − 1)A/n + 2 + 1 < A + 3 ≤ m + 5 (L12: n − A + 3 ≤ m + 5).
  n(m + 3) = (r − m)(m + 3) ≤ (r + 3)²/4; G − W ≥ r²/12 − r/6 − 59/12 − m with m ≤ (r + 5)/3.
- **L7/L11.** Σcb + M ≤ (n/2 − 1)τ + (b_f + f) ≤ (n/2 − 1)(2m + 5) + r + 1 (L7: τ_B ≤ m + 3 + A ≤ 2m + 5; L11:
  τ ≤ r + 3 − A ≤ 2m + 5); M < nA + r (L7), < n(n − A) + r (L11), so ⌈·⌉ < A + 5 ≤ m + 7 (resp. n − A + 5 ≤ m + 7).
  (r − m)(m + 5/2) ≤ (r + 5/2)²/4; G − W ≥ r²/12 − 11r/12 − 491/48 − 2m ≥ r²/12 − 19r/12 − 651/48.
- **L9.** τ_{B′} ≤ m + 3 + A; ⌈·⌉ < (n/2 − 1)(n − 2A)/n + 4 + 1 < n/2 − A + 5; the total is increasing in A, so A = n/2 − 1.
  W_9 < nm/2 + n²/4 + n + r + 7 = (r² − m²)/4 + 2r − m + 7; G − W_9 ≥ r²/12 − 2r/3 − 23/3.
- **L8.** τ_{B′} = b + n − 2A ≤ m + n + 3 − A = r + 3 − A ≤ r + 3 − (n − m − 2)/2 = (r + 2m + 8)/2; ⌈·⌉ < n/2 − A + 5 ≤ m/2 + 6.
  W_8 ≤ (r − m)(r + 2m + 8)/4 + r + m/2 + 7 = (r² + rm − 2m²)/4 + 3r − 3m/2 + 7; G − W_8 = r²/12 − 5r/3 − 23/3 + m²/2 −
  (r/4 − 1/2)m, with minimum over m 5r²/96 − 37r/24 − 187/24; 5r² − 148r − 748 ≥ 0 for r ≥ 34.

**Result.** Every leaf of Theorem OE closes with C(F) < U_L ≤ TGT for every r ≥ r_0 = 63 (L5 binding), every
m ∈ [0, (r + 5)/3], every even n in case L and every odd unit A. The symbolic identities U_{L1}(n/2) = W_{L1},
U_{L5}(3n/8 + 1/2) = W_{L5}, U_{L4}(n/2 − 1) = W_{L4} were checked, and the minimum of L1 over m is exactly
5r²/96 − 29r/12 − 35/3.

*Computer verification* (two independent exact-cover programs). (1) For every r ∈ [20, 300], every even n in case L,
every odd unit A and every leaf whose caps are ≥ 1 (1,459,988 cases): the exact C (explicit cover, exact least
representatives, worst bottoms min(cap, r + 1 − d), worst fill over A, n − A, A + n, 2n − A ≤ r) is < U_L in every case,
with no uncovered residue. (2) For every r ∈ [20, 2500], every n and every odd unit A (806,539,387 cases), G − U_L(A) < 0
only for r ≤ 62 (last: L1 47, L3 28, L4 37, L5 62). (3) For every r ∈ [20, 20000], G − W_L < 0 only for r ≤ 62 (last: L1 50,
L3 29, L4 37, L5 62), matching the hand thresholds. (4) A second program, for every r ∈ [20, 400]: 6,207,802 covers, none
uncovered, C < U_L and C ≤ TGT always. Together with the exact leaf covers for every r ∈ [20, 400], all leaves of Theorem OE
hold for every r ≥ 20.

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------

## Appendix C. Proofs of the leaves of the thin strip

Conventions as at the beginning of Appendix B. Throughout, P is in case L with m = r − n ≤ 3 and 3n > 2r − 6. The
thresholds stated in this appendix for Lemma B2, Theorem Q4, Lemma BB, Lemma BB-even and Theorem C6h are those of the
proofs given here; they are lowered in Appendix D. *Arcs:* for a unit θ with representative A and a label d ≡ jθ, the
arcs of d are [iA, iA + l_d) for i = 0, …, j − 1 (j > 0) or [−kA, −kA + l_d) for k = 1, …, |j| (j < 0); Lemma PC (§C.13)
says that if Q is connected the union of all arcs misses at most one point, for any assignment of the j's. ‖x‖ denotes the
distance of x to nZ.

### C.1 Theorem A+ (rate-3 pairs)

**Theorem A+.** Let P be in case L with m ≤ 3. Then mintop ≤ T − 1 whenever one of the following holds:
- (1, 3): unit labels α, γ with γ ≡ ±3α (mod n) and l_γ ≥ L13(m) = 5, 4, 3, 2 (m = 0, 1, 2, 3); cover
  2×α + ⌈(n − 3)/3⌉×γ (in α-coordinates the residues i ± 3k form an interval of length ≥ n);
- (2, 3), n odd: 2γ ≡ ±3α and l_γ ≥ L23(m) = 10, 9, 9, 8. Put θ := γ − α if 2γ ≡ 3α and θ := α/2 if 2γ ≡ −3α; θ is a
  unit, α = 2θ and γ ≡ ±3θ. Cover 2×α + ⌈(n + 3)/3⌉×γ (it covers [4, 3y], of length 3y − 3 ≥ n);
- (2, 3), n even: 3γ ≡ ±2α, θ := α ∓ γ, with the same thresholds;
- (gcd 3), m ≤ 1: a label d with gcd(d mod n, n) = 3 and l_d ≥ LG(m) = 3, 2; cover (n/3 − 1)×d + 2 copies of a label that
is nonzero modulo 3 (one exists since the image of Q on Z/3 is connected).
The statement holds for every r ≥ 26 (for n even, r ≥ 20). [proved: cover form, Prefix Lemma (τ_d ≤ min(r + 1,
r + 2 − l_d)) and the explicit covers; the final inequality is proved for (1, 3) for r ≥ 36 and verified by computer for
36 ≤ r ≤ 20000, and with exact least representatives for r ≥ 23 except r = 19, 22 at m = 3; for r > 20000 it follows since
the margins are quasi-polynomials in r of period 6 with positive leading coefficient]

Only α needs to be a unit; the (1, 3) cover never uses that γ is a unit. The same statement holds when γ is a lift n + ρ
(§C.12).

*Bound used.* C ≤ x(r + 1) + y·min(r + 1, r + 2 − L) + ⌈(x + y + 1)r/n⌉ (labels ≤ r). In the hand form for (1, 3), with
L = 5 − m: 3C − 3(T − m) ≤ −(L + m − 4)r + 20 + 3m + (m + 1)(L − 2) ≤ 0 for r ≥ 32.

**Consequence (A+ caps).** Unless Theorem A+ applies, the bulk label of every rate-3 pair has few edges: τ_bulk ≥
r + 2 − L + t (Prefix Lemma, l = r + 1 − τ + t). In particular every ±3θ arc has length ≤ L23(m) − 1 ≤ 9, and ≤
L13(m) − 1 = 4 − m when a ±θ label is present; a ±6θ label next to a ±2θ label has arcs ≤ L13(m) − 1 (for 3 ∤ n); at
3 | n, m ≤ 1, a gcd-3 label has at most LG(m) − 1 = 2 − m edges. The (2, 3) part needs only θ a unit, so it also caps
±3θ when 3 | n.

The configurations not closed by Theorem A+ (case L, m ≤ 3, a rate-3 pattern whose bulk labels have fewer than L edges,
and the coset and gcd-n/3 labels) are treated by the remaining leaves of the thin strip (Section 4.3).

---------------------------------------------------------------------------------------------------------------

### C.2 Theorem Ta, the leaves L2*, LS, LQ, LH, and the short-arc lemma

**1. Setting.** Case L, n = d_1 odd, 3 ∤ n, 3n > 2r − 6, m ≤ 3, edge labels ≡ ±θ, ±2θ (both classes present, not S′),
helpers (labels with l = 0) arbitrary. A ∈ [1, (n − 1)/2] is the representative of θ; B = 2A, A′ = n − A, B′ = n − 2A.

**2. Where Theorem O uses "helpers are core."** Helpers enter Theorem O only through the Reach Lemma: a reach at the
extreme bottom (t_d = 1) forces the helpers L, L + d into D. Those helpers are labels with b_h ≤ r + 1 − h; that deduction
does not use the reduction R. R is used only to turn "a non-core helper is forced" into a contradiction, and this happens
at exactly three places (every other step uses helpers only through the existence of a core helper):
- (P1) Step 2 (a1, z1): ε at seam_A (helpers n − A − 1, n − 1) or at seam_0 (helpers A − 1, n − 1); in both, δ_A, δ_{A′} ≤ 3.
- (P2) Step 3 (q1), δ_A = A + 3, Q missed, t_A = 1, helpers n − A − 1, n − 2A − 1 ("V2a").
- (P3) Step 3 (q1), δ_{B′} = A + 3, seam_A missed, t_{B′} = 1, helpers A − 1, n − A − 1 ("V2b").
(The special sub-cases A = (n − 1)/3, (n − 1)/2 of Theorem O cite Steps 2 and 3 and inherit P1–P3.) [verified by computer
in the PC model with the leaves of Theorem O and L2*: for r = 60, 75, 90, 101 every pattern in no leaf is V2a or V2b, and
for every r ∈ [27, 95] every pattern for which the core covers fail is V2a or V2b]

**3. New leaves** [proved; arithmetic also verified by computer].
- **L2\*** (δ_A, δ_{A′} ≤ 3; closes P1). Cover: n − A copies of A and A − 1 copies of A′. The residue cA (c ∈ [0, n − 1]) is
  reached by c copies of A (value cA, c ≤ n − A) or by n − c copies of A′ (value (n − c)(n − A), n − c ≤ A − 1); M ≤ A(n − A).
  C ≤ (n − 1)(m + 3) + A(n − A) + ⌈(A(n − A) + r)/n⌉. With TGT ≥ (n² + 2nm + m² + 4n + m − 2)/3 the condition is
  n² − 4nm − 23n + 4m² + 16m + 7 ≥ 0: n ≥ 33 for m ≤ 3. (By computer: last failure r = 34 for r ≤ 3000; the cover is
  complete with M ≤ A(n − A) for every odd n ≤ 201 and unit A.)
- **LS** (single A): (n − 1)(b_A + A) + A + 2 ≤ TGT. For A = 1 in V2a (b_A ≤ m + 4): C ≤ (n − 1)(m + 5) + 3. In the odd
  case LS is never needed, since at A = 1 the pair (1, n − 3) is a BCP.
- **LQ** (V2a with n = 4A + 1): labels A (b ≤ m + A + 3) and B′ = 2A + 1 (b ≤ m + A + 2). Cover: 2A + 1 copies of A and A
  copies of B′. Since 2A + 1 ≡ −2A, the residue cA for c ∈ [0, 2A + 1] costs cA; for c ∈ [−2A, −1] take ⌈−c/2⌉ copies of B′
  and i ∈ {0, 1} copies of A, of value ≤ A + A(2A + 1). M ≤ A(2A + 1) + A, C ≤ 5A² + 3Am + 11.5A + m + 5.4, and
  TGT ≥ (16A² + 8Am + 24A + (1 + m)² + 2 + m)/3, so C ≤ TGT if A² − Am − 10.5A + (1 + m)² − 2m − 14.2 ≥ 0: A ≥ 14
  (m ≤ 3), i.e. n ≥ 57; LQ fails at n = 53. (By computer: the cover is
  complete with that M for A < 100, and the cost holds for every n = 4A + 1 ∈ [57, 12000], m ≤ 3.)
- **LH** (V2b with A = (n − 1)/2): this is Theorem O's leaf L8.

**4. Which helpers can occur in V2a and V2b** [proved; also verified by computer]. Let 3 ∤ n, n odd, n ≥ 43. Every helper
h is a unit (gcd(h, n) ≥ 5 would lie in [4, n/4]: GP(N), r ≥ 31). Every pair of present labels (unit α, label γ) that is
neither core-related nor rate-3 related closes: for r ≤ 1200 by the relation tables (Section 5.3; the m ≤ 3 survivors are
only rate-3 or core), and for r ≥ 168 by Proposition U. So all ratios among {A, B′ ≡ −2A, helpers} lie in
𝒞 = {±1, ±2, ±1/2, ±3, ±1/3, ±3/2, ±2/3}.
- V2a: n − A − 1 ≡ c_1·A and n − 2A − 1 ≡ c_2·A give A(c_1 + 1) ≡ A(c_2 + 2) ≡ −1, so 6(c_1 − c_2 − 1) ≡ 0 with
  |6(c_1 − c_2 − 1)| ≤ 42 < n, hence c_2 = c_1 − 1. Requiring c_1, c_2, c_1/(−2), c_2/(−2), c_1/c_2 ∈ 𝒞 leaves
  c_1 ∈ {2, 3, −2}, i.e. A ≡ −1/3, −1/4, 1: A = (n − 1)/3 (Theorem O: the helper n − A − 1 = B, leaf L5), A = (n − 1)/4
  (leaf LQ), A = 1 (leaf LS, or a BCP).
- V2b: A − 1 ≡ c_1·A and n − A − 1 ≡ c_2·A give c_2 = c_1 − 2, which leaves c_1 ∈ {3, −1}: A ≡ −1/2 or 1/2, so only
  A = (n − 1)/2 (leaf LH = L8).

**5. Theorem Ta.**

**Theorem Ta.** Case L, n = d_1 odd, 3 ∤ n, m ≤ 3, edge labels ≡ ±θ, ±2θ (both present), helpers arbitrary. Then
C(F) ≤ T + n − r for some F. [leaves proved for r ≥ 57; r ∈ [27, 56] by cell C2, verified by computer]

*Proof.* Theorem O's case table with the three patches P1 → L2*, P2 → (§4) → {L5, LQ, LS}, P3 → (§4) → LH. The leaves of
Theorem O need r ≥ 48; L2* needs n ≥ 33, LQ n ≥ 57, LH n ≥ 17. The reduction of §4 uses the relation tables for r ≤ 1200
(two programs) and Proposition U for r ≥ 168; the closure step of §4 needs n > 54. ∎

(As a cross-check, a PC-model run restricted to A ∈ {1, 2, (n − 1)/4, (n − 1)/3, (n − 1)/2} with the core covers only (no
helper covers), for every r ∈ [121, 700], has no failing pattern; the worst margin, always at the LQ pattern
A = (n − 1)/4, is about n²/53, against the leading term n²/48 of the hand bound.)

**6. Shape E1 = ±{θ, 2θ, 3θ}: the short-arc lemma.** Here n is odd, 3 ∤ n, and the ±3θ edge labels have
l ≤ L23(m) − 1 ≤ 9 (Theorem A+). (In the PC model the worst margin over E1 grows like r²/24 — 1, 6, 18, 38, 65, 122, 180,
265, 326, 424 at r = 26, 30, 34, 42, 50, 62, 70, 82, 90, 100 — always at A = (n − 1)/3 or (n − 2)/3.)

**Short-arc lemma.** Call A *generic* if ‖jA‖ ≥ 10 for j = 1, …, 4 (‖jA‖ ≥ 11 when m = 0). A ±3θ edge label has l ≤ 9, so
each of its arcs (starts 0, A, 2A for +3θ; n − 3A, n − 2A, n − A for −3θ) has length ≤ 9. Theorem O's key points are the
points just before the core starts {0, A, n − 2A, n − A}. A short arc with start s covers the key point c − 1 only if
c − s ∈ [1, 9] mod n, and c − s is ±A, ±2A, ±3A or ±4A for every pair (core start c, short start s). So at generic A no key
point is covered by a ±3θ arc; Theorem O's Steps 1–3 (which use only key-point reaches by core arcs, the absence of a BCP
among core labels, and the existence of helpers) run verbatim, and the patches P1–P3 apply. In P2/P3 the closure of §4
forces A ∈ {1, (n − 1)/4, (n − 1)/3, (n − 1)/2}, none of them generic for n > 40, so at generic A P2/P3 are void. [proved;
in the PC model at generic A no pattern reaches a key point by a ±3θ arc (0 of 6,984 at r = 60, 0 of 29,916 at r = 100)]

**Consequence.** E1 at generic A with both ±θ and ±2θ edge labels is closed by Theorem Ta. The remaining parts of E1 are:
non-generic A (‖jA‖ ≤ 9 for some j ≤ 4), treated by the families of §C.7–§C.8 (V2, Q4, S9e, H9) and the family A ≤ 9 of
§C.3; the edge classes {±θ, ±3θ} only (Lemma B2, §C.3); and {±2θ, ±3θ} only (Lemma BB, §C.3).

**7. E3 and 3 | n.** For E3 (m ≤ 1, ±3θ class with l ≤ 2, including the gcd-3 class when 3 | n) the short-arc lemma holds
with 9 replaced by 2 (generic: ‖jA‖ ≥ 4). The rest of §6 applies, except the helper reduction of §4, which uses the
relation tables and Proposition U only for unit pairs; for 3 | n the gcd-3, coset and gcd-n/3 labels are exactly those that
A(ii) cannot remove at m ≤ 1. These cases are completed in §C.3 (Theorem Ta′, LN3-odd, Lemma CS), §C.6 (X1, X2, E3′, the
counting step), §C.10 (E3-even) and §C.14 (non-generic E3-odd). The shape ±{2θ, 3θ, 6θ} is treated in §C.3 and §C.11.

---------------------------------------------------------------------------------------------------------------

### C.3 The Component Lemma, Lemmas B2 and BB, E6-3, Theorem Ta′, Lemma CS, the family A ≤ 9

**1. Component Lemma.** Fix the Q-picture with respect to a unit θ with representative A. Call *long* the arcs of the
labels used in covers and *short* all other arcs, with distinct starts S′ and lengths ≤ λ (arcs from one start are nested,
so the short union has ≤ |S′|·λ points; let σ be its size). The complement of the long arcs is a union of integer
intervals ("components"); each ends just before a long start e (or is everything). Then PC implies: (i) the total size of
the components is ≤ s := σ + 1; (ii) a component of size ≥ 2 ending at e − 1 needs a short start s_0 with
(e − s_0) mod n ∈ [1, λ + 1] (e − 1, or e − 2 if e − 1 is the missed point, lies in a short arc [s_0, s_0 + λ)). If (ii)
never holds ("A is generic for this start set"), all components together have size ≤ 1 (s = 1). [proved]
*Proof.* PC says the union of all arcs misses at most one point; a component point not in the short union is missed. ∎

Arc starts: ±θ: {0}, {−A}; ±2θ: {0, A}, {−2A, −A}; ±3θ: {0, A, 2A}, {−3A, −2A, −A}; ±6θ: {0, …, 5A}, {−6A, …, −A}. Lifts
ρ + n (ρ ≤ m) of a class have arcs ≤ m + 1 − ρ ≤ 3 at the same starts and are put into the short union. The caps on short
arcs come from Theorem A+ (r ≥ 26): a ±3θ label next to a ±θ label has l ≤ L13(m) − 1 = 4, 3, 2, 1; next to a ±2θ label
l ≤ L23(m) − 1 = 9, 8, 8, 7; a ±6θ label next to ±2θ has l ≤ L13(m) − 1 (for 3 ∤ n). By §C.12 these caps hold for lifts as
well: at m = 3 a lift ≡ ±3θ next to a ±θ label carries at most one edge. Lemma PC for |j| ≤ 3 and |j| ≤ 6 is §C.13.

**2. Lemma B2 (edge classes {±θ, ±3θ}).**

**Lemma B2.** Case L, n odd, m ≤ 3, every edge label ≡ ±θ or ±3θ (θ a unit), both classes carry edge labels, and no ±3θ
label has ≥ L13(m) edges (otherwise Theorem A+ applies). At 3 | n, m ≤ 1, the gcd-3 cap λ = 2 − m is used. Then some F has
C(F) ≤ T + n − r:
- (a) for A generic (‖jA‖ ≥ λ + 2 = L13(m) + 1 for j = 1, 2, 3): every r ≥ 35 [proved];
- (b) for every A: every r ≥ 346 [proved; lowered to r ≥ 172 in Appendix D(1)]; r ∈ [57, 345] by cell C5 (Section 4.4)
  [verified by computer]; r ≤ 56 by cell C14.
(The hypothesis 3 ∤ n is not used by the proof.)

*Proof.* Long arcs: x := l_A (start 0) and y := l_{A′} (start n − A). Short union: the ±3θ arcs (6 starts) and A + n (if
A ≤ m). Per start, the union of short arcs is ≤ max(λ(m), m) with λ(m) = L13(m) − 1 (non-lift ±3θ labels ≤ λ(m) by Theorem
A+; lifts ≡ ±3θ ≤ m + 1 − ρ ≤ m; A + n ≤ m + 1 − A, starting at 0). So s ≤ s(m) := 6·max(λ(m), m) + 4 = 28, 22, 16, 22
(m = 0, …, 3), and s = 1 for generic A (§1(ii): the long starts are e ∈ {0, −A}, and e − s_0 ∈ {0, ±A, ±2A, ±3A}). The
components are c_1, ending at n − A − 1, and c_2, ending at n − 1, with c_1 + c_2 ≤ s. The first covered point before
n − A − 1 is reached either by the A-arc (x ≥ n − A − c_1) or by the A′-arc wrapping (y ≥ n − c_1); the one before n − 1 by
A′ (y ≥ A − c_2) or by A wrapping (x ≥ n − c_2).
- If x ≥ n − s or y ≥ n − s: (n − 1) copies of that label d (a unit), τ_d ≤ r + 2 − l_d ≤ m + 2 + s, and
  C ≤ (n − 1)(m + 2 + s) + ⌈((n − 1)d + r)/n⌉ ≤ (n − 1)(m + 2 + s) + n + 1.
- Otherwise x ≥ n − A − c_1 and y ≥ A − c_2, so b_A ≤ r + 2 − x − A ≤ m + 2 + c_1 and b_{A′} ≤ m + 2 + c_2. L2* cover:
  n − A copies of A and A − 1 copies of A′; the sums iA + jA′ ≡ (i − j)A with i − j ∈ [−(A − 1), n − A] (n consecutive
  values, A a unit) give every residue, with least representative cA (c ≤ n − A) or (n − c)A′ (n − c ≤ A − 1), so
  M ≤ A(n − A). C ≤ (n − A)(m + 2 + c_1) + (A − 1)(m + 2 + c_2) + A(n − A) + ⌈(A(n − A) + r)/n⌉
  ≤ (n − 1)(m + 2 + s) + A(n − A) + ⌈·⌉.
Both are ≤ T + n − r for every odd n, m ≤ 3: with s = 1 the last failure is r = 34; with s = s(m) the last failure is
r = 345 (the margin is quadratic in n with leading coefficient 1/12 for each fixed m, so it holds for all larger r). The
generic case (a) is exactly L2* with δ_A, δ_{A′} ≤ 3. ∎ (The per-m computation is in §C.4.)

(In a reduced PC model with the exact short-arc set for each A, worst bottoms b = r + 2 − l − d and split-arc covers
i·A + (n − 1 − i)·A′, there is no failure for every r ∈ [57, 320]; failures for r ≤ 56 occur only at A ≈ n/2 (the valley
V1, where Theorem O needs the absence of a BCP and the helpers).)

**3. Lemma BB (the ±2θ class with a fill).**

**Lemma BB.** Let n be odd, θ a unit with representative A ∈ [1, (n − 1)/2], B = 2A, B′ = n − 2A. Suppose the long arcs are
those of B (starts 0, A; length x = l_B, 0 if B ∉ D) and of B′ (starts −2A, −A; length y = l_{B′}); every other arc is
short with union σ, s = σ + 1; and some label f ≡ ±3θ exists (any bottom: b_f + f ≤ r + 1, f ≤ r). Then min C ≤ T + n − r
holds when
  (BB) K(m + 2 + n/2 + s + 1/4) + n + m + r + 7 ≤ T + n − r, with K = (n + 1)/2,
and n ≥ 6s. [proved; the inequality evaluated by computer]

*Covers* [proved; also verified by computer for all odd n < 80, all A, both fill signs, all I: 36,796 cases].
F(I, J) = I×B + J×B′ + 1×f with I + J = K. In θ-coordinates the B/B′ sums are the even numbers 2k, k ∈ [−J, I], and f ± those
(f ≡ ±3); together an interval of length 2(I + J) ≥ n + 1, so every residue. Least representatives kB (k ≥ 0) or |k|B′,
plus f: M ≤ f + max(IB, JB′). Bottoms: b_B ≤ r + 2 − x − B, b_{B′} ≤ r + 2 − y − B′ = m + 2 + 2A − y (t ≤ 1); also
x ≤ n − 2A + m + 1 and y ≤ 2A + m + 1 (b ≥ 1).

*Cost of the proportional choice* I = ⌈K(n − 2A)/n⌉, J = K − I (then 2A·I ≥ (n − 2A)J, so M ≤ f + 2AI):
C ≤ K(m + 2) + (K/n)[(n − 2A)(n − x) + 2A(2A − y)] + n + (m + 1) + (r + 1) + K/4 + 5
  = K(m + 2) + (K/n)[n²/2 + D] + …, with D := (n − 2A)²/2 + 2A² − [(n − 2A)x + 2Ay].

*Area claim: D ≤ 2As in every feasible configuration* (except the single-label sub-cases below, which are cheaper).
- (1) Some point n − 1 − j, j ≤ s, is on a long arc: P1 = [0, x) needs x ≥ n − s, impossible unless 2A ≤ m + 1 + s
  (x ≤ n − 2A + m + 1); P2 = [A, A + x) needs x ≥ n − A − s, impossible unless A ≤ m + 1 + s; N1 needs y ≥ 2A − s;
  N2 = [n − A, n − A + y) needs y ≥ A − s. So y ≥ A − s unless A is small (A ≤ m + 1 + s), and then x ≥ n − A − s (the
  B-only cover, cost ≤ K(m + 2 + A + s) + O(r), small).
- (2) Measure: |P1 ∪ P2| ≤ 2x and |N1 ∪ N2| ≤ A + y (they are [n − 2A, n − 2A + y) and [n − A, n − A + y)), with total
  ≥ n − s: y ≥ n − s − A − 2x.
- (3) If x ≥ (n − 2A)/2: (n − 2A)x ≥ (n − 2A)²/2 and 2Ay ≥ 2A² − 2As by (1), so D ≤ 2As.
- (4) If x < (n − 2A)/2: the point before n − 2A (start of N1), with slack, is on P1 (x ≥ n − 2A − s), on P2
  (x ≥ n − 3A − s), or on N2 wrapping (y ≥ n − A − s, which needs 3A ≥ n − m − 1 − s) (N1 wrapping needs
  n − 2A ≤ m + 1 + s). For A ≤ n/4 − s/2 each of these gives x ≥ (n − 2A)/2 or is impossible (the first one when n ≥ 2s),
  so A > n/4 − s/2 ≥ n/6 (n ≥ 6s), n − 6A < 0, and by (2)
  (n − 2A)x + 2Ay ≥ 2A(n − s − A) + x(n − 6A) ≥ 2A(n − s − A) + (n − 2A)(n − 6A)/2 = (n − 2A)²/2 + 2A² − 2As, i.e. D ≤ 2As.
- If x = 0 (B absent) we are in (4) with y ≥ n − s − A: the B′-only cover has Σb + M ≤ K(r + 2 − y) ≤ K(m + 2 + s + A) + …,
  within the same bound.
So C ≤ K(m + 2) + Kn/2 + Ks + n + m + r + 7 + K/4 (using 2A/n ≤ 1), which is (BB). ∎

(The continuum version — with u = 2A/n, X = x/n, Y = y/n the minimum over the three covers is ≤ n²/4 always, attained at
u = 1/2, X = Y = 1/4 — shows that the lemma has leading slack n²/12 and loses only O(s·n).)

**Applications.**
- (b3) The E1 sub-shape {±2θ, ±3θ}, n odd (3 | n allowed: θ a unit suffices for A+ (2, 3)): short = ±3θ arcs (6 starts,
  λ = L23(m) − 1 ≤ 9) and lift arcs; s ≤ 6(L23 − 1) + 7 ≤ 61. (BB) holds for r ≥ 392 [proved; lowered to r ≥ 138 in Appendix
  D(3)]; for generic A (‖jA‖ ≥ λ + 2, j = 1, …, 4; then s = 1) for r ≥ 34. In a reduced PC model (exact short-arc set per A,
  worst bottoms, minimum over all I of F(I, J)) there is no failure for every r ∈ [92, 700] (worst margin about r²/13.4);
  failures occur only for r ≤ 91. Below, cells C6 and C14 (Section 4.4).
- (2, 3, 6) The shape ±{2θ, 3θ, 6θ}, n odd, 3 ∤ n, all three classes with edge labels: Theorem A+ caps ±3θ (L23 − 1) and
  ±6θ (L13 − 1: the pair (2θ, 6θ) is a (1, 3) pair of units with bulk 6θ); short = those and the lifts, s ≤ 6·9 + 12·4 + 7.
  (BB) holds for r ≥ 680; the reduced model (with the 12 ±6θ starts) has no failure for every r ∈ [92, 700]. This threshold
  is lowered to every odd n ≥ 383 by Theorem C6h (§C.11) and to every odd n ≥ 131 in Appendix D(4); below it, cell C6′.
  Sub-shapes: {2, 3} = (b3); {2, 6} = Lemma B2 in ψ = 2θ (ψ a unit, 6θ = 3ψ); {3, 6} = the odd core in ψ′ = 3θ (Theorem
  Ta). For 3 | n see §4.

**4. 3 | n (n odd).**

**Lemma E6-3.** Let n be odd, 3 | n, N = n/3, and let g, h be labels with gcd(g, n) = 3 and h ≡ ±2g (mod n) (so
gcd(h, n) = 3), with any bottoms. Then C(F) ≤ T + n − r for every r ≥ 19 (m ≤ 3). [proved; arithmetic verified by
computer]
*Proof.* g generates 3Z/n (of order N, N odd). F = 1×g + y×h + 2×u, y = (N − 1)/2, u any label with 3 ∤ u (one exists: the
image of Q on Z/3 is connected). In g-coordinates the g, h-sums are i ± 2k (i ∈ {0, 1}, k ≤ y), an interval of length
2y + 2 = N + 1 ≥ N, so all of 3Z/n; {0, u, 2u} meets the three cosets. k = (N + 5)/2 copies, each b + d ≤ r + 1, M ≤ kr:
C ≤ k(r + 1) + ⌈(k + 1)r/n⌉, which is ≤ T + n − r for every r ∈ [19, 4000] and every odd n ≡ 0 (mod 3) with m ≤ 3, and
for all larger r since the leading cost is about r²/6. ∎

*Use.* For ±{2θ, 3θ, 6θ} with 3 | n and both a ±3θ and a ±6θ label (6θ = 2·3θ): closed by E6-3 for r ≥ 19. Without ±6θ:
{2, 3} = (b3) (Lemma BB). Without ±3θ: {2, 6}, where the ±6θ class has gcd 3 and ψ = 2θ is a unit: Lemma B2 in ψ with the
gcd-3 cap (m ≤ 1, λ = LG − 1 ≤ 2). Without ±2θ: {3, 6}: E6-3.

**Theorem Ta′ (the odd core with arbitrary helpers, 3 | n).** Theorem Ta holds for odd n with 3 | n: odd core, m ≤ 3,
arbitrary non-core helpers (including gcd-3, gcd-n/3 and coset helpers), with the additional leaf LN3-odd below. [proved
for r ≥ 121, i.e. n ≥ 123; r ∈ [27, 58], n = 45, …, 111 and n = 117 by cell C2, verified by computer; r ∈ {115, 116, 121,
122} has no odd n ≡ 0 (mod 3) with m ≤ 3]

*Proof.* Theorem Ta used 3 ∤ n only in its helper analysis (§C.2, §4: every helper a unit, relations in 𝒞). For 3 | n:
V2a forces the helpers h_1 = n − A − 1, h_2 = n − 2A − 1, and V2b forces A − 1, n − A − 1. Modulo 3 (A a unit),
V2a: h_1 ≡ −A − 1, h_2 ≡ A − 1; V2b: A − 1, −A − 1. Exactly one forced helper is ≡ 0 (mod 3). The other is ≢ 0 (mod 3),
and it is a unit unless its gcd with n is n/3 (gcd ≥ 5 in [4, n/4] is removed by GP(N)); the case of gcd n/3 occurs only
for 9 ∤ n and gives the leaf LN3-odd below. A unit helper h ≡ cA must be related to the units A and B′ ≡ −2A by a relation
in 𝒞 or a (3, 3) coset relation (the only non-coprime short relation for odd n).
- Coset relations cannot occur: (h ≡ ±A + kn/3 and qh ≡ p(−2A)) gives 3(±q + 2p)A ≡ 0, so ±q + 2p ≡ 0 modulo n/3, hence
  ±q + 2p = 0 and qkn/3 ≡ 0, so 3 | q, q = 3 and 2p = ∓3, impossible; (h ≡ cA with c ∈ 𝒞 and h ≡ ±2A + kn/3) gives
  3(c ∓ 2) ≡ 0, so c = ±2 and k = 0; both cosets give 3(±1 ± 2) ≡ 0 (mod n), impossible for n > 9.
- So c ∈ 𝒞 and −c/2 ∈ 𝒞: c ∈ {±1, ±2, ±3, ±2/3}.
- V2a, A ≡ 2 (mod 3), h = h_2: (c + 2)A ≡ −1. c = 2 gives 4A ≡ −1, A = (n − 1)/4 (LQ); c = −3 gives A = 1, but A ≡ 1, excluded;
  c = 1 gives 3A ≡ −1, excluded (3 | n); c = 3 gives 5A ≡ −1, so 5A + 1 ≡ 0 (mod 3) and A ≡ 1, excluded; c = ±2/3 gives
  8A ≡ −3 or 4A ≡ −3, so 3 | A, excluded; c = −1, −2 are excluded. A ≡ 1, h = h_1: (c + 1)A ≡ −1. c = 1 gives
  A = (n − 1)/2, impossible in V2a (τ_A = m + 2A + 3 = r + 2 > r + 1); c = −2 gives A = 1 (LS); c = 2 gives 3A ≡ −1,
  excluded; c = 3 gives A = (n − 1)/4 ≡ 2 (mod 3), excluded; c = −3 gives A = (n + 1)/2, excluded; c = ±2/3 excluded.
- V2b, A ≡ 1, h = n − A − 1: c = 1 gives A = (n − 1)/2 (LH = L8); c = −2 gives A = 1 ((q1) gives δ_A ≤ A + 3 = 4: LS);
  the others are excluded as above. A ≡ 2, h = A − 1: (1 − c)A ≡ 1. c = 3 gives A = (n − 1)/2, but that is ≡ 1, excluded;
  c = −3 gives 4A ≡ 1, A = (n + 1)/4 ≡ 1, excluded; c = ±1, ±2, ±2/3 are excluded (3 | n, or A ∉ [1, (n − 1)/2]).
- P1 (split arc) is closed by L2* without helpers; LQ, LS, LH use only A, B′ and ±θ labels (no use of 3 ∤ n).
- **Leaf LN3-odd** (k = n/3; m ≤ 1). Four families: V2a with A = k − 1 (helper 2k), V2a with A = (k − 1)/2 (helper 2k), V2b
  with A = k − 1 (helper 2k), V2b with A = k + 1 (helper k). Cover (k − 1)×d + 2×g with g ∈ {k, 2k} the helper and d = A
  (V2a) or B′ (V2b); C ≤ (k − 1)(m + A + 3 + d) + 2(r + 1) + ⌈(M + r)/n⌉ ≤ TGT for every odd k. ∎

*Consequence.* E3 (shape ±{θ, 2θ, 3θ}, 3 | n, the gcd-3 class ±3θ capped by LG − 1 ≤ 2, m ≤ 1) at generic A (‖jA‖ ≥ 4,
j ≤ 4) is closed for r ≥ 121 by the short-arc lemma (with 2 in place of 9) and Theorem Ta′; its sub-shapes are {1, 3}: Lemma
B2 with λ = LG − 1 (s ≤ 16; r ≥ 202), and {2, 3}: Lemma BB. Non-generic E3 is treated in §C.14 (and cell C15 for
r ∈ [26, 141]).

**5. Coset labels and gcd-n/3 labels.** Let n be odd, 3 | n, N = n/3.

**Lemma CS (coset).** If there are labels α, γ with γ ≡ ±α + kn/3 (k ∈ {1, 2}) and a unit label β with l_β ≥ 11, then
C ≤ T + n − r for r ≥ 19. [proved; arithmetic verified by computer]
F = (N − 1)×β + 2×α + 2×γ. The sub-multiset sums of {α, α, γ, γ} contain a full ⟨n/3⟩-coset (γ ≡ α + kn/3: 2α, α + γ, 2γ;
γ ≡ −α + kn/3: 0, α + γ, 2α + 2γ), and iβ, i ≤ N − 1, meets every class of Z/n modulo ⟨n/3⟩ ≅ Z/N. With τ_β ≤ r + 2 − l_β:
C ≤ (N − 1)(r + 2 − l_β) + 4(r + 1) + ⌈(N + 4)r/n⌉. The least l_β that works is ≤ 11 for every r ∈ [19, 5000] (≤ 9, 8, 7, 6
for m = 0, …, 3 once r ≥ 100).

**Lemma CS′ (gcd n/3).** If g ∈ {n/3, 2n/3} lies in D and β is any unit label (at its worst bottom), F = (N − 1)×β + 2×g
closes for every r when m ≥ 2; m = 1 needs l_g ≥ 3; m = 0 needs l_g of order r/6 (for r < 1000 the needed l_g is up to
0.29r), or a cheap β (cost (N − 1)(r + 2 − l_β)). [arithmetic verified by computer] The remaining gcd-n/3 configurations are
closed by the counting step of §C.6.

**6. The family A ≤ 9.** Non-generic A means ‖jA‖ ≤ 9 for some j ≤ 4, i.e. A ≤ 9, A ≥ (n − 9)/2, A ≈ n/3 or A ≈ n/4. The
cases A ≥ (n − 9)/2 (‖2A‖ ≤ 9), A ≈ n/3 (the valley V2) and A ≈ n/4 are Theorems H9, V2 and Q4 (§C.7, §C.8).

**Family A ≤ 9 (odd n): closed for r ≥ 91.** [proved; arithmetic verified by computer] With A small, the A′ arc has length
≤ m + 1 + A and the B′ arcs ≤ m + 1 + 2A (b ≥ 1), the ±3θ arcs ≤ 9; all of these lie in [n − 3A, n + 2A + m + 10) ∪
[0, 2A + 9). For n ≥ 5A + 12 one of the points n − 3A − 1, n − 3A − 2 is covered by A (x_A ≥ n − 3A − 1) or by B from 0 or
A (x_B ≥ n − 4A − 1). Then b_A ≤ m + 3 + 2A, with the cover (n − 1)×A and C ≤ (n − 1)(m + 3 + 3A) + A + 2; or
b_B ≤ m + 3 + 2A, with ((n + 1)/2)×B and a fill (a ±θ or ±3θ label; (n + 1)/2 copies so that either fill sign works),
C ≤ K(m + 3 + 4A) + (r + 1) + ⌈(2AK + 2r)/n⌉. Both are ≤ T + n − r for r ≥ 91 (all A ≤ 9, m ≤ 3, r ≤ 3000; leading margin
n²/3 − O(n)).

*PC-model runs on non-generic A* [verified by computer]: E1 (m ≤ 3) with no failing (n, A) for every r ∈ [101, 133] (worst
margin 435 at r = 103, always at A = (n − 1)/3 or (n − 2)/3 with a ±3θ label of value 1 or 2), and E3 (m ≤ 1, 3 | n
included) for every r ∈ [101, 141]; for r ∈ [26, 100] all A are covered by the E1/E3 cells.

---------------------------------------------------------------------------------------------------------------

### C.4 Lemma B2: the slack per m

This section computes the slack s(m) of Lemma B2 including lifts. The short union per start is the longest arc there:
- non-lift ±3θ labels: ≤ λ(m) = L13(m) − 1 = 4, 3, 2, 1 (Theorem A+, r ≥ 26);
- lifts ρ + n ≡ ±3θ: ≤ m + 1 − ρ ≤ m (none at m = 0); so per start ≤ max(λ(m), m) = 4, 3, 2, 3;
- A + n (needs A ≤ m): ≤ m + 1 − A ≤ 3, starting at 0, which is already a ±3θ start; 2n − A > r is impossible;
- plus the missed point.
Hence s(m) ≤ 6·max(λ(m), m) + 4 = 28, 22, 16, 22 (m = 0, …, 3); the +3 for A + n is slack, so 6·max(λ(m), m) + 1 is also
valid. [proved]

*Closed form* (S1′ and L2* with slack, worst unit A) [verified by computer, two programs, every r ∈ [19, 20000], exact
maximum over A for r ≤ 2000 and A(n − A) ≤ (n² − 1)/4 beyond]:

| s | last failing r (all odd n) | (3 ∤ n) |
|---|---|---|
| 6λ(m) + 4 | 345 (m = 0) | 343 |
| uniform 28 | 360 (m = 3) | 358 |
| per-m 6·max(λ(m), m) + 4 | 345 (m = 0; m = 3: 288) | 343 |
| 6·max(λ(m), m) + 1 + m | 309 | 307 |

The margin is quadratic in n with leading coefficient 1/12 for each fixed m ∈ {0, …, 3}, so "last failure" is final (by
hand the margin is ≥ n²/12 − n[(m + 2 + s) + 1/4 − (2m + 4)/3] − O(1)).

**Result.** Lemma B2 holds by hand for every r ≥ 346, including the lifts (at m = 3 the last failure is 288). With cell C5
(r ∈ [57, 345]) there is no gap. The threshold is lowered to every r ≥ 172 in Appendix D(1).

---------------------------------------------------------------------------------------------------------------

### C.5 The even thin strip: relation table, reduction to shapes, Lemma T6, Theorem Ta-even, LN3, E1-even

**1. Even-n relation table at m ≤ 3** [verified by computer, two programs]. For even n (2n > r + 3, 3n > 2r − 6,
m = r − n ≤ 3), every c ∈ [2, n − 2] (γ = cα, α a unit label, γ any label), core-related c removed (units ±1 + N; gcd 2: ±2,
and ±(N + 1) if N is odd; c = N), the exact two-label K and the crude count C = K(r + 1) + ⌈(K + 1)r/n⌉ were compared with
T + n − r. Every failing c is typed by an exact congruence modulo n:
- For r ∈ [26, 1200] every failure is one of: (U) c ≡ ±3 or 3c ≡ ±1 (unit rate 3); (G2) 3c ≡ ±2 (mod n), gcd 2 (untwisted
  only: 3c ≡ ±2 + N never fails); and, only for 3 | n and m ≤ 1: the coset 3c ≡ ±3 (units, c ≢ ±1), gcd-3 γ with c ≡ ±3 or
  3c ≡ ±3, gcd-n/3 γ (3c ≡ 0). There is no untyped failure. The twisted relations c ≡ ±3 + N, ±3⁻¹ + N (units, 4 | n) and
  3c ≡ ±2 + N (gcd 2) never fail for r ≥ 26.
- For r ∈ [19, 25] there are 14 extra failures (rate-4/5 types): r = 19, n = 18, c = ±4; r = 22, n = 22, c = ±4, ±5, ±6,
  ±9; r = 24, 25, n = 24, c = ±10 = ∓2 + N.
So for r ≥ 26 the even thin strip has only untwisted rate-3 relations (and the 3 | n, m ≤ 1 types).

**2. Reduction to shapes, even n, r ≥ 26** [proved; also verified by computer]. Setting: case L, n = d_1 even, 3n > 2r − 6,
m ≤ 3, not S′, no label with gcd in [4, n/4] (GPN), N := n/2 ∉ D (Lemma H), gcd-3 and gcd-n/3 labels only if 3 | n and m ≤ 1
(A(ii)), gcd-2 labels pairwise ≡ ± (Lemma E), and every pair (unit α, label γ) core-related or of a type in §1 (otherwise
closed by the relation tables for r ≤ 1200 and by Proposition U for r ≥ 168).
- A unit label exists unless 3 | n and m ≤ 1: Q connected forces an odd edge label (even steps keep the parity in Z/n), and
  an odd label has odd gcd, i.e. 1, 3, n/3 or in [4, n/4] (the gcd N is removed by Lemma H).
- The maximal compatible class sets are listed in Lemma 5.2 (proof in §E.2). In the form used here (3 ∤ n or m ≥ 2):

| maximal shape | n | status |
|---|---|---|
| ±{θ, θ + N} (θ + N of gcd 2) | n ≡ 2 (mod 4) | core (Theorem TW) |
| ±{θ, θ + N, 2θ} | 4 \| n | core (TW / OE) |
| ±{θ, 2θ} | n ≡ 2 (mod 4) and 3 \| n (maximal only for 3 \| n) | core (OE) |
| ±{θ, 2θ, 3θ} | all even n | E1-even (§4) |
| ±{2θ, 3θ, 3θ + N} (twisted) | 4 \| n | Lemma T6 when 3θ, 3θ + N and 2θ are all present; otherwise ±{2θ, 3θ} ⊂ E1, ±{2, 3}(θ + N) ⊂ E1 (3(θ + N) ≡ 3θ + N, 2(θ + N) ≡ 2θ), or ±{3θ, 3θ + N} (TW core in α = 3θ) |
| ±{θ, 3θ, 9θ} | n = 26, 28 only (27 ≡ ±1) | r ∈ [26, 31]: exhaustive (Section 6.1(F)) |

  With 3 | n and m ≤ 1 more maximal sets appear (coset units θ ± n/3, gcd-3 and gcd-n/3 labels; e.g. n = 48:
  {1, 2, 3, 15, 16}); this "E3-even" part is reduced in §C.10.

**Lemma T6 (twisted shape).** Let 4 | n, θ a unit, and labels e ≡ ±2θ, a ≡ ±3θ, a′ ≡ ±(3θ + N) (any signs, any bottoms;
only τ ≤ r + 1 is used). Then F = 2·e + y·a + 1·a′, y = ⌈(N + 6)/3⌉, covers Z/n and closes for every r ≥ 29 (closed form),
and for r ∈ [20, 28] with the exact least y; it fails only at r = 19 (n = 16). [proved; coverage and bound also verified
by computer]
*Proof.* Take the signs e = 2θ, a = 3θ (otherwise replace θ by −θ and/or reflect: −2i + 3k also covers an interval). In
θ-positions the sums of 2e + ya contain I = [4, 3y] (x ≡ 0: k = x/3; x ≡ 2: i = 1; x ≡ 1: i = 2, x ≥ 4), and −2i + 3k
contains [0, 3y − 4]; so in all cases an integer interval I of length ≥ 3y − 3 ≥ N + 3. a′ adds I ± 3 + N (Nθ ≡ N, θ odd).
I ∪ (I ± 3 + N) contains an integer interval of length ≥ |I| + N − 3 ≥ 2N = n, hence all of Z/n. K = y + 3 copies and
C ≤ K(r + 1) + ⌈(K + 1)r/n⌉ ≤ T + n − r for every r ≥ 29 (verified for r ≤ 3000; the leading cost is r²/6 against r²/3, so
the inequality, quadratic in r with positive leading coefficient, holds for all larger r). Coverage was checked exactly
for every n ≡ 0 (mod 4) up to 300, every unit θ and all 8 sign choices (36,896 cases). ∎

So the twisted shapes are closed: for r ≥ 26 the even thin strip with 3 ∤ n or m ≥ 2 is exactly "labels ⊂ ±{θ, 2θ, 3θ}"
(and, for n = 26, 28, ±{θ, 3θ, 9θ}).

**3. Theorem Ta-even (even core with arbitrary non-core helpers).**

*Setting.* Case L, n = d_1 even, 3n > 2r − 6, m ≤ 3, edge labels ≡ ±θ, ±2θ (both classes), N ∉ D, helpers (l = 0)
arbitrary, r ≥ 26. A ∈ [1, n/2) is the (odd) representative of θ; B = 2A, A′ = n − A, B′ = n − 2A (even).

*Step 0 (which helpers survive the reduction)* [proved]. Every label lies in one maximal shape of §2 containing θ and 2θ:
±{θ, θ + N, 2θ} (then all labels are TW classes: Theorem TW) or ±{θ, 2θ, 3θ}. So a non-core helper is ≡ ±3θ, except for
3 | n, m ≤ 1 (gcd-3, gcd-n/3 and coset labels). Anything else is closed by GPN, A(ii), E, H, the relation tables
(r ≤ 1200) or Proposition U (r ≥ 168), or is a TW profile.

*Step 1 (where OE uses core helpers).* As for Theorem Ta, "helpers are core" enters Theorem OE's table only at P1 (ε at
seam_A: helpers n − A − 1, n − 1; ε at seam_0: helpers A − 1, n − 1; in both δ_A, δ_{A′} ≤ 3), P2 = V2a ((q1), δ_A = A + 3,
t_A = 1, helpers n − A − 1, n − 2A − 1) and P3 = V2b ((q1), δ_{B′} = A + 3, t_{B′} = 1, helpers A − 1, n − A − 1).

*Step 2 (parity does the closure work)* [proved]. For n even and A odd, n − A − 1 and A − 1 are even. An even label has
gcd 2 (then ≡ ±B′ by Lemma E, as B′ is present), or is N (Lemma H), or has gcd n/3 (3 | n, m ≤ 1), or gcd in [4, n/4] (GPN).
- P1 → leaf L2* (n − A copies of A, A − 1 copies of A′; parity-free; n ≥ 33).
- P2 (V2a): n − A − 1 ≡ +2A ⟺ A = (n − 1)/3 (then n − 2A − 1 = A, helper B: OE leaf L5); n − A − 1 ≡ −2A ⟺ A = 1 (then the
  other helper n − 3 ≡ −3θ is an admissible rate-3 helper; leaf LS: b_1 ≤ m + 4, and (n − 1)·1 costs (n − 1)(m + 5) + 2 ≤
  T + n − r for r ≥ 16); n − A − 1 = N ⟺ A = N − 1 (Lemma H); n − A − 1 ∈ {n/3, 2n/3} ⟺ A = n/3 − 1 (3 | n, m ≤ 1; then the
  other helper n/3 + 1 is a coset unit, 3(n/3 + 1) ≡ 3 ≡ −3A): leaf LN3 below.
- P3 (V2b): A − 1 ≡ ±2A ⟺ A = (n + 1)/3 (A − 1 ≡ −2A; +2A gives A ≡ −1, impossible); n − A − 1 ≡ ±2A ⟺ A ∈ {1, (n − 1)/3};
  these are incompatible for n > 4. Mixed with gcd n/3: A − 1 ∈ {n/3, 2n/3} gives A = n/3 + 1, and then
  n − A − 1 = 2n/3 − 2 ≢ ±(2n/3 + 2); n − A − 1 ∈ {n/3, 2n/3} gives A = n/3 − 1, and then A − 1 = n/3 − 2 ≢ ±(2n/3 − 2)
  (n > 12). N: A = N − 1 (Lemma H). So P3 is void.

**Leaf LN3.** Let n = 3k be even, A = k − 1 a unit, b_A ≤ m + A + 3, and a label g ∈ {k, 2k} (gcd n/3). Cover: k − 1 copies
of A and 2 copies of g. Since A ≡ −1 (mod k), iA (i ≤ k − 1) hits every class modulo k, and g generates kZ/n, so all of Z/n
is covered. M ≤ (k − 1)² + 4k and 2b_g + 2g ≤ 2(r + 1), so C ≤ 2k² + (m + 5)k + m + 1 + ⌈k/3 + 2⌉, against a target
≥ 3k² + 2km + 4k + (m² + m − 2)/3: it holds for k ≥ 4 (every r ≥ 19). [proved]

**Theorem Ta-even.** In the setting above, C(F) ≤ T + n − r for some F. [proved for every r ≥ 100, given Theorem OE's case
table and leaves (§B.13, §B.14: leaves proved for r ≥ 63) and the reduction (relation tables for r ≤ 1200, Proposition U
for r ≥ 168); L2* needs n ≥ 33, LS and LN3 every r ≥ 19; below: cell C3, r ∈ [24, 35], and even n ∈ [36, 104] in the PC
model, verified by computer]

(In the PC model with the leaves of OE, L2*, LS, LN3 and a flag for helpers closed by Step 0, every feasible pattern lands in
a leaf for every r ∈ [36, 101]; the flag is needed for 117 to 410 patterns per r, and LN3 at r = 36, 37, 42, 43, 54, 55
(n = 36, 42, 54, A = n/3 − 1).)

**4. E1-even (labels ⊂ ±{θ, 2θ, 3θ}, some ±3θ edge label).**

*4.0 Caps* [proved, from Theorem A+]. If some ±θ label is in D (edge label or helper), A+ (1, 3) (α that label, γ a ±3θ
label, bulk γ) caps every ±3θ label at l ≤ L13 − 1 = 4 − m (r ≥ 26; for 3 | n, m ≤ 1, the gcd-3 form gives the cap
LG − 1 = 2 − m ≤ 4 − m). If no ±θ label is in D, A+ (2, 3)-even caps ±3θ at L23 − 1 ≤ 9 (this needs a ±2θ label; otherwise
all edge labels are ±3θ: class S′, leaf S2L). Write c for the cap.

*4.1 Generalised PC.* Lemma PC holds for steps |j| ≤ 3 (§C.13): a ±3θ label with l edges has three arcs of length l
(starts 0, A, 2A for +3θ; n − 3A, n − 2A, n − A for −3θ); all arcs together miss at most one point.

*4.2 Generic A (both ±θ and ±2θ edge labels)* [proved]. Call A generic if ‖jA‖ ≥ c + 2 for j = 1, …, 4. For every core
start c_0 ∈ {0, A, n − 2A, n − A} and every ±3θ start s, c_0 − s ∈ {0, ±A, …, ±4A}, so a ±3θ arc (length ≤ c) covers
neither the key point c_0 − 1 nor its neighbour c_0 − 2. Hence each key point (and, for the missed one, its neighbour) is
covered by a core arc, and OE's table runs verbatim with the ±3θ labels in the role of helpers: generic A is closed by
Theorem Ta-even (r ≥ 100). (With a ±θ label, generic needs only ‖jA‖ ≥ 6.)

*4.3 Edge classes {±θ, ±3θ} only, a ±θ label present* [proved; closed form also verified by computer]. Let A ≥ 4 (so the
±θ labels are A, A′ < n; A ≤ 3 is non-generic, in the cells). The six ±3θ arcs cover ≤ 6c points, so the two θ-arcs
[0, l_A) and [n − A, n − A + l_{A′}) miss at most g := 6c + 1 = 6(4 − m) + 1 points. Either one θ-arc alone has length ≥ n − g
(single (n − 1)·A or (n − 1)·A′ with b + d ≤ m + 2 + g: cost ≤ (n − 1)(m + 2 + g) + 2), or, with g_1 = (n − A − l_A)⁺ and
g_2 = (A − l_{A′})⁺, g_1 + g_2 ≤ g and b_A ≤ m + 2 + g_1, b_{A′} ≤ m + 2 + g_2 (Prefix Lemma, b ≤ r + 2 − l − d). The L2*
cover (n − A copies of A, A − 1 of A′, M ≤ A(n − A)) gives
C ≤ (n − 1)(m + 2) + (n − A)(A + g) + ⌈·⌉ ≤ (n − 1)(m + 2) + (n + g)²/4 + n/4 + 3, i.e. (n − A)(A + g) ≤ ((n + g)/2)².
This closes for n ≥ 172 (m = 0), 137 (m = 1), 102 (m = 2), 66 (m = 3) (exact worst A for every n ≤ 4000; by hand the
inequality is n²/12 − n(g/2 + m/3 + 1) − O(g²) ≥ 0). Below these thresholds: cell C8.

*4.4 Cases treated elsewhere.* (i) Non-generic A with ±θ and ±2θ edges (A ≤ 5, A ∈ {N − 1, N − 2}, A = (n + e)/3,
(n + e)/4 with |e| ≤ 5, containing the valley V2): §C.7 (V2) and §C.8 (Q4, S9e, H9). (ii) Edge classes {±2θ, ±3θ}: Lemma
BB-even (§C.6 and Appendix D(3)). (iii) 3 | n, m ≤ 1: §C.6 and §C.10.

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------


### C.6 Lemma BB-even; 3 | n, m ≤ 1: X1, X2, E3′, unit cliques, the counting step

**1. Lemma BB-even (edge classes {±2θ, ±3θ}, n even).**

*Setting.* Case L, n = d_1 even, m ≤ 3, θ a unit with (odd) representative A ∈ [1, n/2), B = 2A, B′ = n − 2A (both of gcd
2); every edge label is ≡ ±2θ or ±3θ and both classes carry edges; labels ≡ ±θ, if any, are helpers. This is the {2, 3}
sub-shape of E1-even; it also contains the twisted ±{2θ, 3θ + N} (put θ′ = θ + N: 2θ′ ≡ 2θ, 3θ′ ≡ 3θ + N) and the E3-even
{2, 3} sub-shape (3 | n, ±3θ of gcd 3).

*Caps* (Theorem A+, r ≥ 26, even form). Every ±3θ label has l ≤ λ: mode 0 (no ±θ label in D): λ = L23(m) − 1 = 9, 8, 8, 7;
mode 1 (some ±θ label in D, a helper): λ = L13(m) − 1 = 4 − m.

*Short union.* Long arcs: B (starts 0, A; length x = l_B, 0 if B ∉ D) and B′ (starts −2A, −A; length y). Short: the ±3θ
arcs (6 starts, length ≤ λ) and the lift arcs ρ + n (1 ≤ ρ ≤ m, ρ ≡ ±2θ or ±3θ: ≤ 3 starts, length ≤ m + 1 − ρ).
σ ≤ 6λ + 3m(m + 1)/2. Put s′ := σ + 2 (one point may be missed by PC, and s′ + 1 consecutive points are used). PC holds for
|j| ≤ 3 < n/2 (§C.13).

*Cover.* F(I, J) = I×B + J×B′ + 1×f with I + J = K := n/2 − 1 and f any odd label (one exists: a ±3θ edge label is odd,
since A is odd and n even). In θ-coordinates the B/B′ sums are 2k, k ∈ [−J, I]: N = n/2 consecutive values of k, so all of
2Z/n, and f + 2Z/n is the odd coset. Least representatives kB or |k|B′ (+f): M ≤ f + max(IB, JB′) ≤ r + max(…). (Even n
needs one copy fewer than odd n, K = n/2 − 1 against (n + 1)/2, and the fill need not be ±3θ.)

*Cost.* b_B ≤ r + 2 − x − B = m + 2 + (n − 2A − x) and b_{B′} ≤ m + 2 + 2A − y (t ≤ 1). With I = K(n − 2A)/n + η,
η ∈ (−1, 1), choosing floor or ceiling so that η(b_B − b_{B′}) ≤ 0, and max(IB, JB′) ≤ K·2A(n − 2A)/n + n:
C ≤ K(m + 2) + (K/n)(n²/2 + D) + n + (r + 1) + ⌈(2r + Kn/4 + n)/n⌉, with D := (n − 2A)²/2 + 2A² − (n − 2A)x − 2Ay.
The area claim D ≤ 2As′ of Lemma BB (§C.3, steps (1)–(4), with s′ + 1 consecutive points, j ≤ s′, in step (1)) is
parity-free: (1) one of the points n − 1 − j, j ≤ s′, is on a long arc, so y ≥ A − s′, or A ≤ m + 1 + s′ and x ≥ n − A − s′
(B-only cover, cost ≤ K(m + 2 + A + s′) + O(r)); (2) y ≥ n − s′ − A − 2x; (3) if x ≥ (n − 2A)/2 then D ≤ 2As′ by (1); (4) if
x < (n − 2A)/2, the point before n − 2A (with slack s′) is reached by P1 (x ≥ n − 2A − s′), P2 (x ≥ n − 3A − s′), N2 wrapping
(y ≥ n − A − s′, which needs 3A ≥ n − m − 1 − s′) or N1 wrapping (which needs 2A ≥ n − m − 1 − s′); each forces
A > n/4 − s′/2 ≥ n/6 (n ≥ 6s′), and then (2) gives (n − 2A)x + 2Ay ≥ 2A(n − s′ − A) + (n − 2A)(n − 6A)/2, i.e. D ≤ 2As′.
If y = 0 (B′ ∉ D), the B-only ladder with the fill costs K(m + 2 + n/2 + s′), inside the same bound; if x = 0, the B′-only
cover has Σb + M ≤ K(r + 2 − y) ≤ K(m + 2 + A + s′). So, with 2A < n and 2r/n ≤ 2.3,
  (BB-even) C ≤ (n/2 − 1)(m + 9/4 + n/2 + s′) + n + r + 6 ≤ T + n − r, and n ≥ 6s′.

*Arithmetic* [inequality proved; evaluated by computer for every r ≤ 6000, then the leading term r²/12 > 0]. With the
per-m s′, mode 0 holds for every r ≥ 382 and mode 1 (s′ ≤ 26) for every r ≥ 169; with the uniform s′ = 62, for r ≥ 385.
These thresholds are lowered in Appendix D(3) to every r ≥ 125 (mode 0) and r ≥ 65 (mode 1).

*Reduced model* [verified by computer] (exact short-arc set per (n, A) including the lift arcs, PC with at most one miss,
for each x the least feasible y, worst bottoms b = r + 2 − l − d, minimum over all I of F(I, J)): mode 0 has no failing
configuration for every r ∈ [72, 1110] (worst margins 9 at r = 72, 237, 2121, 10887, 77187 at r = 100, 200, 400, 1000;
always x = 0 and B′ ≈ 8–12, i.e. no B label and A ≈ n/2 − 4) and fails for r ≤ 71; mode 1 has no failure for every
r ∈ [35, 200]. In the PC model (no ±θ class at all, adversarial fill among the ±3θ units), even n: no failing (n, A) for
every r ∈ [26, 71] (worst margin 19).

**Lemma BB-even (statement).** In the setting above the target holds for every r ≥ 26: by hand for r ≥ 382 (r ≥ 169 if a
±θ label is present; lowered in Appendix D(3)), by the reduced model for r ∈ [72, 1110], and in the PC model for
r ∈ [26, 71]; r ∈ [19, 25] (where Theorem A+ is not available) by the uncapped E1-even run (cell C1). Inputs: PC
(|j| ≤ 3), the A+ caps, the Prefix Lemma bottoms, and the shape reduction of §C.5.

**2. 3 | n, m ≤ 1: relation list, three closing covers, unit cliques.**

Notation: N := n/3, N′ := n/2 (n even). Labels have gcd ∈ {1, 2, 3, n/3} (others: GPN for gcd in [4, n/4], Lemma H for
n/2; n ≥ 24). l_{n+1} ≤ 1 (m = 1: l = r + 1 + t − b − (n + 1) = 1 + t − b). Crude count of a K-copy cover:
C ≤ K(r + 1) + ⌈(K + 1)r/n⌉ (only τ ≤ r + 1 and M ≤ Kr are used).

*2.1 Relation list* [verified by computer, every r ∈ [26, 1200], 3 | n, m ≤ 1, both parities]. The exact pair count
K_pair(n, a, b) (min x + y with {ia + jb : i ≤ x, j ≤ y} = Z/n; validated against the two-label program of §C.5 on all
10,742 pairs with n ∈ [20, 150]) was computed; a pair *fails* if its crude count exceeds T + n − r. Every failing pair is
typed:

| pair | failing ratios c = γ/α (α = 1 after scaling by a unit) | count |
|---|---|---|
| unit, unit | core (n odd: ±2, ±1/2; n even: ±(1 + N′) with 4 \| n) or the coset c ≡ ±1 (mod N) | 1568 + 390 core, 2090 coset |
| unit, gcd 3 | ±3; ±3/2 (n odd); c ≡ ±1 (mod N) with 3 \| c ("gcd-3 coset", only 3 ∤ N) | 1566, 784, 1042 |
| unit, gcd 2 | ±2, ±(1 + N′) (N′ odd): core only | 782 + 392 |
| gcd 2 (e = 2 after scaling), gcd 3 (no unit needed) | h ≡ ±3θ with 2θ ≡ 2, i.e. h ∈ ±{3, 3 + N′} | 1172 |

There is no untyped failure. For r > 1200 the list rests on Proposition U and the treatment of pairs without a unit
(§B.8).

*2.2 Three covers that close at any bottoms* [proved; arithmetic verified by computer for every r ∈ [26, 5000]].
- **X1** (n even: a gcd-2 label e and a coset pair α, γ ≡ ±α + kN, γ a unit or of gcd 3). F = (N/2 − 1)×e + 3×α + 2×γ. The
  sub-multiset sums of {α, α, α, γ, γ} contain two full ⟨N⟩-cosets c_0 + ⟨N⟩ and c_0 + α + ⟨N⟩ (γ ≡ α + kN: c_0 = 2α, via
  2α, α + γ, 2γ and 3α, 2α + γ, α + 2γ; γ ≡ −α + kN: c_0 = 0, via 0, α + γ, 2α + 2γ and α, 2α + γ, 3α + 2γ). Modulo N (N even),
  e = 2u (u a unit) has order N/2, so je (j < N/2) runs over 2Z/N, and α is odd modulo N: all of Z/n. K = N/2 + 4.
- **X2** (n even: a gcd-2 label e, a gcd-n/3 label g and any odd label w). F = (N/2 − 1)×e + 1×w + 2×g; {0, g, 2g} = ⟨N⟩.
  K = N/2 + 2.
- **Lemma E3′** (two gcd-3 labels h, h′ with h′ ≢ ±h). In 3Z/n ≅ Z/N, h = 3u and h′ = 3u′ (u, u′ units modulo N),
  c = u′/u ≢ 0, ±1 (mod N). Case U of Theorem S as in Lemma E: c′ − 1 copies of h and ⌈N/c′⌉ − 1 of h′
  (c′ = min(c, N − c) ∈ [2, N/2]) cover 3Z/n; add 2 copies of any label w ≢ 0 (mod 3) (one exists: otherwise every
  difference is ≡ 0 (mod 3) and H is not connected). K ≤ c′ + N/c′ + 1 ≤ N/2 + 3.
All three crude counts are ≤ T + n − r for every r ∈ [26, 5000] (leading r²/6 against r²/3, so also beyond). So there are
at most two gcd-3 labels (±h), and for n even no gcd-2 label occurs next to a coset pair or a gcd-n/3 label.

*2.3 Unit cliques* [proved for N ≥ 10; verified by computer for every r ∈ [26, 1200]]. Let S be the set of unit residues of
labels. Every ratio y/x (x, y ∈ S) is in the unit row of 2.1. Reduce modulo N: core ratios go to ±2, ±1/2 (odd) or
±(1 + N/2) (even), coset ratios to ±1. For N ≥ 10 these are distinct modulo N and 4 ≢ ±1, ±2, ±1/2, so the image S̄ lies in at
most two ±classes {±u, ±2u} (odd) or {±u, ±u(1 + N/2)} (even). If both classes occur, every cross ratio is ≡ ±2 (resp.
±(1 + N/2)) modulo N and hence exactly the core ratio modulo n, so each element over ±u determines the elements over the
other class: |S| ≤ 4, and there is no coset pair inside S. If only one class occurs, S ⊂ {±u(1 + kN)}: |S| ≤ 6. So
|S| ≤ 6 always, and a unit coset pair forces one class. (The largest unit clique found is 6 for every 3 | n, m ≤ 1,
r ∈ [26, 1200], e.g. n = 27: {1, 8, 10, 17, 19, 26}; n = 36: {1, 11, 13, 23, 25, 35}.)

*2.4 The counting step* [proved; arithmetic verified by computer]. Setting: 3 | n, m ≤ 1, r ≥ 26 (A+ caps), a coset pair (α
a unit, γ a unit or of gcd 3, γ ≡ ±α + kN) or a gcd-n/3 label g. The labels are: for n even no gcd-2 label (X1, X2); at most
6 unit residues (2.3) and the label n + 1 (≤ 1 edge); at most 2 gcd-3 labels (E3′), each with ≤ LG − 1 = 2 − m edges (the A+
gcd-3 form; its cover (N − 1)×h + 2×w needs only some w ≢ 0 (mod 3)); at most 2 gcd-n/3 labels (n/3, 2n/3). Let a be the
largest number of edges of a unit label and c the largest number of edges of a gcd-n/3 label (c = 0 if none). H is
connected, so
  6a + m + 2(2 − m) + 2c ≥ Σ_{d ≠ n} l_d ≥ r − 1 − m.
Covers (β the unit with a edges): CS(a) (coset: (N − 1)×β + 2α + 2γ, C ≤ (N − 1)(r + 2 − a) + 4(r + 1) + ⌈(N + 4)r/n⌉)
and CS′(a, c) ((N − 1)×β + 2×g, C ≤ (N − 1)(r + 2 − a) + 2(r + 2 − c) + ⌈((N − 1)r + 4N + r)/n⌉). Evaluated exactly over all
integers a, c, for every r ∈ [26, 5000]:
- **a gcd-n/3 label is present: closed for every r ≥ 26** (every (a, c) allowed by the count passes CS′);
- **a coset pair: closed for every r ≥ 53**; the count fails for r ∈ [27, 52] (e.g. r = 52, m = 1: a = 8, c = 0); this range
  is closed by exhaustive enumeration (Section 6.1(E));
- no unit label at all (n odd; labels of gcd 3 and n/3 only, 3 ∤ N for connectivity): CS′ with β = h, a ≤ 2: closed for
  every r ≥ 26. (For n even with no unit: X2 if g is present; otherwise the labels are ±e, ±h with h ≡ ±3θ and 2θ ≡ e by
  2.1, the {2θ, 3θ} shape with θ a unit that is not a label: Lemma BB-even, mode 0.)
The counting step holds for both parities, given the relation list 2.1 and Theorem A+.

---------------------------------------------------------------------------------------------------------------

### C.7 Theorem V2 and the D3 leaves (the valley V2)

**1. The cheap fine step is D3 = n − c.** Write 3A = n + e, c = |e| ∈ [1, 9]. The ±3θ class has the two values c and
D3 = n − c (lifts: c + n ≤ r only if c ≤ m, with arcs ≤ 3; D3 + n > r).
- D3 has b ≤ r + 1 − D3 = m + 1 + c always (τ ≤ r + 1). So D3 ∈ D means a label of residue ∓c with bottom ≤ m + 10: a cheap
  step of θ-size 3.
- c itself has b ≤ r + 1 − c (in the worst case about n). Every cover built from c and core labels at their V2 bottoms
  (δ ≈ A) has leading cost n²/3, equal to the leading term of TGT; e.g. the c-ladder with K = n/3 copies and fill 2×A costs
  about n²/3 + n(m + 1)/3 + 2(b_A + A), which fails for m ≤ 1 when b_A ≈ n/3. So c is not usable as the generator; D3 is.
- Arc starts (θ-coordinates). e > 0: c ≡ +3θ, starts 0, A, 2A = n − A + c; D3 ≡ −3θ, starts n − c, n − 2A = A − c, n − A.
  e < 0: D3 ≡ +3θ, starts 0, A, 2A = n − A − c; c ≡ −3θ, starts c, n − 2A = A + c, n − A. Key points (ends of segments):
  e > 0: A − c − 1 (= Q), A − 1, n − A − 1 (seam_A), n − A + c − 1, n − c − 1, n − 1 (seam_0); e < 0: c − 1, A − 1,
  A + c − 1 (= Q), n − A − c − 1, n − A − 1 (seam_A), n − 1 (seam_0). A c-arc (start s, length ≤ cap ≤ 9) never contains a
  key point: every c-start is a key point + 1 or at distance ≥ A − c from the next key point. Only D3-arcs reach key points
  (e > 0: seam_0 and A − 1 at L = c; e < 0: Q and seam_A at L = c).

**2. The D3 leaves** [proved; coverage and arithmetic also verified by computer]. Setting: n ≥ 2 of any parity, θ a unit
with representative A ∈ [1, n/2), 3A = n + e, c = |e| ∈ [1, 9], D3 = n − c ∈ D (so b_{D3} ≤ m + 1 + c). A set of positions
containing n consecutive integers meets every residue.

| leaf | sign | labels (θ-step, bottom used) | copies | positions covered | M bound |
|---|---|---|---|---|---|
| D3a | e < 0 (D3 ≡ +3θ) | A′ (−1, b ≤ m + 3), D3 (+3) | I ≥ 2 of A′, K of D3, I + 3K ≥ n − 1 | [−I, 3K] (x ≥ 0: k = ⌈x/3⌉, i = 3k − x ≤ 2) | max(K·D3 + 2A′, I·A′) |
| D3b | e < 0 | B′ (−2, b ≤ m + A + 3), D3 (+3) | J ≥ 2, K, 2J + 3K ≥ n + 5 | [3 − 2J, 3K − 3] (x ≥ 0: k ∈ {⌈x/3⌉, ⌈x/3⌉ + 1} of the right parity, j ≤ 2; x < 0: k ∈ {0, 1}) | max(K·D3 + 2B′, J·B′ + D3) |
| D3c | e > 0 (D3 ≡ −3θ) | B (+2, any bottom ≤ r + 1 − 2A), D3 (−3) | I ≥ 2, K, 2I + 3K ≥ n + 5 | mirror of D3b | max(K·D3 + 2B, I·B + D3) |
| D3d | e > 0 | A (+1, b ≤ m + 3), D3 (−3) | I ≥ 2, K, I + 3K ≥ n − 1 | mirror of D3a | max(K·D3 + 2A, I·A) |
| BL | e > 0 | B′ (−2, b ≤ m + c + 3) ladder and fill D3 | J = ⌊(n + 2)/2⌋ of B′, 1 of D3 | evens 0, …, −2J and −3 − 2j | J·B′ + D3 |

Coverage and the M bound were checked by brute force for every n ∈ [40, 180], every c, both signs, every unit
A = (n ± c)/3 and every K (39,783 covers, 0 failures); the conditions J, I ≥ 2 are needed.

Costs, C = Σb + M + ⌈(M + r)/n⌉ against TGT ≥ n²/3 + 4n/3 − 1 (m ≤ 3, c ≤ 9):
- D3c (K = ⌈n/6⌉, I = ⌈(n + 5 − 3K)/2⌉ ≤ n/4 + 3.5, b_B ≤ m + 1 + (n − 2c)/3): M ≤ n²/6 + 3.67n + 12,
  Σb ≤ n²/12 + 4.34n + 27, ⌈·⌉ ≤ n/6 + 7: C ≤ n²/4 + 8.2n + 46 ≤ TGT for n ≥ 89.
- D3b (K = ⌈n/9⌉, J ≤ n/3 + 3.5, B′ = (n + 2c)/3): C ≤ 2n²/9 + 8.9n + 62: n ≥ 76.
- D3a (K = ⌈2n/9⌉, I ≤ n/3): C ≤ 2n²/9 + 7.5n + 17: n ≥ 59.
- D3d (K = ⌈n/6⌉, I ≤ n/2): C ≤ n²/6 + 7n + 22: n ≥ 38. BL: C ≤ n²/6 + 9n + 31: n ≥ 58.
By computer (exact optimum over K of the same closed-form bounds, every n ∈ [20, 3000], m ≤ 3, c ≤ 9, both signs): last
failure r = 26 (D3c), 24 (D3b), none for r ≥ 27; for n ≥ 200 the least margin divided by r² is 0.073 (D3c), 0.098 (D3a),
0.100 (D3b), 0.149 (BL), 0.149 (D3d). So every D3 leaf closes for r ≥ 27 (proved for n ≥ 89, verified by computer for
r ∈ [27, 3000]; the D3 leaves were also evaluated for r ∈ [20, 600], Section 6.1(J)). The two computations evaluate
different quantities. The first takes, for each K, the closed-form upper bounds above; with these bounds the last
failures are r = 26 (D3c) and r = 24 (D3b). The second computes the exact coverage and the exact M of each cover (least
representative per residue, maximum over residues) with the worst admissible bottoms, every unit A, every K ≥ 2 and the
best K; with exact values every leaf closes for every r ≥ 23 (last failure r = 22, for D3b and D3c; none for D3a,
D3d, BL). Only r ≥ 27 is used (Theorem V2 assumes r ≥ 27), and both computations cover it. D3c needs no bound on b_B: B ∈ D
suffices.

**3. Theorem V2.**

*Setting.* Case L, n = d_1 (any parity), 3n > 2r − 6, m ≤ 3, every edge label in ±{θ, 2θ, 3θ} (E1, after the reduction;
3 | n: also m ≤ 1), θ a unit with representative A ∈ [1, n/2), 3A = n + e with 1 ≤ c := |e| ≤ 9, some ±3θ edge label,
r ≥ 27 (A+ caps: every ±3θ arc has length ≤ 9, and ≤ 4 − m if a ±θ label is present).

**Theorem V2.** Some F has C(F) ≤ TGT. Case II needs only r ≥ 27 and n > 54 (the key-point argument needs n > 54); case I
is proved for r ≥ 121 (n odd) and r ≥ 100 (n even), given Theorems O/OE and Ta/Ta′/Ta-even. [proved; below these ranges:
cell C13, odd r ∈ [59, 120], even r ∈ [59, 99]]

**Case II: D3 = n − c ∈ D.**
*e < 0* (order of starts 0 < c < A < A + c = n − 2A < 2A = n − A − c < n − A). seam_0 = n − 1 lies in the clean segment
[n − A, n) (no start inside). Its reachers (L = distance + 1, ε ≤ 1 for a missed point, t ≤ 1): A′ from n − A (L = A − ε:
b ≤ m + 1 + t + ε, δ_{A′} ≤ 3); B′'s second arc from n − A (δ_{B′} ≤ A + 1 + t + ε ≤ A + 3); B′'s first arc from A + c
(L = 2A − ε, δ_{B′} ≤ 3); B from A (b ≤ m + 1 + t + ε − A < 2: impossible); A from 0 and B from 0 (L ≥ n: impossible); D3
arcs (starts 0, A, 2A) and c-arcs (starts c, A + c, n − A) need L ≥ A + c > 9, excluded by the cap; lifts have arcs ≤ 3 from
the same starts. So δ_{A′} ≤ 3 (leaf D3a) or δ_{B′} ≤ A + 3 (leaf D3b).
*e > 0* (order 0 < A − c = n − 2A < A < n − A < 2A = n − A + c < n − c). Q = A − c − 1 ends the clean segment [0, A − c), and
seam_A = n − A − 1 ends the clean segment [A, n − A).
- Q is reached by A from 0 (δ_A ≤ A + 1 + t + ε); by B's first arc (B ∈ D); by B′'s second arc wrapping from n − A
  (L = 2A − c − ε: δ_{B′} ≤ c + 1 + t + ε ≤ c + 3); A′ wrapping is impossible (b ≤ m + 1 + t + ε + c − A < 2); 3θ-arcs need
  L ≥ A > 9.
- seam_A is reached by B's second arc (B ∈ D); by B′'s first arc from A − c (L = A − ε: δ_{B′} ≤ A + 3); by A from 0
  (L = n − A − ε: δ_A ≤ 3); wraps from n − A, n − c, 2A need L ≥ n − 3 (impossible); 3θ-arcs need L ≥ A − c > 9.
- B ∈ D → leaf D3c (any b_B). δ_A ≤ 3 → D3d. Q by B′ (δ_{B′} ≤ c + 3) → BL (fill D3, odd class).
- Remaining: Q by A (δ_A ≤ A + 1 + t_A + ε_Q) and seam_A by B′ (δ_{B′} ≤ A + 1 + t_{B′} + ε_A). A and B′ are coprime
  (gcd(A, n − 2A) = gcd(A, n) = 1) and A + B′ = n − A, so the absence of a BCP for (A, B′) means max(δ_A, δ_{B′}) ≥ A + 3.
  δ_A = A + 3 forces ε at Q, t_A = 1 and (Reach Lemma) the helpers A − c − 1 and 2A − c − 1 in D; δ_{B′} = A + 3 forces the
  helpers A − 1 and 2A − c − 1 in D. In θ-coordinates (3θ ≡ c): A − c − 1 ≡ −2θ − 1 and 2A − c − 1 ≡ −θ − 1. If −θ − 1 ≡ jθ
  (|j| ≤ 3) then (j + 1)θ ≡ −1, so (j + 1)c ≡ −3 (mod n), hence (n > 45) (j + 1)c = −3: j = −2, c = 3, θ ≡ 1, A = 1 ≠ (n + 3)/3.
  Likewise −2θ − 1 ≡ jθ forces j = −3, c = 3, A = 1. So the helper h_1 := 2A − c − 1 (needed in both sub-cases) lies outside
  the E1 classes. This *helper step* is closed by explicit covers for every c ∈ [1, 9] and every n ≥ 52 (§C.8, item 6, and
  §C.9); for 3 | n, m ≤ 1 (c = 3) by the lane cover F = 5×A + y×h_1 of §C.9. ∎ (case II)

**Case I: D3 ∉ D.** The ±3θ labels are c and possibly c + n (c ≤ m). Their arcs start at a key point + 1 (§1) and have
length ≤ 9 < A − 2c, so no ±3θ arc contains a key point, and a start inside a core segment only creates interior coverage
(if the missed point is interior, every key point is covered with ε = 0). So Theorem O's Steps 1–3 run verbatim (they use
only key-point reaches by core arcs, the absence of a BCP among core labels, and the existence of helpers), with the
patches of Theorem Ta (odd, 3 ∤ n), of Theorem Ta′ with LN3-odd (odd, 3 | n) and of Theorem Ta-even (even n): P1 → L2*,
P2/P3 → the helper closure → A ∈ {1, (n − 1)/4, (n − 1)/3, (n − 1)/2, N − 1, n/3 − 1}. Of these, A = (n − 1)/3 (e = −1) is in
V2 and is closed by Theorem O's leaf L5 (helper n − A − 1 = B). Also A = n/3 − 1 (both parities) and A = n/3 + 1 (odd n)
lie in V2 (c = 3); they are closed by LN3 / LN3-odd (m ≤ 1) or by A(ii) (m ≥ 2). Sub-shapes without a ±θ edge label or
without a ±2θ edge label: for odd n, Lemma BB (b3) and Lemma B2 (§C.3); for even n, Lemma BB-even (§C.6, Appendix D(3)) and
the even {±θ, ±3θ} lemma (§C.5, 4.3) with cell C8 below its thresholds. ∎

---------------------------------------------------------------------------------------------------------------

### C.8 Facts F1–F6, the End-stretch Lemma, Theorems Q4, S9e, H9, the V2 helper step

**1. Facts used** (restated from earlier sections).
- (F1) Prefix Lemma: a label d has l_d = r + 1 + t_d − b_d − d edges, t_d ∈ {0, 1}; hence τ_d = b_d + d ≤ r + 2 − l_d. Every
  label has b_d + d ≤ r + 1, and b_d ≥ 2 for d < n (n = d_1), so l_d ≤ r − d for d < n.
- (F2) Q-picture and PC: a label d ≡ jθ has |j| arcs of length l_d, starting at 0, A, …, (j − 1)A (j > 0) or n − |j|A, …,
  n − A (j < 0); a lift ρ + n (ρ ≤ m) has arcs ≤ m + 1 − ρ at the same starts; the union of all arcs misses at most one
  point (§C.13).
- (F3) A+ caps (r ≥ 26): every ±3θ arc has length ≤ λ := 9 (≤ 4 − m when a ±θ label is in D). The tables below use only
  λ ≤ 9, and in fact only λ < A/2 − 2|e| − 3, except where stated.
- (F4) A label at an odd position ("fill") exists: for even n, Q connected forces an odd (unit) label; for odd n in the
  shapes below, if no ±θ and no ±3θ label is in D, every label is ±2θ, i.e. the profile is in S′ (leaf S2L), not in E1.
- (F5) Setting E1: case L, n = d_1, 3n > 2r − 6, m ≤ 3, every edge label ≡ ±θ, ±2θ or ±3θ (mod n). (Helpers outside these
  classes can occur for odd n with 3 ∤ n; no step below uses their class.)
- (F6) Covers (positions in θ-coordinates; a multiset whose sub-multiset sums hit n consecutive positions hits every
  residue):
  - C1 = PCL(B, B′) + fill f (at position ±1 or ±3): I×B, J×B′, 1×f, I + J = K := ⌈(n + 5)/2⌉; the sums contain
    [−2J + 3, 2I − 3] (odd n); for even n all N even positions, plus f. M ≤ max(IB, JB′) + f. (This is L5; with a ±3θ fill it
    is called L5′.)
  - C2 = L2*: (n − A)×A, (A − 1)×A′: positions [−(A − 1), n − A]; M ≤ A(n − A).
  - C3 = PCL(A, B′): I×A (+1), J×B′ (−2), I ≥ 1, I + 2J + 1 ≥ n: positions ⊇ [−2J, I]; M ≤ max(IA, JB′ + A).
  - C4 = PCL(A′, B): I×A′ (−1), J×B (+2), I ≥ 1, I + 2J + 1 ≥ n: positions ⊇ [−I, 2J]; M ≤ max(IA′, JB + A′).
  - Ladders: (N − 1)×B or (N − 1)×B′ plus an odd fill (even n), K×B′ plus a fill (odd n); the single (n − 1)×A.
  Coverage and the M bounds were checked by brute force for every n ∈ [40, 160], every unit A, all fills and several I, J
  (119,884 cases, none bad). Σb + M is bounded with b_f + f ≤ r + 1 for the fill, and ⌈(M + r)/n⌉ with M ≤ (…) + r.

**2. End-stretch Lemma.** Let the "long" labels be fixed and all other labels "short", with arcs of length ≤ λ. Let
K = {K_0 < K_1 < …} be the set of starts of long arcs and S_i = [K_i, K_{i+1}) the long segments. Inside S_i the long arcs
cover an initial interval [K_i, K_i + R_i) (there is no long start inside S_i), where R_i is the largest reach of a long arc
into S_i (an arc of length l from K_j reaches l − ((K_i − K_j) mod n) into S_i). Put u_i := |S_i| − R_i (if positive).

**Lemma.** Suppose S_i contains at most one short start s_0 ∉ K that is not within distance δ of K_i, at distance
d = K_{i+1} − s_0 (short starts within δ ≤ 9 of K_i only widen the initial zone). If |S_i| ≥ 2λ + d + δ + 4, then u_i ≤ 1
if there is no such s_0 or d > λ + 1, and u_i ≤ d + 1 otherwise. In the case d > λ + 1 (or no s_0) the hypothesis
|S_i| ≥ δ + λ + 2 suffices. [proved]
*Proof.* Short arcs meeting S_i lie in [K_i, K_i + δ + λ) (arcs from starts at or near K_i, or wrapping from earlier starts,
lengths ≤ λ) or in [s_0, s_0 + λ). The stretch [K_{i+1} − u_i, K_{i+1}) has all but at most one point on short arcs (PC). If
it contained s_0 − 1 and s_0 − 2 (both beyond the initial zone by the length hypothesis) or, when there is no usable s_0,
the two points K_{i+1} − 1, K_{i+1} − 2, two points would be missed. A stretch reaching back into the initial zone would
contain all points between the zone and s_0 − 1, at least two missed points. ∎

(Compared with the Component Lemma, the loss is the distance of the nearest short start to the next long start, not the
size of the short union; this makes the tables uniform in λ.)

**3. Theorem Q4 (the family A = (n + e)/4, |e| ≤ 9, both parities).**

*Setting* (F5), θ a unit, A = (n + e)/4 (e ≠ 0 since A is a unit), n ≥ 155. Values: A′ = n − A = 3A − e, B = 2A,
B′ = n − 2A = 2A − e, +3θ: 3A (< n), −3θ: n − 3A = A − e. There are no lifts (ρ ≤ 3 is never ≡ ±A, ±2A, ±3A for n ≥ 50).

**Theorem Q4.** Some F ∈ {C1, C2, C3, C4} has C(F) ≤ TGT, for every n ≥ 541 by the closed forms below (any m ≤ 3), and for
every r ≥ 158 by Appendix D(2). [proved; also verified by computer: the same bounds evaluated exactly for every
n ∈ [60, 5000] fail last at r = 256; below r = 158, cell C9 (r ∈ [59, 256]) and cell C14 (r ≤ 58)] In cell C9 the PC
model uses the helper rule of the Prefix Lemma (t_d = 1 ⟹ helpers in D) together with (F5) below r = 83.

*Long and short.* Long: A (start 0), B (0, A), B′ (2A − e, 3A − e), A′ (3A − e). Short: the ±3θ labels 3A and A − e (starts
0, A, 2A, A − e, 2A − e, 3A − e; λ ≤ 9). Long starts K_0 = 0, K_1 = A, K_2 = 2A − e, K_3 = 3A − e; segments S1 = [0, A),
S2 = [A, 2A − e), S3 = [2A − e, 3A − e), S4 = [3A − e, n), of lengths A, A − e, A, A. Short starts not in K: 2A = K_2 + e and
A − e = K_1 − e. By the End-stretch Lemma: u_1 ≤ 1 + e⁺, u_2 ≤ 1 + e⁻ (for e < 0, 2A lies in S2 at distance |e| before K_2),
u_3 ≤ 1, u_4 ≤ 1 (for e > 0, 2A lies in S3 at distance A − e from K_3; nothing is near K_0 = n). (e⁺ = max(e, 0),
e⁻ = max(−e, 0).)

*Reaches* (a = l_A ≤ 3A − e + m, a′ = l_{A′} ≤ A + m, β = l_B ≤ 2A − e + m, β′ = l_{B′} ≤ 2A + m):
S2: β (from K_1), a − A, β − A (K_0), β′ − 2A ≤ m (K_3). S3: β′ (K_2), β − A + e (K_1), a − 2A + e (K_0), β − 2A + e ≤ m.
S4: a′, β′ (K_3), β′ − A (K_2), β − 2A + e ≤ m, a − 3A + e ≤ m. A reach ≤ m cannot be the maximum (|S_i| − m > u_i), so:
(S2) **P**: β ≥ A − e − u_2 or **Q**: a ≥ 2A − e − u_2; (S4) **α**: a′ ≥ A − u_4 or **γ**: β′ ≥ A − u_4; (S3) β′ ≥ A − u_3 or
β ≥ 2A − e − u_3 or a ≥ 3A − e − u_3.

*Bottoms* (from τ ≤ r + 2 − l and n = 4A − e): P ⟹ b_B ≤ A + m + 2 + u_2; Q ⟹ b_A ≤ A + m + 2 + u_2; α ⟹ b_{A′} ≤ m + 2 + u_4;
γ ⟹ b_{B′} ≤ A + m + 2 + u_4; β ≥ 2A − e − u_3 ⟹ b_B ≤ m + 2 + u_3; a ≥ 3A − e − u_3 ⟹ b_A ≤ m + 2 + u_3.

| row | condition | bottoms used | cover | leading cost / n² | range |
|---|---|---|---|---|---|
| PG | P ∧ γ | b_B, b_{B′} ≤ A + m + 2 + u | C1, I = ⌈K/2⌉, J = ⌊K/2⌋; fill any ±θ (or ±3θ) label | 1/4 | n ≥ 116 |
| PA | P ∧ α | b_{A′} ≤ m + 3, b_B ≤ A + m + 2 + u_2 | C4, J = ⌈3n/8⌉, I = n − 1 − 2J | 9/32 | n ≥ 193 |
| QG | Q ∧ (γ, or S3 by B′) | b_A ≤ A + m + 2 + u_2, b_{B′} ≤ A + m + 3 | C3, J = ⌈n/4⌉, I = n − 1 − 2J | 5/16 | n ≥ 541 |
| QAB | Q ∧ α ∧ β ≥ 2A − e − u_3 | (inside P) | → PA | | |
| QAA | Q ∧ α ∧ a ≥ 3A − e − u_3 | b_A, b_{A′} ≤ m + 3 | C2 (L2*) | 3/16 | n ≥ 45 |

The split is exhaustive: (S2) gives P or Q, (S4) gives α or γ; P ∧ · and Q ∧ γ are rows; Q ∧ α uses (S3). For the shape
without any ±θ label (a = a′ = 0) only P ∧ γ is possible: row PG with a ±3θ fill (it exists by F4).

*Closed forms* [proved; constants rechecked by computer]. With A ≤ (n + 9)/4, B′ ≤ (n + 9)/2, u_2 ≤ 10, m ≤ 3 and
TGT ≥ n²/3 + 4n/3 − 1: PG: C ≤ n²/4 + 10.38n + 64.1; PA: C ≤ 9n²/32 + 11.25n + 26.3; QG: C ≤ 5n²/16 + 12.57n + 14.2; QAA:
C ≤ 3n²/16 + 7.4n + 2. QG is binding: n²/48 ≥ 11.23n + 15.2 for n ≥ 541. (By computer, with exactly these I, J, every
n ∈ [60, 5000], every e, m ≤ 3 and unit A: last failing r = 256; least margin for n ≥ 1000: 0.0154r² (QG, e = −9).) No use is
made of the absence of a BCP, of helpers, or of the cap 4 − m in these closed forms.

*Structure of the case split* [verified by computer]. Exhaustively over all lengths (a, a′, β, β′) in their ranges, with
every ±3θ arc at the maximal length λ = 9 (the most adversarial choice), PC (at most one point missed), the claim "PC ⟹ some
row's length condition (with u_2 = 1 + e⁻, u_3 = u_4 = 1); if a = a′ = 0 then P ∧ γ" holds for 47 triples (n, e, m) with
n ∈ [100, 131], every e with 4 | n + e, m ∈ {0, 3} (e.g. n = 102, e = −2: 1,998,804 PC-feasible length vectors). The case
split is complete for every n ∈ [86, 20000] (exact monotone check). Adversarial searches on real profiles with
A = (n + e)/4 (r = 44, 61) give best margins 125 and 275.

**4. Theorem S9e (even n, A ≤ 9).** Setting (F5), n even, A odd ∈ {1, 3, 5, 7, 9}, n ≥ 5A + 11. Long: A (start 0), B (0, A).
Everything else lies outside W := [2A + 9, n − 3A − 1]: the A′ arc [n − A, n + m) (l ≤ r − A′ = A + m; it wraps to [0, m)),
the B′ arcs from n − 2A, n − A (l ≤ 2A + m, ending by A + m), the ±3θ arcs (starts 0, A, 2A, n − 3A, n − 2A, n − A; ≤ 9:
ending by 2A + 8 or starting at n − 3A), and lifts ρ + n ≡ θ, 2θ, 3θ (ρ ≤ 3; arcs ≤ 3 from 0, A, 2A). W has ≥ 2 points, so
(PC) one of n − 3A − 1, n − 3A − 2 is on an A-arc (a ≥ n − 3A − 1) or a B-arc (from 0: β ≥ n − 3A − 1; from A:
β ≥ n − 4A − 1). Hence b_A ≤ m + 3 + 2A or b_B ≤ m + 3 + 2A. Covers: (n − 1)×A, C ≤ (n − 1)(m + 3 + 3A) + A + 2; or (N − 1)×B
and an odd fill (F4), C ≤ (N − 1)(m + 3 + 4A) + (r + 1) + ⌈((N − 1)2A + 2r)/n⌉. Both are ≤ n²/3 + 4n/3 − 1 for n ≥ 126 (A = 9,
m = 3 worst) [proved]; a sharper evaluation of the same bounds works from n ≥ 95, and by computer (n ∈ [60, 5000]) the last
failure is r = 91. (Structure check over all lengths with short arcs maximal, n ∈ {96, 100, 104, 118, 130}, all A: no
violation.) So even A ≤ 9 is closed for every r ≥ 92 [S9e: proved for r ≥ 126; cell C10, r ∈ [59, 125]].

**5. Theorem H9 (‖2A‖ ≤ 9, A ≈ n/2, both parities).** Let w := B′ = n − 2A ∈ [1, 9] (even n: w = 2u, A = N − u odd, i.e.
A ∈ {N − 1, …, N − 4}). Values: A′ = A + w, B = n − w (short: l_B ≤ r − B = m + w ≤ 12), 3A ≡ A − w, −3A ≡ A + 2w (mod n).
Long: A (0), A′ (A + w), B′ (w, A + w). Long starts 0, w, A + w; segments T1 = [0, w), T2 = [w, A + w) (length A),
T3 = [A + w, n) (length A). Short starts not in K: A (B and +3θ; in T2 at distance w before A + w), n − w (+3θ; in T3 at
distance w before n), A + 2w (−3θ; in T3, far from n). λ = max(m + w, 9) ≤ 12. End-stretch Lemma: u_{T2}, u_{T3} ≤ w + 1.
Reaches: T2: β′ (w), a − w (0), β′ − (A + w) (A + w; ≤ β′), a′ − (A + w) ≤ m − w; T3: a′, β′ (A + w), β′ − A (w),
a − (A + w) ≤ m. So either β′ ≥ A − w − 1 (b_{B′} ≤ r + 2 − (A − w − 1) − w = A + w + m + 3), or a ≥ A − 1 and a′ ≥ A − w − 1
(b_A, b_{A′} ≤ m + 3 + w). Covers: the B′ ladder with a fill (even: (N − 1)×B′ and an odd fill; odd: K×B′ and a fill,
K = ⌈(n + 5)/2⌉), or L2* (C2). Closed forms: even ladder ≤ N² + 19N + 14 against 4N²/3 + 8N/3 − 1 (n ≥ 100); odd ladder
≤ n²/4 + 12.25n + 68.5 (n ≥ 138); L2* ≤ n²/4 + (m + 3 + w + 1/4)n + 2 ≤ n²/4 + 15.3n + 2 (n ≥ 168). By computer
(n ∈ [60, 5000]): last failure r = 129 (even), 142 (odd); structure checks (even n, u = 1, …, 4, n ∈ {96, …, 130}; odd
n ∈ {97, 101, 113, 127}, w = 1, …, 9 odd, m ∈ {0, 3}, lifts B′ + n included): no violation. So ‖2A‖ ≤ 9 is closed for every
r ≥ 168 by hand (r ≥ 143 with the computation), both parities. [H9: proved for r ≥ 168; cell C11, r ∈ [59, 167]]

**6. The V2 helper step (case II, e > 0), for every n.** Situation (§C.7, case II, e > 0, 3A = n + c, c ∈ [1, 9],
D3 = n − c ∈ D, remaining sub-case "Q by A, seam_A by B′"): in both sub-cases (δ_A = A + 3 or δ_{B′} = A + 3) the Reach Lemma
puts h_1 := 2A − c − 1 into D, and A reaches Q = A − c − 1, so l_A ≥ A − c − 2. The step is closed by explicit covers.
Assume n ≥ 150.
- (i) *Short relations* iA + j·h_1 ≡ 0 (mod n), (i, j) ≠ 0, i² + j² < 64.
  - 3 ∤ n: (2j + i)A ≡ j(c + 1); multiplying by 3 (invertible), (2j + i)c ≡ 3j(c + 1), both sides small, so ic = j(c + 3)
    and (i, j) ∈ Z·(c + 3, c) (c ∈ {1, 2, 4, 5, 7, 8}): c = 1: h_1 ≡ −4A; c = 2: 2h_1 ≡ −5A; c ≥ 4: |(c + 3, c)|² ≥ 65, none.
  - 3 | n: n = 3k, c = 3g (g ∈ {1, 2, 3}), A = k + g, h_1 = 2k − g − 1: j·h_1 + iA = (2j + i)k + (ig − j(g + 1)); the bracket is
    < k in absolute value, so it is 0 and 3 | 2j + i, so (i, j) = t(g + 1, g) with 3 | t: g = 1: (6, 3), i.e. h_1 ≡ −2A + n/3
    = B′ + n/3 (the coset of B′); g ≥ 2: |·|² ≥ 117, none.
  (By computer, every n ∈ [150, 3000] and every c: exactly these relation sets.) For c ≥ 4, no short relation exists for
  n ≥ 150.
- (ii) *No short relation* (c ≥ 4; or 3 | n, c ∈ {6, 9}): Lemma GP2 (unit α = A, any γ = h_1, r ≥ 273; GP2 does not ask for
  gcd(γ, n)), and the relation tables for r ≤ 1200; §C.9 closes these cases without GP2 or the tables.
- (iii) *Explicit covers* (crude count C ≤ K(r + 1) + ⌈(K + 1)r/n⌉, K = |F|; only b + d ≤ r + 1 is used):
  - c = 1: F = 3×A + J×h_1, J = ⌈(n − 4)/4⌉: positions i − 4j ⊇ [−4J, 3], n consecutive; K ≈ n/4.
  - c = 2 (n odd): A at position 2, h_1 at −5 (unit φ = A/2): F = 4×A + J×h_1, J = ⌈(n + 7)/5⌉: 2i − 5j ⊇ [8 − 5J, 0].
  - c = 3 (3 | n, any parity): Lemma CS: F = (k − 1)×A + 2×B′ + 2×h_1; {2B′, B′ + h_1, 2h_1} = 2B′ + {0, k, 2k}, and iA
    (0 ≤ i < k) meets every class modulo k (A a unit), so all of Z/n is covered; B′ need not be a unit (so even n is
    allowed). Σ(b + d) ≤ (k − 1)(r + 2 − l_A) + 4(r + 1) with l_A ≥ k − 4: leading cost 2n²/9.
  Coverage was checked by brute force for n < 400 (c = 1, 2), and all three counts are ≤ TGT for every r ≥ 41
  (n ∈ [40, 6000]; leading terms n²/4, n²/5, 2n²/9 < n²/3, so for all larger r by hand).
So V2 case II is closed for every n ≥ 150, including 3 | n, m ≤ 1: the only surviving thin relation (the coset, c = 3) is
closed by CS. [proved; also verified by computer] (§C.9 extends this to every n ≥ 52.)

---------------------------------------------------------------------------------------------------------------

### C.9 The V2 helper step by explicit covers, every c ∈ [1, 9], both parities

Setting: 3A = n + c, A a unit, D3 ∈ D, forced helper h_1 = 2A − c − 1 ∈ D. Identity: 3(iA + j·h_1) ≡ ic − j(c + 3) (mod n).
Since c ≡ −n (mod 3), 3 | c if and only if 3 | n.
- 3 ∤ n (c ∈ {1, 2, 4, 5, 7, 8}): u = (c + 3, c) ∈ Λ (since 3 is invertible), gcd(c + 3, c) = 1, so u is primitive, and Lemma
  BL gives K ≤ n/(c + 3) + 3c + 2.5. Explicitly for c = 1 (h_1 ≡ −4A): F = 3×A + J×h_1, J = ⌈(n − 4)/4⌉, positions
  i − 4j ⊇ [−4J, 3]: K = ⌈n/4⌉ + 2. For c = 2 (2h_1 ≡ −5A, n odd): F = 4×A + J×h_1, J = ⌈(n + 7)/5⌉, K ≤ n/5 + 6.2.
- 3 | n, c = 3g, k = n/3, A = k + g, h_1 = 2k − g − 1: (g + 1)A + g·h_1 = (3g + 1)k ≡ k, so u = 3(g + 1, g) ∈ Λ, and u/3 ∉ Λ
  (only d = 3 can divide), so u is primitive. g = 2 (c = 6): K ≤ n/9 + 20.5; g = 3 (c = 9): K ≤ n/12 + 29.5 (Lemma BL).
  g = 1 (c = 3, the coset of B′): in A-units h_1 ≡ −2 + j′k. Lane cover F = 5×A + y×h_1, y = ⌈(k + 2)/2⌉, K ≤ n/6 + 6.5: the
  value i + tc′ = (i − 2t) + (tj′ mod 3)k; in each lane the t's step by 3, so the intervals [−2t, −2t + 5] abut and the lane
  covers I := [−2(y − 2), 1]; |I| = 2y − 2 ≥ k, and I + {0, k, 2k} contains 3k consecutive integers. (This is cheaper than
  CS: leading cost n²/6 instead of 2n²/9.)
- *Uniform bound.* All these K are ≤ n/4 + 5.5 once n ≥ 144 (binding c = 9: n/12 + 29.5). Then for m ≤ 3,
  C ≤ r²/4 + 6r + 13.2 and TGT ≥ (r² + 4r − 2)/3 − 3, so TGT − C ≥ r²/12 − 4.67r − 16.9 > 0 for r ≥ 60. So the V2 helper step
  closes by hand for every n ≥ 144 (any r ≥ n), every c ∈ [1, 9], both parities, without GP2 or the relation tables.
  [proved]
- *Computer verification* (two programs). For every n ∈ [40, 20000] and every c ∈ [1, 9] with A a unit: the explicit
  covers (c = 1, 2, 3) cover Z/n; for c ∈ {4, …, 9} the vector u is in Λ and the best v on the adjacent line gives K ≤ the
  stated bound; the counts at m = 0, …, 3 with these K fail last at n = 78 (c = 9), 73 (8), 65 (7), 52 (5), 51 (6), 47 (4),
  never for c ≤ 3; with the hand bounds the last failure is n = 114. The exact K for every n ∈ [55, 150] (185 pairs (n, c))
  gives no count failure. A second program (every n ∈ [20, 4000], c = 1, …, 9, A a unit < n/2: 7,727 cases) confirms that the
  exact K is ≤ the stated bounds and that the explicit covers cover Z/n; its exact count at m = 0, …, 3 fails last at
  n = 21, 29, 34, 44, 49, 51 (c = 3, 4, 5, 7, 8, 9), never for c = 1, 2, 6. So the V2 helper step closes for every n ≥ 52.

---------------------------------------------------------------------------------------------------------------

### C.10 E3-even (6 | n, m ≤ 1): reduction to E1-even with the ±3θ cap 2 − m

**1. Reduction of E3-even to the E1-even classes.** Setting: case L, thin, n even, 3 | n (so 6 | n), m ≤ 1, r ≥ 26. Every
label (edge label, helper, lift) is in D, and every pair (unit α, label γ) is of one of the types of §C.6, 2.1. [proved]
1. gcd(γ, n) ∈ [4, n/4]: GPN. γ ≡ N: Lemma H. 3N: Lemma H′. A gcd-n/3 label anywhere in D: CS′ with the counting step
   closes for every r ≥ 26 (§C.6, 2.4).
2. A (3, 3)-coset pair anywhere in D (α a unit, γ ≡ ±α + jn/3, γ a unit or of gcd 3): CS for r ≥ 53; r ∈ [27, 52]:
   exhaustive enumeration with an independent checker (Section 6.1(E)). A gcd-2 label next to it: X1 (any r ≥ 26).
3. Two gcd-3 classes h′ ≢ ±h: E3′ (any r ≥ 26).
4. Otherwise fix a unit label θ (if there is none: the {2θ, 3θ} shape with θ not a label, which is Lemma BB-even with any
   helpers; the typing of the gcd-2/gcd-3 pair for all r is in §B.8, "Pairs without a unit"). By §C.6, 2.1, every other unit
   is core: ±θ or (4 | n) ±(θ + N); every gcd-2 label is ±2θ or (n ≡ 2 (mod 4)) ±(θ + N); every gcd-3 label is ±3θ (its other
   (S)-types are the cosets of step 2). The gcd-2 types against a unit θ with 6 | n are only ±2θ and ±(θ + N) (N odd); the
   (3, 3) coset is never of gcd 2, since k = n/3 is even.
   - A twisted unit θ + N together with a gcd-3 label h ≡ ±3θ: h/(θ + N) ≡ ±(3 + N) (as 3N ≡ N and Nθ⁻¹ ≡ N; equivalently
     (θ + N)(3 + N) ≡ 3θ for 4 | n, θ odd), which is not an (S)-type (qc ≡ s with q ≤ 3 forces |s| ≥ 6): closed by the
     relation tables of Section 5.3 (r ≤ 1200; confirmed by exact count for 26 ≤ r ≤ 167, §B.8) and by Proposition U
     (r ≥ 168).
   - n ≡ 2 (mod 4), a gcd-2 label e = θ + N: with 2θ also present, Lemma E (two gcd-2 classes); otherwise e = 2θ″ for the
     unit θ″ with 2θ″ ≡ θ + N, and the labels are E1-classes of θ″ (h ≡ 3θ″ or 3θ″ + N; the latter with a unit θ gives a ratio
     of type ±(3 + N), which closes; θ ≡ 2θ″ + N against θ″ gives the ratio 2 + N, a (B)-type, which closes).
   - The T6 shape ±{2θ, 3θ, 3θ + N} (4 | n): 3θ + N = 3(θ + n/6) has gcd 3 and is ≢ ±3θ (3θ + N ≡ −3θ would force n = 12):
     E3′.
   - The lift n + 1 (m = 1): 1 lies in the classes of θ only if A = 1; 1 ≡ ±A + jn/3 is a coset pair (step 2); 1 ≡ ±(θ + N)
     (4 | n, θ ≡ ±1 + N) is a twisted unit, which next to a gcd-3 label closes by the first bullet, and otherwise is not an
     E3 configuration; any other relation of 1 with θ is not an (S)-type for even n with 3 | n (1 ≡ ±2θ, ±3θ is impossible),
     so it closes.
   So every remaining profile has all labels in {±θ, ±2θ, ±3θ} for some unit θ (3θ of gcd 3, with the A+ gcd-3 cap
   l ≤ LG(m) − 1 = 2 − m): it is an E1-even profile with 3 | n and a smaller ±3θ cap. The only possible non-class labels are
   the helpers forced by the Prefix Lemma (which are class labels by the same steps; the computation below treats them as
   arbitrary).
5. Consequently the E1-even leaves apply verbatim where their hypotheses are "labels in E1, any parity, ±3θ cap ≤ 9": Q4
   (both parities), S9e (even, A ≤ 9), H9 (both), V2 (3 | n, m ≤ 1 allowed; the helper step is §C.9; the LN3 citation of case
   I is vacuous here, since CS′ in step 1 already closes gcd-n/3 labels), and generic A (Ta-even; generic threshold
   ‖jA‖ ≥ 4). Each of these proofs was checked at every step where 3 ∤ n could enter (PC for |j| ≤ 3 needs only θ a unit;
   caps are used only as upper bounds; the divisors of n above n/4 are n/3 and n/2; A = (n ± 1)/3 is void for 3 | n): no
   use of 3 ∤ n. The cap used is A+'s gcd-3 cap (m ≤ 1, cover (n/3 − 1)×d + 2×(a label ≢ 0 mod 3), r ≥ 26, cap
   LG − 1 = 2 − m), not A+ (1, 3), which needs γ a unit. With this cap, BB-even's s′ = 6(2 − m) + 2 ≤ 14 and its closed form
   hold for every E3-even r ≥ 97, and the even {±θ, ±3θ} bound with g = 6(2 − m) + 1 for every E3-even r ≥ 91 (checked to
   r = 8000 and 6000). E3-even has r ≡ 0, 1 (mod 6), so the gap [254, 256] of Q4's computed range is empty. Ranges: Q4 as in
   §C.8 and Appendix D(2); S9e r ≥ 126; H9 r ≥ 168; V2 case II n > 54; case I and generic A via Ta-even, r ≥ 100 (Theorem OE's
   leaves are proved for r ≥ 63, §B.14).

**2. Computation for every E3-even r ∈ [30, 253]** [verified by computer, two programs]. Model (definitions of Section 3.4
and the Prefix Lemma): n = 30, 36, …, 252 (6 | n), m ∈ {0, 1}, r = n + m, TGT = ⌊r(r + 4)/3⌋ − m; every unit A < n/2 (generic
and non-generic); labels A, n − A, 2A, n − 2A, 3A mod n, n − (3A mod n), and n + 1 when A = 1, m = 1.
- Arcs as in the PC picture, with the necessary condition that their union misses at most one residue (|j| ≤ 3 < n/2), and
  the exact necessary condition gcd(edge labels, n) = 1 (PC does not see the parity).
- l_d ≤ r − d (b_d ≥ 2 below n), l_{n+1} ≤ 1, and l ≤ 2 − m for ±3θ (A+ gcd-3 form).
- Enumeration of all (l_B, l_{B′}, l_3, l_{3′}, l_lift) and, for each, the exact Pareto frontier of (l_A, l_{A′}); the
  dominance completeness was validated against brute force over the whole box for n = 30 (A = 7, 1) and n = 36 (A = 11),
  m = 0, 1.
- Bottoms b_d = r + 2 − l_d − d (t_d = 1 everywhere: the worst case), labels with l = 0 treated as absent.
- Covers: every label pair with every Pareto split and exact M, (2A, n − 2A) with 1 or 2 copies of an odd label, and every
  ordered triple with k ≤ 4.
- Refinement (only for vectors failing the above): every branch t ∈ {0, 1}^E; infeasible if b < 2 (below n); closed if a
  BCP exists among the edge labels and n; otherwise the forced helpers l_d, l_d + d are added with the worst bottom
  r + 1 − h, and pairs and triples are searched with exact M.
Result: 35,808,357 vectors and no failure for every n = 30, …, 198 (6 | n), m = 0, 1, i.e. every r ∈ [30, 199] that has an
E3-even profile (r ≡ 0, 1 mod 6; there is none with r ∈ [26, 29]); also no failure for n = 204, …, 252 (r ∈ [204, 253]).
Two to five vectors per (n, m) (189 in all) need the refinement; all are the {A, B′} (+A′) shape in the valley
3A = n − 3 or n − 9, where the model without helpers and BCP fails by up to 25; in the refinement every feasible branch is
closed by a BCP or a helper cover (least refined margin 240 at r = 36). Checks: every 997th success re-verified by an
independent checker (5,088, none bad); all 189 refined vectors recomputed independently (916 feasible branches, none bad);
without refinement 1–5 failures per (n, m) occur. A second, separately written PC-model program with cap 2 − m, every
6 | n ∈ [30, 252], m = 0, 1, has no failure and identical refined counts in all 76 (n, m) (identical refined vector sets for
n ≤ 198); the quotient model without caps has no failure for r ∈ [30, 157] and r = 162. This is a model computation, not a
real-profile check; its inputs are PC for |j| ≤ 3, the A+ gcd-3 cap, the Prefix Lemma bottoms and helpers, and the reduction
of §1.

Above r = 253, E3-even rests on the E1-even leaves (§1, step 5).

---------------------------------------------------------------------------------------------------------------

### C.11 Theorem C6h: the odd shape ±{2θ, 3θ, 6θ} (3 ∤ n)

**Theorem C6h.** Case L thin strip, n = d_1 odd, 3 ∤ n, m = r − n ∈ [0, 3], r ≥ 26; every edge label ≡ ±2θ, ±3θ or ±6θ
(θ a unit, representative A ∈ [1, (n − 1)/2]), and each of the three classes has an edge label. Then some F has
C(F) ≤ TGT, for every odd n ≥ 383 and every m ≤ 3 (in r: every r ≥ 382). [proved; lowered to every odd n ≥ 131 in Appendix
D(4); below, cell C6′]

*Inputs* (proved elsewhere in this paper): the Prefix Lemma (τ_d = b_d + d ≤ r + 2 − l_d; b_d + d ≤ r + 1 for every label);
PC for |j| ≤ 6 (§C.13); the A+ caps (§C.1, r ≥ 26): a ±3θ label next to a ±2θ label has arcs ≤ L23(m) − 1 = 9, 8, 8, 7 ((2, 3)
pair: 2·3θ = 3·2θ), a ±6θ label has arcs ≤ L13(m) − 1 = 4, 3, 2, 1 ((1, 3) pair of units, α = a ±2θ label, γ ≡ 3α; 6θ is a
unit as 3 ∤ n); lifts ρ + n (1 ≤ ρ ≤ m) have arcs ≤ m + 1 − ρ ≤ m at their class's starts; the cost model; the shape
reduction to ±{2θ, 3θ, 6θ}; the existence of the ±3θ fill (shape hypothesis). Notation: B = 2A, B′ = n − 2A, x = l_B,
y = l_{B′} (0 if absent), K = (n + 1)/2, f any ±3θ label. Caps x ≤ r + 1 − B = n − 2A + m + 1, y ≤ r + 1 − B′ = 2A + m + 1.

**1. Slack count.** Long arcs: B from 0, A; B′ from −2A, −A. Short starts: ±3θ: {0, A, 2A, −3A, −2A, −A}; ±6θ:
{0, …, 5A, −6A, …, −A}; the lifts of all three classes sit at these starts. The union of short arcs per start is
≤ λ3′ := max(L23 − 1, m) = 9, 8, 8, 7 at the ±3θ starts and ≤ λ6′ := max(L13 − 1, m) = 4, 3, 2, 3 at the ±6θ-only starts.
Four of the ±3θ starts (0, A, −2A, −A) and four ±6θ starts coincide with long starts, and a short arc from a long start e
lies inside the long arc from e as soon as that long arc has length ≥ λ3′. Only 2A, −3A (±3θ, also ±6θ) and 3A, 4A, 5A, −4A,
−5A, −6A (±6θ only) are not long starts. With U := the number of points on no long arc, PC gives
  U ≤ 1 + 2λ3′ + 6λ6′ + 2(λ3′ − x)⁺ + 2(λ3′ − y)⁺, U_0(m) := 1 + 2λ3′ + 6λ6′ = 43, 35, 29, 33.
Coincidences of starts modulo n only lower U. If x, y < λ3′ both, the long arcs cover ≤ 4(λ3′ − 1) ≤ 32 points and U ≤ 79,
so n ≤ 111, impossible here. Cases:
- (α) x, y ≥ λ3′: s := U_0(m) = 43, 35, 29, 33;
- (β) exactly one of x, y in [1, λ3′ − 1]: s := U_0 + 2(λ3′ − 1) = 59, 49, 43, 45;
- (γ) x = 0 or y = 0 (the other ≥ λ3′): s := U_0 + 2λ3′ = 61, 51, 45, 47.
[proved; also verified by computer: U ≤ s in every case]

**2. Covers** (as in Lemma BB). θ-positions: B = +2, B′ = −2, f = ±3. P(I, J) = I×B + J×B′ + 1×f with I + J = K. The
sub-sums are the even p ∈ [−2J, 2I] and the odd p ∈ [±3 − 2J, ±3 + 2I]. For f = +3 every integer in [2 − 2J, 2I + 1]
(2K = n + 1 values) is reached; for f = −3 every integer in [−2J − 1, 2I − 2] (n + 1 values). Least representatives with
i = 0 or j = 0: M ≤ f + max(2A·I, (n − 2A)·J). B-only = P(K, 0) and B′-only = P(0, K) (same interval argument), with
M ≤ f + K·2A resp. f + K·B′. Bottoms: b_B ≤ m + 2 + (n − 2A − x), b_{B′} ≤ m + 2 + 2A − y, b_f + f ≤ r + 1.

**3. Area claim.** With s ≥ max(U, 1) and n ≥ 6s: D := (n − 2A)²/2 + 2A² − [(n − 2A)x + 2Ay] ≤ 2As, or (A ≤ m + 1 + s and
x ≥ n − A − s). [proved; also verified by computer]
- (1) One of n − 1, …, n − 1 − s is on a long arc: [0, x) wrapping needs 2A ≤ m + 1 + s; [A, A + x) needs x ≥ n − A − s and
  A ≤ m + 1 + s; otherwise y ≥ A − s.
- (2) |B arcs| ≤ 2x and |B′ arcs| ≤ A + y, so y ≥ n − s − A − 2x.
- (3) If x ≥ (n − 2A)/2: D ≤ 2As by (1).
- (4) If x < (n − 2A)/2: the point before n − 2A (with slack s) is on [0, x) (x ≥ n − 2A − s), on [A, A + x) (x ≥ n − 3A − s),
  or on a wrapping B′ arc (which needs 3A ≥ n − m − 1 − s or n − 2A ≤ m + 1 + s). For A ≤ n/4 − s/2 each option contradicts
  x < (n − 2A)/2: the first because n − 2A ≥ 2s (it needs n ≥ 2s, which holds since s ≤ 59), the second by A ≤ n/4 − s/2, and
  the wrap options are void because n > 4(m + 1 + s) (s ≤ 59, n > 252). So A > n/4 − s/2 ≥ n/6, n − 6A < 0, and by (2)
  (n − 2A)x + 2Ay ≥ 2A(n − s − A) + (n − 2A)(n − 6A)/2 = (n − 2A)²/2 + 2A² − 2As. ∎
(Checked by a separately written program for every odd n ∈ [13, 161], m ≤ 3, every A, x, y within their caps with
n ≥ 6·max(u, 1), s = max(u, 1), u the exact uncovered count: 15,154,536 cases, no violation.)

**4. Costs with all lower-order terms.** [proved; constants and roots also computed by computer]
- (α), (β): the proportional split I = ⌈K(n − 2A)/n⌉ (then (n − 2A)J ≤ 2A·I). Σb + M ≤ K(m + 2) + I(n − x) + J(2A − y) + r + 1
  = K(m + 2) + (K/n)[(n − 2A)(n − x) + 2A(2A − y)] + ε[(n − x) − (2A − y)] + r + 1, ε ∈ [0, 1), and the ε-term is
  ≤ n + m + 1 (y ≤ 2A + m + 1); (K/n)[…] = (K/n)(n²/2 + D) ≤ Kn/2 + K·s·2A/n < Kn/2 + Ks. M + r < Kn/4 + (n − 1) + 2r, so
  ⌈(M + r)/n⌉ < K/4 + 5. So C_P < K(m + 2 + n/2 + s + 1/4) + n + m + r + 7 (the bound (BB)). In the sub-case A ≤ m + 1 + s,
  x ≥ n − A − s: B-only, C < K(2m + 3 + 2s) + r + 2 + (2(m + 1 + s)K + 2r)/n.
- (γ), x = 0: y ≥ n − A − s by (2); B′-only: Σb + M ≤ K(m + 2 + n − y) + r + 1 ≤ K(m + 2 + A + s) + r + 1 and
  ⌈·⌉ < K(n − 2A)/n + 2r/n + 1; A + (n − 2A)/n is increasing and A ≤ (n − 1)/2, so C_{B′} < K(m + 2 + (n − 1)/2 + s) + K/n + r +
  2 + 2r/n.
- (γ), y = 0: with no B′ arcs, one of n − 1, …, n − 1 − s lies on [0, x) (x ≥ n − s) or on [A, A + x) (x ≥ n − A − s) by
  §3 (1); B-only: C_B < K(m + 2 + (n − 1)/2 + s) + K(n − 1)/n + r + 2 + 2r/n. (Here x ≥ n − A − s and the cap
  x ≤ n − 2A + m + 1 force A ≤ m + 1 + s, so the B-only cost is in fact K(2m + 3 + 2s) + O(r); the bound used is valid but
  loose.)
With TGT ≥ (r² + 4r − 2)/3 − m, K/n < 1 and 2r/n < 3, each margin is a quadratic in n with leading coefficient 1/12; the
largest real roots are, for m = 0: P 379.71 (s = 59), B′ 375.21, B 381.18 (s = 61); m = 1: 317.8, 313.3, 319.3; m = 2:
279.9, 275.4, 281.3; m = 3: 289.9, 285.3, 291.3. Also n ≥ 6s (s ≤ 59: n ≥ 354) and n ≥ 112 hold. So every odd n ≥ 383 (any m)
closes by hand, the binding case being m = 0, y = 0. (An exact rational evaluation for every odd n ≤ 20001 and m = 0, …, 3
gives the last failing n = 381 (m = 0, B-only; P 379, B′ 375), 319, 281, 291 (m = 1, 2, 3), in agreement with the roots.
With the sharper B-only bound the threshold is set by P (s = 59, root 379.71): every odd n ≥ 381; since 381 = 3·127, the
statement n ≥ 383 for 3 ∤ n is unchanged.)

**5. Exact checks against an independent computation** [verified by computer, separately written programs]. Model: for
each unit A all short arcs present at their maximal lengths (λ3′ at the 6 ±3θ starts, λ6′ at all 12 ±6θ starts; the most
permissive for PC), long arcs x ≤ r + 1 − 2A, y ≤ m + 1 + 2A; PC by direct circle coverage; fill f ∈ {3A mod n, n minus that,
lifts ≤ r}, worst bottoms b = r + 2 − l − d, b_f = r + 1 − f; exact M by enumerating all sub-multisets. For every feasible
(x, y): the actual U is ≤ the slack s of §1, the hand cover for that case has exact cost ≤ the closed form of §4, and the
exact cost is ≤ TGT.
- Every feasible (x, y), n ∈ {383, 385, 389, 391, 433, 499, 541, 607, 677, 679}, m = 0, …, 3 (40 runs): no violation; least
  exact margin of the hand cover, worst over f, 9273 (n = 383, m = 0); hand closed-form margin at least 60.5 over n ≥ 383.
- The PC frontier (which suffices by monotonicity), every odd 3 ∤ n ∈ [101, 701], m = 0, …, 3 (804 runs): U ≤ s and exact
  ≤ hand bound everywhere; the hand cover is ≤ TGT for every n ≥ 135 (last failures n = 133, 109, –, 107 for m = 0, …, 3).
In the PC model of cell C6′ used for n ≤ 385, ±6θ lifts at m = 3 are capped at 1 (a true cap by §C.12); every m = 3 column was
also rerun with lift arcs uncapped, with no failure.

---------------------------------------------------------------------------------------------------------------

### C.12 The A+ caps apply to lift labels

**Statement (A+ for lifts).** Case L, r ≥ 26, m ≤ 3, n = d_1. Let γ = n + ρ ∈ D be a lift (1 ≤ ρ ≤ m, so γ ≤ r) and α ∈ D a
label (any value in [1, r] ∖ {n}, any bottom, lift or not) with α mod n a unit.
- (1, 3) If γ ≡ ±3α (mod n) and l_γ ≥ L13(m) (= 5, 4, 3, 2), then mintop ≤ T − 1.
- (2, 3) The same with 2γ ≡ ±3α (n odd) or 3γ ≡ ±2α (n even) and l_γ ≥ L23(m).
- (gcd 3) The same with gcd(γ, n) = 3, m ≤ 1 and l_γ ≥ LG(m).
Consequently every cap of §C.1 ("±3θ arcs ≤ L23 − 1, ≤ 4 − m next to a ±θ label, ≤ 2 − m for gcd 3"; "±6θ arcs ≤ 4 − m next
to a ±2θ label") holds for lift labels too: a lift's arcs are ≤ min(cap, m + 1 − ρ). [proved; also verified by computer]

*Proof.* The proof of Theorem A+ uses about the bulk label γ only: (a) its residue (for the coverage of the cover
F = 2×α + ⌈(n − 3)/3⌉×γ, resp. 2×α + ⌈(n + 3)/3⌉×γ, resp. (n/3 − 1)×γ + 2×u: the sub-multiset sums in α- or θ-coordinates are
3i + {0, 1, 2}, an interval of length ≥ n; this needs α a unit, not γ); (b) τ_γ ≤ r + 2 − l_γ, which is the Prefix Lemma for
any difference γ ∈ D (Lemma P makes no assumption γ < n); (c) γ ≤ r, so that M ≤ Σ_F d ≤ |F|·r gives the term
⌈(|F| + 1)r/n⌉. The bound C ≤ x(r + 1) + y·min(r + 1, r + 2 − L) + ⌈(x + y + 1)r/n⌉ is therefore the same function of
(r, n, m, L) for a lift, and the range proof of Theorem A+ (r ≥ 26) applies unchanged. ∎

*When it matters.* A lift has l_γ ≤ m + 1 − ρ ≤ m (b_γ ≥ 1, t ≤ 1). So (2, 3) (L23 ≥ 8) and gcd 3 (which would need ρ = 3,
m = 3, while the gcd-3 cap is only for m ≤ 1) are never triggered by a lift, and (1, 3) only at m = 3 (L13 = 2; ρ = 1: l ≤ 3,
ρ = 2: l ≤ 2). The only effect: at m = 3, a lift ρ + n ≡ ±3α (α a unit label in D) has at most 1 edge. This is what the PC
model assumes in cells C5, C8 (±3θ lifts next to a ±θ label, cap 4 − m = 1) and C6′ (±6θ lifts next to the ±2θ edge label,
cap 1). The slacks λ′ = max(cap, m) of Lemma B2 and Theorem C6h are more conservative.

*Computer verification.* Every n ∈ [20, 4000], m = 0, …, 3 with r ≥ 26 and case L, every ρ ≤ m for which a lift can reach L13
(only m = 3, ρ = 1, 2 occur), every α ∈ [1, r] with α mod n a unit and γ ≡ ±3α: worst bottoms, exact least sub-multiset sums,
exact C: 7,956 cases, no coverage or cost failure, least margin 1 (n = 25). With b_γ one larger, 567 of 2,728 cases (n ≤ 400)
fail. The closed form at m = 3, L = 2 for every n ∈ [23, 20000] has least margin 0 (n = 25), never negative. Independently,
every m = 3 PC-model column was rerun with lift arcs uncapped, with no failure.

---------------------------------------------------------------------------------------------------------------

### C.13 Lemma PC for any assignment of j

This section proves Lemma PC (§B.9) in the generality used for |j| ≤ 3 and |j| ≤ 6.

*Setting* (prefix quotient). b_n = 1, 2 ≤ n ≤ r, φ(x) = (r − x) mod n. Q is the graph on Z/n with, for every d ∈ D with n ∤ d,
the edges {y, y + d}, 0 ≤ y ≤ l_d − 1 (l_d the number of H-edges of difference d, pair edges and top edge together). H is
connected if and only if Q is connected.

**Lemma PC (any j).** Let θ be a unit modulo n with representative A. To every d ∈ D with n ∤ d assign any integer j_d with
d ≡ j_d·θ (mod n) and 1 ≤ |j_d| ≤ n − 1. The arcs of d are [iA, iA + l_d) for i = 0, …, j_d − 1 if j_d > 0, and
[−kA, −kA + l_d) for k = 1, …, |j_d| if j_d < 0. If Q is connected, the union U of all arcs of all d misses at most one
point. [proved; also verified by computer]

*Proof.* Position p ∈ Z/n corresponds to the point pθ (a bijection, θ a unit); let g_p be the gap between positions p and
p + 1, labelled by the point pθ. Let {y, y + d} be a Q-edge, y = pθ, so y + d = (p + j_d)θ. Walk from p to p + j_d along the
cycle of positions in the direction of sign(j_d), |j_d| steps: the walk crosses the gaps g_p, …, g_{p+j_d−1} (labels y + iθ,
0 ≤ i < j_d) if j_d > 0, and g_{p−1}, …, g_{p+j_d} (labels y − kθ, 1 ≤ k ≤ |j_d|) if j_d < 0. As y runs over [0, l_d) these
labels run exactly over the arcs of d, so U is the set of labels of gaps crossed by the walks of all Q-edges. Suppose two
distinct gaps g, g′ have labels outside U. Removing g, g′ splits the cycle of positions into two non-empty runs X, Y. Every
Q-edge has its two endpoints joined by its walk, which crosses neither g nor g′, so both endpoints lie in the same run.
Hence no Q-edge joins X to Y, and Q is disconnected. ∎

**Remarks.** (i) Nothing about |j| < n/2 is used: the walk need not be the short way round; the choice of j_d only changes
which (valid) arc set is obtained. In particular PC holds for |j| ≤ 3 (E1, E3: the ±3θ label need not be a unit, only θ) and
for |j| ≤ 6 (±{2θ, 3θ, 6θ}: θ a unit; 6θ need not be). (ii) Lifts ρ + n ≡ jθ are labels like any other: arcs at the same
starts with their own l (≤ m + 1 − ρ). (iii) The segment normal form (the union of nested arcs from one start is the
longest) is immediate, since all arcs from a start begin at that start.

*Computer verification* (written from the definitions). Random profiles (r ∈ [8, 40], b_n = 1, 2n > r + 3, 2–7 further
differences, b ≥ 2 below n), H built from the pair-edge and top-edge definitions, kept if connected; for every unit θ and
j_d the signed residue of d/θ in (−n/2, n/2]: the Prefix Lemma, Q connected, gaps crossed = arc form, and the union misses at
most one point. 5,000 connected profiles, 58,070 (profile, θ) pairs (16,652 with all |j| ≤ 6): no failure; 441 pairs miss
exactly one point. Shortening the longest arc by one gives two or more missed points in 43 of 11,888 pairs.

---------------------------------------------------------------------------------------------------------------

### C.14 Non-generic E3-odd (odd n = 3k, m ≤ 1) above r = 141

**1. Which A, and where the tree sends them.** E3-odd: case L, n odd, 3 | n, m ≤ 1; after the extras of §C.6 and §C.3 (X1,
E3′, CS, CS′, coset pairs for r ∈ [27, 52]) every label is ≡ ±θ, ±2θ or ±3θ, and the ±3θ labels have gcd 3 and (A+ gcd-3
cap, r ≥ 26) at most 2 − m edges. Lifts ρ + n (ρ ≤ 1): ρ ≡ ±3A is impossible (3 | n, 3 ∤ ρ); ρ ≡ ±A only for A = 1; ρ ≡ ±2A
only for A = (n − 1)/2. Short-arc lemma (λ = 2 − m ≤ 2): A is generic if and only if ‖jA‖ ≥ λ + 2 = 4 for j = 1, …, 4.
Since 3 | n, ‖3A‖ ∈ 3Z, 3 ∤ A and n is odd, the non-generic units are exactly A ∈ {1, 2}, A = (n − 1)/2, A = k ± 1 and
A = (n ± 1)/4. So non-generic E3-odd lies in the union of the families A ≤ 9, H9 (w = 1), V2 (c = 3) and Q4 (e = ±1).
(By computer, for every odd n = 3k ∈ [141, 6000], m ≤ 1: 10,415 non-generic (n, m, A), none outside the four families.)
Routing by shape: (i) no ±3θ edge label → Ta′ with LN3-odd (r ≥ 121); (ii) {±2θ, ±3θ} → Lemma BB (stated with 3 | n
allowed); (iii) {±θ, ±3θ} → Lemma B2 (whose proof does not use 3 ∤ n), or the shape-independent families; (iv)
{±θ, ±2θ, ±3θ} → Q4, H9, V2 or A ≤ 9.

**2. No use of 3 ∤ n in the families.** [proved]
- PC for |j| ≤ 3: only θ a unit (§C.13).
- Caps: every family uses the ±3θ cap only as an upper bound (Q4: λ ≤ 9; H9: λ = max(m + w, 9); A ≤ 9: arcs ≤ 9; V2:
  cap ≤ 9 < A − 2c). The gcd-3 cap 2 − m is smaller, hence safe; the citation is A+'s gcd-3 cap, not A+ (1, 3).
- Q4 (e = ±1): the values 3A and n − 3A = A − e, both of gcd 3, are used only as short arcs and as a fill at θ-position ±3
  (coverage is positional). "No lifts" holds at 3 | n. The End-stretch Lemma, reaches, bottoms and rows PG/PA/QG/QAA use
  only residue geometry.
- H9 (w = 1, A = (n − 1)/2): 3A ≡ A − 1, −3A ≡ A + 2 (gcd 3; short starts A, n − 1, A + 2, which is H9's list with w = 1);
  B = n − 1 is short; B′ = 1; the lift n + 1 ≡ B′ at m = 1 is included in H9's structure check. Covers K×B′ + fill and L2*.
- A ≤ 9 (A ∈ {1, 2}): the window argument and the covers (n − 1)×A and ((n + 1)/2)×B + fill (B = 2A a unit, n odd); the lift
  n + 1 ≡ θ occurs only at A = 1, inside the window.
- V2 (c = 3, A = k ∓ 1; ±3θ values 3 and D3 = n − 3, both of gcd 3; no lifts since c > m). Case II: the reacher tables need
  L ≥ A − c > 2, excluded by the cap; the D3 leaves are positional. In the remaining sub-case the helper h_1 = 2A − c − 1 ≡
  −θ − 1 lies outside E1 (the exclusion multiplies by 3 in the safe direction, valid at 3 | n), and it is closed by the
  explicit c = 3, 3 | n lane cover F = 5×A + y×h_1 of §C.9. Case I: Theorem O's steps with the Ta′ patches and LN3-odd (not
  Ta, which assumes 3 ∤ n); Theorem O's L5 (A = (n − 1)/3) is void at 3 | n. Sub-shapes of case I: {±2θ, ±3θ} → BB;
  {±θ, ±3θ} → B2.
- Ta′ and LN3-odd are written for 3 | n. Lemma BB allows 3 | n (s ≤ 6λ + 7 for E3). Lemma B2 does not use 3 ∤ n (Component
  Lemma, the S1′-type cover (n − 1)×unit and L2* use only θ a unit and a cap on the ±3θ arcs); at 3 | n, m ≤ 1 it is used
  with the cap λ = 2 − m.
The reduction to E3 for odd n (Section 5.3) and the case splits of the families are used as proved in their sections.

**3. Arithmetic with the E3 parameters (λ = 2 − m), every r ∈ [142, 6000]** [verified by computer, from the leaf texts]:

| leaf | least margin TGT − C (at) | failures, r ∈ [142, 6000] |
|---|---|---|
| A ≤ 9 (both covers) | 5,505 (r = 142) | 0 |
| H9 (ladder and L2*) | 1,202 (r = 142) | 0 |
| Q4 rows PG / PA / QG / QAA | 1,271 / 773 / 174 / 2,611 | 0 |
| V2 D3a / D3b / D3c / D3d / BL (exact optimum over K ≥ 1) | 2,065 / 1,917 / 1,547 / 3,359 / 3,303 | 0 |
| BB with s = 6λ + 7, n ≥ 6s | 86 (r = 147, m = 0) | 0 |
| B2 every A, s = 6λ + 4 | −669 (r = 147) | 10 (last r = 201) |
| B2 every A, exact s = 6λ + 1 (+1 lift arc at m = 1) | | last failure r = 165 |
| B2 at V2 case I's A = k ± 1 (s = 3λ + 1) | | last failure r = 69 |

So every family leaf closes by its own bounds at every E3 r ≥ 142 (Q4 needs neither cell C9 nor r ≥ 257 here; the binding
row is QG, margin 174 at r = 142); above 6000 the general thresholds of the leaves apply (Q4 n ≥ 541, H9 168, A ≤ 9 91, D3
leaves 27). V2 case I's {±θ, ±3θ} sub-shape (B2 at A = k ± 1) closes for r ≥ 70, and {±2θ, ±3θ} (BB) for every E3 r ≥ 142.
Non-generic E3 {±θ, ±3θ} at r ∈ [142, 165] outside V2 is closed by Q4, H9 or A ≤ 9 (which do not depend on the shape), not
by B2. Covers and M bounds at the E3 parameters: every odd n = 3k ∈ [141, 501], every non-generic unit A, all four fill types,
the D3 leaves at K = 1, 6, …: 5,067 covers, no coverage failure and no M-bound violation.

**4. PC-model cross-check** [verified by computer]. The PC-model program of cell C15 (arbitrary helpers, no BCP, cap
2 − m), with one added cell restricted to non-generic A, reproduces the stored output of cell 15 at r = 99 and r = 141 byte
for byte, and has no failure for every odd n = 3k, m ≤ 1, r ∈ [142, 226] (29 values of r). The model without helpers and
without the BCP condition fails at r = 142 (3 vectors, n = 141, A = k − 1, in Ta′'s V2a territory), so these ingredients are
needed.

---------------------------------------------------------------------------------------------------------------

---------------------------------------------------------------------------------------------------------------

## Appendix D. Final thresholds for B2, Q4, BB, BB-even and Theorem C6h

Each step below is a short addition to a proof of Appendix C. Above each of the earlier thresholds of Appendix C, the
earlier proof applies unchanged, so the new arithmetic only has to hold between the new and the old threshold, and it
is evaluated on a range that overlaps the old one.

| leaf (cell) | threshold in Appendix C | **threshold here** |
|---|---|---|
| B2 {±θ, ±3θ}, odd n (C5) | r >= 346 | **every r >= 172** (r >= 192 with the slack 6λ′ + 4 of §C.4) |
| Q4, A = (n + e)/4 (C9) | r >= 257 (closed form) / n >= 541 | **every r >= 158** with the balanced splits of (2); r >= 159 with the splits of §C.8 |
| BB {±2θ, ±3θ}, odd n (C6) | r >= 392 | **every r >= 138** |
| BB-even {±2θ, ±3θ} (C7) | r >= 385 | **every r >= 125** (with a ±θ label in D: r >= 65) |
| odd ±{2,3,6}θ, 3 ∤ n, Theorem C6h (C6′) | odd n >= 383 | **every odd 3 ∤ n >= 131, every m <= 3** |

Every threshold holds for every m <= 3. The per-m last failures were computed and the largest r was taken.

Notation for all five leaves: TGT = floor(r(r + 4)/3) + n − r; the cost of a cover F is C(F) = Σ_F b + M +
ceil((M + r)/n) (cover form, Section 3.4); m = r − n ∈ [0, 3]; θ is a unit with representative A; l_d is the
arc length of a label d; τ_d = b_d + d <= r + 2 − l_d (Prefix Lemma); b_f + f <= r + 1 for every label f. PC means
that the union of all arcs misses at most one point (Lemma PC for any j, §C.13). The A+ caps include lift
labels (§C.12). "U" is the number of points on no long arc.

### D(1) Lemma B2 (cell C5): every r >= 172
*Setting* (§C.3 and §C.4): case L, n odd (3 | n allowed), m <= 3, every edge label ≡ ±θ or ±3θ,
both classes carry edge labels. The long arcs are x = l_A from 0 and y = l_{A′} from −A, A′ = n − A, A ∈ [1, (n − 1)/2].
The short arcs are the ±3θ arcs at the six starts {0, A, 2A, −3A, −2A, −A}:
- a non-lift arc has length <= λ(m) = 4, 3, 2, 1 (A+(1,3); a ±θ label is in D);
- a lift ≡ ±3θ has length <= m;
- the lift A + n (only if A <= m) starts at 0 and has length <= m + 1 − A <= m.
Arcs from one start are nested, so the union at a start is <= λ′:= max(λ(m), m) = 4, 3, 2, 3. At 3 | n, m <= 1 the
gcd-3 cap 2 − m is smaller, so the same λ′ is valid. 
*Slack.* U <= 6λ′ + 1 =: s = 25, 19, 13, 19 (m = 0..3). (The text of §C.4 used 6λ′ + 4. The extra +3 is
slack because A + n starts at 0, a ±3θ start.)
*Components* (as in §C.3). The complement of the long arcs has at most two components, c1 ending at n − A − 1 and c2
ending at n − 1, with c1 + c2 = U <= s. So either one long label d ∈ {A, A′} has l_d >= n − s (branch S1′), or
x >= n − A − c1 and y >= A − c2 (branch L2*).
- **S1′:** the cover is (n − 1)×d, with b_d <= m + 2 + s − d and M <= (n − 1)d:
  C <= (n − 1)(m + 2 + s) + ceil(((n − 1)² + r)/n).
- **L2*:** the cover is (n − A)×A + (A − 1)×A′ (every residue; M <= A(n − A)), with b_A <= m + 2 + c1 and
  b_{A′} <= m + 2 + c2. Note that c1 belongs to A, the label with n − A copies.
**New step (weighted slack)**. In the L2* branch
  Σb = (n − 1)(m + 2) + (n − A)c1 + (A − 1)c2.
This is linear in (c1, c2) on the simplex c1, c2 >= 0, c1 + c2 <= s. Its maximum there is (n − A)s, because
n − A >= (n + 1)/2 > A − 1. Hence
  **C_{L2*} <= (n − 1)(m + 2) + (n − A)(A + s) + ceil((A(n − A) + r)/n).**
(The cruder bound of §C.4 is Σb by (n − 1)(m + 2 + s). Now the slack costs about ns/2 instead of about ns, since
(n − A)(A + s) <= ((n + s)/2)².)
*Arithmetic* [verified by computer; two independent programs, exact integers]. The
maximum over every A in [1, (n − 1)/2] (non-units included, which is conservative) of max(S1′, L2*) is compared with TGT,
for every odd n in [23, 1199] and m = 0..3. Last failing (n, r):
| variant | m = 0 | m = 1 | m = 2 | m = 3 |
|---|---|---|---|---|
| weighted, s = 6λ′ + 1 | (171, 171) | (135, 136) | (101, 103) | (143, 146) |
| weighted, s = 6λ′ + 4 | (191, 191) | (155, 156) | (119, 121) | (163, 166) |
| unweighted, s = 6λ′ + 4 (§C.4) | (345, 345) | (277, 278) | (209, 211) | (285, 288) |
The two programs agree on every entry. The last row reproduces the 345 / 288 of §C.4. So **B2 holds
by hand for every r >= 172** (every r >= 192 even with s = 6λ′ + 4). Above n = 1199 (indeed above r = 345) the proof of Appendix C
applies.
*Brute force* [verified by computer]. Model: for each unit A, short arcs at maximal length λ′ at
the six starts, x ∈ [0, r + 1 − A], y ∈ [0, m + 1 + A], PC. For every feasible (x, y) the check confirms:
- c1 + c2 <= s;
- the L2* condition holds outside S1′;
- the exact L2* cost with worst bottoms is <= the closed form above;
- the cost of the chosen cover is <= TGT.
Over every odd n in [101, 345] and m = 0..3 (492 runs) there were no violations. The least margin was 314.

### D(2) Theorem Q4 (cell C9): every r >= 158
*Setting* (§C.8): F5, θ a unit, A = (n + e)/4, |e| <= 9, e ≠ 0, both parities. The setting is that of §C.8 with **n >= 155**. The structural case split of Q4 is verified complete for every n in
[86, 20000] (§C.8), which contains this range. Labels:
- long: A, A′ = 3A − e (±θ), B = 2A, B′ = 2A − e (±2θ);
- short: the ±3θ labels 3A and A − e;
- no lifts.
Long starts are K0 = 0, K1 = A, K2 = 2A − e, K3 = 3A − e, with segments S1..S4. The rows are PG, PA, QG and QAA, with
covers C1, C4, C3 and C2 and the bottoms of §C.8:
- P ⇒ b_B <= A + m + 2 + u2;
- Q ⇒ b_A <= A + m + 2 + u2;
- α ⇒ b_{A′} <= m + 2 + u4;
- γ ⇒ b_{B′} <= A + m + 2 + u4;
- u3, u4 <= 1.
*End-stretch fact used* (the d > λ + 1 case of the End-stretch Lemma, §C.8, with its length hypothesis
stated as the proof uses it). If the nearest short start not in K inside S_i is at distance d > λ + 1 before K_{i+1},
and |S_i| >= δ + λ + 2 (δ the widening of the initial zone by a short start within δ of K_i), then u_i <= 1. The
hypothesis "|S_i| >= 2λ + d + δ + 4" written in §C.8 cannot hold literally when d is the distance A − e of a far
short start, and it is not needed in this case. 
**New step (u2 with a ±θ label)**. Let e < 0 and f:= −e, so S2 = [A, 2A + f). The
short starts in S2 are A (= K1), A + f (≡ −3θ) and 2A (≡ +3θ). Short coverage in S2 lies inside
[A, A + f + λ) ∪ [2A, 2A + λ), because arcs from 0 end before A and arcs from 3A + f end before n. If u2 >= 2, the points
K2 − 1 and K2 − 2 = 2A + f − 2 are on no long arc, since long arcs cover only an initial interval of each segment. Both
points are also outside the short coverage when
- f >= λ + 2 (then 2A + f − 2 >= 2A + λ), and
- A >= λ + 2 (then 2A + f − 2 >= A + f + λ).
Two missed points contradict PC, so **u2 <= 1 when e⁻ >= λ + 2**.
*Cap.* With a ±θ label α ∈ D, A+(1,3) gives λ <= 4 − m (3A ≡ 3α and A − e ≡ −3A). The rows that use u2 have such a label:
- QG: Q gives l_A > 0, so A ∈ D;
- PA: α gives l_{A′} > 0, so A′ ∈ D.
QAA uses no u2. Row PG keeps u2 <= 1 + e⁻ (λ <= 9). If no ±θ label is in D, only P ∧ γ is possible, which is row PG.
Hence, in rows QG and PA, **u2 <= 1 + e⁻·[e⁻ <= 5 − m]**, and in row PG u2 <= 1 + e⁻ as before. A >= f + λ + 3 holds
for n >= 155 (A >= 36). 
*Balanced splits* . Covers C1, C3 and C4 are valid for every split:
- C1: I + J = K:= ceil((n + 5)/2), any I ∈ [0, K]; M <= max(IB, JB′) + f.
- C3: I = n − 1 − 2J >= 1; positions ⊇ [−2J, I]; M <= max(IA, JB′ + A).
- C4: I = n − 1 − 2J >= 1; positions ⊇ [−I, 2J]; M <= max(IA′, JB + A′).
The splits used for the threshold are exactly
  **I_PG = ceil(K·B′/n), J_QG = floor((n − 2)A/n), J_PA = floor((n − 2)A′/(2n))**
(equivalently floor((n − 2)A/(2A + B′)) and floor((n − 2)A′/(2A′ + B)), since 2A + B′ = n and 2A′ + B = 2n), with the
other part of each split determined as above.
*Arithmetic* [verified by computer; two independent programs, with the row formulas of §C.8]. Every n in [60, 3000], every e with 4 | n + e and A a unit, and
m = 0..3. Last failing row (r, n, m, e):
| variant | last failing |
|---|---|
| u2 and splits of §C.8 (reproduces 256) | QG (256, 253, 3, −9) |
| u2 of §C.8, balanced splits | QG (244, 241, 3, −9) |
| new u2, splits as written in §C.8 | QG (158, 155, 3, +9) |
| **new u2, balanced splits** | **QG (157, 157, 0, −5), excess 1** |
The two programs agree on every row. So **Q4 holds by hand for every r >= 158** with the balanced splits above, and for
every r >= 159 with the splits as written. Above r = 3000 (indeed for n >= 541) the proof of Appendix C applies.
*Brute force* [verified by computer]. Model: all four long lengths over their caps; ±3θ arcs at maximal
λ = 4 − m when l_A > 0 or l_{A′} > 0, and λ = 9 otherwise; PC. The check computes the actual u2, u3, u4 from the reaches
and confirms:
- the u2 rule above, and u3, u4 <= 1;
- the case split;
- every applicable row's cost, with the balanced splits and worst bottoms, is <= TGT.
Over every n in [158, 170] and m = 0..3 (52 runs, 22M–70M PC-feasible vectors each) there were no violations; the least
margin was 13. At (r, n) = (157, 157), m = 0, 77 vectors exceed TGT by exactly 1, so the threshold 158 is sharp for this
argument. Teeth: with λ = 9 forced, the u2 check fails (u2 up to 10), so the cap 4 − m is load-bearing.

### D(3) Lemma BB (cell C6): every r >= 138; Lemma BB-even (cell C7): every r >= 125
*Setting* (§C.3, §C.6). θ is a unit, A ∈ [1, n/2), B = 2A (starts 0, A, length x), B′ = n − 2A (starts −2A,
−A, length y). The caps are x <= n − 2A + m + 1 and y <= 2A + m + 1. Labels ≡ ±θ carry no edges.
- BB (n odd): K = (n + 1)/2, fill f ≡ ±3θ.
- BB-even (n even, A odd): K = n/2 − 1, f any odd label.
The short arcs are the ±3θ arcs at {0, A, 2A, −3A, −2A, −A}. The union at each start is <= λ3′:= max(L23 − 1, m) =
9, 8, 8, 7. For BB-even with a ±θ label in D ("mode 1") it is λ3′:= max(4 − m, m). ±2θ lifts sit only at long starts,
with length <= m. These caps are from A+ including lifts (§C.12). The covers P(I, J) = I×B + J×B′ + 1×f with I + J = K,
B-only = P(K, 0) and B′-only = P(0, K), their coverage and their M bounds are inherited (§C.3, §C.6,
§C.11).
**Step 1 (absorption)**. A short arc from a long start e lies inside the long arc
from e once that arc has length >= λ3′. The starts 0, A, −2A, −A are long starts.
- (α) x, y >= λ3′: only 2A and −3A contribute, so U <= s_α:= 1 + 2λ3′ = 19, 17, 17, 15 (mode 1: 9, 7, 5, 7).
- x, y < λ3′: all arcs sit at six starts with union <= λ3′ each, so at most 6λ3′ + 1 <= 55 points are covered. This is
  impossible for n >= 56.
(This is the absorption of Theorem C6h, §C.11, with the ±6θ class empty.)
**Step 2 (one long class short)**. Let x < λ3′ <= y. Treat the B arcs as short, so the
union at 0 and at A is <= λ3′. The points on no B′ arc number at most s_g:= 1 + 4λ3′, coming from the starts 0, A, 2A,
−3A (−2A and −A are absorbed). Two arcs of length y cover at most 2y points, so **2y >= n − s_g**. Take the B′-only cover
P(0, K), with b_{B′} <= m + 2 + 2A − y and M <= f + K·B′. Then
  Σb + M <= K(m + 2 + n − y) + r + 1, C <= K(m + 2 + n − y) + r + 1 + ceil((2r + K(n − 2A))/n),
which is decreasing in y, with y = ceil((n − s_g)/2) worst. If that y exceeds the cap 2A + m + 1, the case is void. The
case y < λ3′ <= x is symmetric: B-only, 2x >= n − s_g, C <= K(m + 2 + n − x) + r + 1 + ceil((2r + 2AK)/n).
**Step 3 (case α)** (as in §C.3 and §C.11). The P cover with the proportional split uses the area claim D <= 2As_α (
§C.3 steps (1)–(4) = §C.11), which needs n >= 6s_α and n > 4(m + 1 + s_α):
- odd n: Σb + M <= K(m + 2) + (K/n)(n²/2 + D) + (n + m + 1) + r + 1, and ceil((M + r)/n) with M <= r + 2A·I,
  I = ceil(K(n − 2A)/n);
- even n: the rounding rule of §C.6 gives + n in place of n + m + 1, and M <= r + K·2A(n − 2A)/n + n.
In the small-A subcase (A <= m + 1 + s_α, x >= n − A − s_α) use B-only with cost K(m + 2 + A + s_α) + r + 1 +
ceil((2r + 2AK)/n). Since it is not known which alternative of the area claim holds, the larger of the two bounds is
taken.
*Arithmetic* [verified by computer; two independent programs, exact rationals]. For
every A (the second program: units only; the results agree), every n up to 1499 and m = 0..3, the maximum over the three cases is
compared with TGT, together with the side conditions of case α. Last failing (n, r):
| | m = 0 | m = 1 | m = 2 | m = 3 |
|---|---|---|---|---|
| BB, odd n | (137, 137) | (123, 124) | (121, 123) | (107, 110) |
| BB-even | (124, 124) | (108, 109) | (108, 110) | (92, 95) |
| BB-even, mode 1 | (64, 64) | (48, 49) | (36, 38) | (44, 47)* |
\* fails only the side condition n > 4(m + 1 + s_α); the cost holds there.
The binding case is α (the P cover) at A ≈ n/2. So **BB holds by hand for every r >= 138 and BB-even for every
r >= 125** (r >= 65 with a ±θ label in D). Above r = 391 / 384 the proofs of Appendix C apply.
*Brute force* [verified by computer]. Model: PC, every unit A (odd A for even n), short arcs at
maximal λ3′, x and y over their caps. The check confirms:
- x, y < λ3′ is never feasible;
- in case α, U <= s_α and (D <= 2As_α or the small-A subcase);
- if x < λ3′ then 2y >= n − s_g, and symmetrically;
- the chosen cover's cost with worst bottoms is <= TGT.
Ranges: odd n in [101, 201] and n = 251, 301, 351, 391 for BB; even n in [100, 200] and n = 250, 300, 350, 384 for
BB-even; every m (440 runs). There were no violations. Least margins: 60 for BB, 245 for BB-even. Teeth: asking for
2y >= n − s_g + 30 produces violations.

### D(4) Theorem C6h (cell C6′): every odd 3 ∤ n >= 131, every m <= 3
*Setting and inherited inputs* exactly as Theorem C6h (§C.11): odd n, 3 ∤ n, every edge label ≡ ±2θ, ±3θ or
±6θ, each class with an edge label, and the same long arcs, caps and covers as in (3). The short arcs are:
- ±3θ at {0, A, 2A, −3A, −2A, −A}, union per start <= λ3′ = 9, 8, 8, 7;
- ±6θ at {0, …, 5A, −6A, …, −A}, <= λ6′ = 4, 3, 2, 1.
At m = 3, a lift ≡ ±6θ carries <= 1 edge by §C.12. (§C.11 used 3 there, which is more conservative; with 3 the
arithmetic below also has no failure at n >= 131.) In case α the starts that are not long starts are 2A, −3A
(λ3′) and 3A, 4A, 5A, −4A, −5A, −6A (λ6′).
*Absorption and both-short*:
- Step 1 of (3) applies verbatim.
- x, y < λ3′ both is impossible: at most 6λ3′ + 6λ6′ + 1 <= 79 < 131 points are covered.
- In the case x < λ3′ (then y >= λ3′) the B arcs are reclassified as short, with bound λ3′ at 0 and A. The case
  y < λ3′ is symmetric.

**(4.2) Activity Lemma**. Let E be a set of long starts such that every long arc has
length >= 1 and starts in E. Let P be the set of the other short starts, where the union of the short arcs at p ∈ P is
<= λ_p; short arcs from starts in E lie inside long arcs (absorption). Let G be the set of points on no long arc.
(a) Every component (maximal interval) of G is [e − c, e) with e ∈ E. Indeed, e is long-covered by an arc that does not
    contain e − 1, and that arc starts at e.
(b) All but at most one point of G lie on short arcs from P (PC).
(c) For a component C = [e − c, e), let S_C be the set of p ∈ P whose arcs meet C. Then S_C is a *valid chain for e*:
    [e − c, e) is covered by the arcs of S_C except for at most one point, and every p ∈ S_C has (e − p) mod n < c + λ_p.
    Arcs shorter than λ_p only shrink coverage, so S_C is valid also for the caps λ_p.
(W) Window. If p ∈ S_C lies before C at distance d = (e − p) mod n, then d <= 1 + Σ_{q ∈ S_C} λ_q <= 1 + Σ_{q ∈ P} λ_q.
    *Proof:* c <= 1 + Σ_{q ≠ p} ℓ_q + (ℓ_p − (d − c)) (the arcs of S_C cover all of C but one point, and the arc of p
    covers at most ℓ_p − (d − c) points of C), so d <= 1 + Σ_{q ∈ S_C} ℓ_q. 
Let Act_e be the union of all valid chains for e. It is computed as a greatest fixpoint:
- start with every p ∈ P at distance 1, …, 1 + Σλ before e (allowed by (W));
- let c be the largest c such that [e − c, e) has at most one point uncovered by the current set;
- drop every p with (e − p) mod n >= c + λ_p;
- repeat until nothing is dropped.
A valid chain is never dropped, because c only grows with more starts. The terminal set is itself a valid chain, so it
is the largest one. Then
  **U <= 1 + Σ_{p ∈ ∪_e Act_e} λ_p.**
*Proof.* Every point of G except one lies on an arc of some p ∈ S_C ⊆ Act_e, where C is the component of that point. ∎
(For generic A every Act_e is empty and U <= 1. A coarser valid version declares p active when it is linked to E by
steps of length <= max λ + 1.)
Applications:
- case α: E = {0, A, −2A, −A}, giving s_α(A);
- x < λ3′: E = {−2A, −A}, with λ = λ3′ also at 0 and A, giving s_x(A);
- y < λ3′: E = {0, A}, symmetrically, giving s_y(A).
In case α the single-class covers may also be used: B′-only with 2y >= n − s, where s is the Activity-Lemma slack with
E = {−2A, −A} and bound max(λ3′, x-cap) at 0 and A; B-only symmetrically.

**(4.3) Generalized area claim**. In step (4) of the area claim (§C.11), let A > n/4 − s/2. Step (2) gives y >= n − s − A − 2x, hence
  (n − 2A)x + 2Ay >= 2A(n − s − A) + x(n − 6A).
- If n − 6A < 0, then x < (n − 2A)/2 gives the old conclusion D <= 2As.
- If n − 6A >= 0, then x >= 0 gives **D <= 2As + (n − 2A)(n − 6A)/2**.
For A <= n/4 − s/2 the contradiction argument of step (4) goes through the four options:
- x >= n − 2A − s contradicts x < (n − 2A)/2 when n − 2A >= 2s, i.e. when **n >= 2s**;
- x >= n − 3A − s contradicts it when A <= n/4 − s/2;
- the N2 wrap (3A >= n − m − 1 − s) is void when n > 4(m + 1) − 2s;
- the N1 wrap (n − 2A <= m + 1 + s) is void when n > 2(m + 1).
These hold: s <= 1 + 2·9 + 6·4 = 43 < 65 <= n/2, and every computed s_α is <= 22 for n in [131, 381]. So the hypothesis
n >= 6s of the area claim is replaced by the extra term Ext(A):= (n − 2A)·max(0, n − 6A)/2, used only when 4A > n − 2s.
The computation applies it only there; Ext >= 0, so it is always safe. Step (3) (x >= (n − 2A)/2) and the small-A alternative
(A <= m + 1 + s, x >= n − A − s) are unchanged.
*Costs*. Case α takes the minimum of three bounds:
- P with the proportional split, Σb + M <= K(m + 2) + (K/n)(n²/2 + 2As_α + Ext) + (n + m + 1) + r + 1 and
  ceil((2r + 2AI)/n), taken as a max with the small-A B-only cost K(m + 2 + A + s_α) + r + 1 + ceil((2r + 2AK)/n);
- B′-only and B-only with their alternative slacks.
In case x < λ3′, B′-only gives K(m + 2 + n − y) + r + 1 + ceil((2r + K(n − 2A))/n) with y = ceil((n − s_x)/2). The case
is void if y exceeds its cap. The case y < λ3′ is symmetric.
*Arithmetic* [verified by computer; two independent programs, the first with the fixpoint rule for the slacks]. For every odd 3 ∤ n in [101, 799], every unit A and m = 0..3, the bounds of each case
are compared with TGT. Last failing n: **127, 109, 101, none** (m = 0..3). The two programs agree, including the number
of failing (n, A) (86, 20, 3, 0) and the failing A. The second program was also run without the window and with a stop at long
starts, with identical results. The per-A slacks (s_α, s_x, s_y) agree for every n in [131, 381], every m and every A
(39,172 triples, 0 differences); max s_α = 22, and s_x, s_y <= 40. So **every odd 3 ∤ n >= 131 closes, every m <= 3**.
For n >= 383 the proof of Appendix C also applies.
*Nature of this leaf.* For n in [131, 381] the leaf is "hand lemma + exact finite evaluation": the Activity Lemma and
the generalized area claim are proved by hand, and the per-A slacks are computed exactly by computer from the lemma's
condition. No closed form per non-generic family is written.
*Brute force* [verified by computer; two independent programs]. Short arcs are at maximal length, which suffices because
every checked quantity depends only on (x, y) and PC-feasibility is monotone in the short lengths. The lemma itself does
not assume maximal lengths.
- First program: m = 0 for odd 3 ∤ n in [101, 401]; m = 1..3 to n = 251; plus BB and BB-even shapes. 179,374,105
  feasible configurations, 0 violations of U <= s_α, D <= 2As_α + Ext (unless small-A), n − |B′ arcs| <= s_x and
  n − |B arcs| <= s_y.
- Second program: every n in [131, 381], every m, A and x, with the exact least feasible y. 1,995,048 frontier
  configurations, 0 violations of the same checks and of "the best of the three covers <= TGT" (least margin 410).
  Also random short lengths, n in [131, 199]: 7,182,191 configurations, 0 violations.
- Teeth: s_α − 1, s_x − 1 and s_y − 1 each produce violations, so the slacks are attained.

### D(5) Seams
With these thresholds every leaf of this appendix meets the range covered in the quotient model and in the PC model
(Section 4.4): B2 (Q $r$ 57–197, hand 172+), Q4 (Q $r$ 59–197, hand 158+), BB odd (Q $r$ 59–300, hand 138+), BB-even
(Q $r$ 24–300, hand 125+), odd $\pm\{2,3,6\}\theta$ (Q odd $n$ 29–133 for every $m$, hand $n\ge131$). Above the earlier
thresholds (B2 346, Q4 $n\ge541$, BB 392, BB-even 385, C6h $n\ge383$) the proofs of Appendix C apply unchanged.

---------------------------------------------------------------------------------------------------------------

## Appendix E. Proofs of Lemmas 5.1, 5.2 and Theorem 6.1

Notation is that of Sections 3–6. In E.1 and E.2, $G=(\mathbb Z/n)^*/\{\pm1\}$, ratios of label classes are taken in $G$
(or, for gcd-2 classes, modulo $\pm$), and "compatible" is meant in the sense of Section 5.3.

### E.1 The odd-$n$ lemma (Lemma 5.1)

**Proof of Lemma 5.1(a).** Let $G=(\mathbb Z/n)^*/\{\pm1\}$ and $\varphi:\mathbb Z^2\to G$, $\varphi(a,b)=[2^a3^b]$ (2 and 3 are units). On
$\mathbb Z^2$ use the word norm for the generators $e_1,e_2,e_1-e_2$: $|(a,b)|=|a|+|b|$ if $ab\ge0$ and $\max(|a|,|b|)$ if
$ab<0$. This is the hexagonal norm of that generating set; it is subadditive. Let $B_k$ be the ball of radius $k$. Then
$\varphi(B_1)=\{1,2,1/2,3,1/3,2/3,3/2\}$ modulo $\pm$, so compatible $x,y$ have $y/x\in\varphi(B_1)$ (only this direction is
used).

Assume $\ker\varphi\cap B_3=\{0\}$. Let $S$ be a set of pairwise compatible classes and fix $\alpha\in S$. For $x\in S$ choose
$v_x\in B_1$ with $\varphi(v_x)=x/\alpha$ ($v_\alpha=0$); $v_x$ is unique, since two choices differ by an element of
$\ker\varphi\cap B_2=\{0\}$. For $x,y\in S$, $y/x=\varphi(v_y-v_x)\in\varphi(B_1)$, so $\varphi(v_y-v_x)=\varphi(h)$ for some $h\in B_1$;
then $v_y-v_x-h\in\ker\varphi$ has norm at most $3$, hence is $0$, and $v_y-v_x=h\in B_1$. So $\{v_x:x\in S\}$ is a clique of
the triangular lattice graph on $\mathbb Z^2$ (steps $\pm e_1,\pm e_2,\pm(e_1-e_2)$).

The neighbourhood of $0$ in that graph is the 6-cycle $e_1,\ e_1-e_2,\ -e_2,\ -e_1,\ e_2-e_1,\ e_2$ (consecutive elements
differ by a step; non-consecutive ones have distance 2). A 6-cycle is triangle-free, so a clique has at most 3
vertices, and the triangles through $0$ consist of $0$ and two consecutive vertices of the cycle. Each of these six
triangles is a translate of $T_1=\{0,e_1,e_2\}$ or of $T_2=\{0,e_1,e_1-e_2\}$:
$\{0,e_1,e_1-e_2\}=T_2$; $\{0,e_1-e_2,-e_2\}=-e_2+T_1$; $\{0,-e_2,-e_1\}=-e_1+T_2$; $\{0,-e_1,e_2-e_1\}=-e_1+T_1$;
$\{0,e_2-e_1,e_2\}=(e_2-e_1)+T_2$; $\{0,e_2,e_1\}=T_1$. Since $\varphi$ is a homomorphism, the image of $v+T_1$ is
$t\cdot\{1,2,3\}$ and the image of $v+T_2$ is $t\cdot\{1,2,2/3\}=\{2s,3s,6s\}$, with $t=\alpha\varphi(v)$ and $s=t/3$, a unit
because $3\nmid n$. Hence $S\subseteq\pm\{t,2t,3t\}$ or $S\subseteq\pm\{2s,3s,6s\}$.

Kernel: $(a,b)\in\ker\varphi$ iff $2^a3^b\equiv\pm1$, i.e. $n$ divides $2^{a^+}3^{b^+}\mp2^{a^-}3^{b^-}$. For $0<|(a,b)|\le3$
these numbers are: for $ab\ge0$, $2^a3^b\mp1$ with $a,b\ge0$, $1\le a+b\le3$, giving
$\{1,2,3,4,5,7,8,9,10,11,13,17,19,26,28\}$; for $ab<0$, $2^a\mp3^b$ with $1\le a,b\le3$, giving
$\{1,5,7,11,13,17,19,23,25,29,31,35\}$ (e.g. $27\mp2=25,29$; $27\mp4=23,31$; $27\mp8=19,35$). The odd $n>1$ with $3\nmid n$
that divide one of these numbers are exactly $5,7,11,13,17,19,23,25,29,31,35$. For every other odd $n$ with $3\nmid n$,
$\ker\varphi\cap B_3=\{0\}$. ∎

**Proof of Lemma 5.1(b).** Now compatible ratios lie in $\pm\{1,2,1/2\}=\varphi'(B_1)$ for $\varphi':\mathbb Z\to G$, $a\mapsto[2^a]$, with
norm $|a|$. The same argument applies if $\ker\varphi'\cap[-3,3]=\{0\}$, i.e. $n\nmid 2^k\mp1$ for $k=1,2,3$, i.e.
$n\nmid1,3,5,7,9$; for odd $3\mid n$ this excludes only $n=3$ and $n=9$. Cliques of $\mathbb Z$ with step 1 are edges
$\{v,v+1\}$, with image $t\{1,2\}$. ∎

### E.2 The even-$n$ lemma (Lemma 5.2)

**Proof of Lemma 5.2.** Two facts. (F1) For a unit $x$: $(1+N)x\equiv x+N$ if $4\mid n$ or $N$ is odd ($x$ odd, so $Nx\equiv N\pmod{2N}$); for
$4\mid n$, $x+N$ is a unit; for $N$ odd, $x+N$ is even, of gcd 2. For a gcd-2 class $e$, $(1+N)e\equiv e$. (F2) For $4\mid n$
and $n\ge8$, $(1+N)^2\equiv1$ and $1+N\not\equiv\pm1$; so $x\mapsto x+N$ is a fixed-point-free involution on unit classes
("twins").

*The unit part $U$ of $S$.* (U1) If $3\mid n$, then $\pm3x$ is not a unit, so by (UU) distinct units of $S$ are twins;
twins exist only if $4\mid n$. So $|U|\le2$ and $U\subseteq\{x,x+N\}$.
(U2) Let $4\mid n$, $x,x+N\in U$ and $y\in U$ another class. By (UU), $y\equiv\pm sx$ with $s\in\{3,3^{-1}\}$ (the option
$y\equiv\pm(1+N)x$ would give $y=x+N$). Then $y\equiv\pm s(1+N)(x+N)$ by (F2), and (UU) for the pair $(x+N,y)$ needs
$s(1+N)\equiv\pm1,\pm3,\pm3^{-1}$ or $\pm(1+N)$. The value $\pm(1+N)$ gives $s\equiv\pm1$ ($n\mid2,4$); $\pm s$ gives
$1+N\equiv\pm1$, excluded by (F2); $\pm s^{-1}$ gives $s^2(1+N)\equiv\pm1$, i.e. (for both $s$) $9(1+N)=9+N\equiv\pm1\pmod{2N}$
(as $9N\equiv N$), i.e. $2N\mid N+8$ or $2N\mid N+10$, i.e. $N\in\{8\}$ or $N\in\{2,10\}$, i.e. $n\in\{4,16,20\}$. So for
$n\notin\{4,16,20\}$: twins imply $U=\{x,x+N\}$.
(U3) No twins. Then any two distinct classes of $U$ have ratio exactly $\pm3^{\pm1}$. If $x,y,z\in U$ are distinct, write
$y\equiv\pm3^ax$, $z\equiv\pm3^bx$ with $a,b\in\{\pm1\}$; $a=b$ would give $y\equiv\pm z$, so $b=-a$ and $z\equiv\pm3^{-2a}y$. (UU) for
$(y,z)$ needs $3^{-2a}\equiv\pm3^{\pm1}$, i.e. $3\equiv\pm1$ or $27\equiv\pm1\pmod n$, i.e. $n\mid2,4,26$ or $28$: even
$n\in\{2,4,14,26,28\}$. Outside these, $|U|\le2$ and $U=\{x\}$ or $\{x,3x\}$ ($3\nmid n$). At $n\in\{14,26,28\}$,
$U\subseteq\{x,3x,9x\}$ (a fourth $w$ would have $w\equiv\pm3^{\pm1}x\in\{3x,9x\}$, as $3^{-1}\equiv\pm9$).

*Adding the gcd-2 class $e$* (at most one, by (GG)). Let $P(x)$ be the set of gcd-2 classes allowed next to the unit $x$ by
(UG): $\pm2x$, $\pm(x+N)$ ($N$ odd only, by (F1)), $\pm(2/3)x$ ($3\nmid n$ only; if $3\mid n$, $3e\equiv\pm2x$ is impossible
modulo 3).
(G1) $U=\{x,3x\}$, $3\nmid n$: $e\in P(x)\cap P(3x)$. Always $e=2x$ works; other coincidences: if $4\mid n$,
$P(x)=\pm\{2x,(2/3)x\}$ and $P(3x)=\pm\{6x,2x\}$; $(2/3)x\equiv\pm6x$ iff $2\equiv\pm18$ iff $n\mid16,20$; $(2/3)x\equiv\pm2x$ or
$2x\equiv\pm6x$ iff $n\mid4,8$; so $n\in\{4,8,16,20\}$. If $N$ is odd, all candidates are even, and even residues agree
modulo $2N$ iff they agree modulo $N$; modulo $N$, $N+1\equiv1$, so we compare $\pm\{2,1,2/3\}$ with $\pm\{6,3,2\}$ (times $x$):
$1\equiv\pm3$ ($N\mid2,4$), $1\equiv\pm6$ ($N\mid5,7$), $1\equiv\pm2$ ($N\mid1,3$), $2\equiv\pm3$ ($N\mid1,5$), $2\equiv\pm6$
($N\mid4,8$), $2/3\equiv\pm3$ ($N\mid7,11$), $2/3\equiv\pm6$ ($N\mid16,20$), $2/3\equiv\pm2$ ($N\mid4,8$). For odd $N$ with
$3\nmid N$: $N\in\{1,5,7,11\}$, $n\in\{2,10,14,22\}$. So outside $\{2,4,8,10,14,16,20,22\}$, $U=\{x,3x\}$ forces $e=2x$.
(G2) $U=\{x,3x,9x\}$ at $n=26,28$: $e=2x$ would need $2x\in P(9x)$. For $n=28$, $P(9x)=\pm\{18x,6x\}$, and $2\equiv\pm18$ or
$\pm6\pmod{28}$ fails. For $n=26$ ($N=13$), modulo 13, $P(9x)/x=\pm\{18,9,6\}=\pm\{5,9,6\}$, and $2\notin\pm\{5,6,9\}$. So
there is no $e$, and $S\subseteq\pm\{x,3x,9x\}$; this set is compatible since $27\equiv1\pmod{26}$ and $27\equiv-1\pmod{28}$,
so $9\equiv\pm3^{-1}$.

*Assembly.* Let $n$ be even, $n\notin E:=\{2,4,8,10,14,16,20,22,26,28\}$. By (U1)–(U3),
$U\in\{\{x\},\{x,x+N\}\ (4\mid n),\{x,3x\}\ (3\nmid n)\}$.
- $U=\{x\}$: $S=\{x\}\subseteq\Sigma_3$; or $e\equiv\pm2x$: $\Sigma_3$ with $\theta=x$; or $e\equiv\pm(x+N)$ ($N$ odd): $\Sigma_1$; or
  $3e\equiv\pm2x$: $\theta:=3^{-1}x$, $e\equiv\pm2\theta$, $x=3\theta$, $S\subseteq\Sigma_4$.
- $U=\{x,x+N\}$, $4\mid n$: $S\subseteq\Sigma_1$; with $e\in P(x)=\pm\{2x,(2/3)x\}$: $e\equiv\pm2x$ gives $\Sigma_2$;
  $e\equiv\pm(2/3)x$ needs $3\nmid n$, and with $\theta:=3^{-1}x$ we get $x=3\theta$, $x+N=3\theta+N$, $e\equiv\pm2\theta$: $\Sigma_5$.
- $U=\{x,3x\}$: $S\subseteq\Sigma_4$ with $\theta=x$, since $e=2x$ by (G1).

Hence $S$ lies in a shape. For $n\in\{26,28\}$ the same steps run unchanged except (U3), where $U=\{x,3x,9x\}$ is added,
and (G2) shows that it takes no $e$; so the only non-shape maximal sets are $\pm\{\theta,3\theta,9\theta\}$, which lie in no
shape (every shape has at most two unit classes). In the strip at $r\ge26$ we have even $n\ge24$; $n=24$ is covered by
(U1). ∎

**Computer check of Lemma 5.2.** A clique enumeration with the rules (UU), (UG), (GG) written as congruences without
inverses, over all unit and gcd-2 classes, for every even $n\in[4,2000]$: the maximal compatible sets that contain a
unit and lie in no shape occur exactly at $n=14,16,20,22,26,28$; at $26$ and $28$ they are the sets $\pm\{\theta,3\theta,9\theta\}$.
Two further, separately written enumerations (one by Bron–Kerbosch for every even $n\in[26,2000]$, one by ordered
extension over all 367,769 maximal cliques containing a unit for every even $n\in[4,2000]$) give the same result. The sets
$\pm\{\theta,3\theta,9\theta\}$ at $n=26,28$ are closed by an exhaustive enumeration for $r\in[26,31]$, i.e. every $r$ with
$m\le3$ (Section 6.1, item (F)).

### E.3 Soundness of the quotient model (Theorem 6.1)

**Proof of Theorem 6.1.** Step 1 (Prefix Lemma and corollary). By the Prefix Lemma (§B.3), for $d\in D\setminus\{n\}$,
$l_d=r+1+t_d-b_d-d$ with $t_d\in\{0,1\}$ and $t_d=1\iff(b_d\ge2$ and $l_d,l_d+d\in D)$; for $d\notin D$, $l_d=0$. Since
$b_n=1$, the $n$-edges $\{x,x+n\}$, $x\in[1,r-n]$, make every residue class of $[1,r]$ modulo $n$ a path, and every class is
non-empty because $r\ge n$. Since $2n>r+3$, $n$ is the only multiple of $n$ in $[1,r]$. Under $y=r-u$, where $u$ is the
upper endpoint of an $H$-edge, the edges of difference $\delta$ map to $\{y,y+\delta\}$ with $y\in[0,l_\delta-1]$ (the top edge
to $y=l_\delta-1$). Contracting the paths, $H$ is connected if and only if $Q(l)$ is connected, where $Q(l)$ is the graph
on $\mathbb Z/n$ with edges $\{y,y+d\}$, $0\le y<l_d$. Labels with $l_d=0$ contribute no edge of $Q$, so only edge labels
enter $Q(l)$.

Step 2 (length bounds). $t_d=1$ needs $b_d\ge2$, and $b_d\ge1$ always; hence $l_d\le r-d$ for every $d$. Program B uses the
bound $\mathrm{LMAX}_d=\min(r-d,n)$ for $d<n$ and $\min(r+1-d,n)$ for $d>n$; Program C uses $\min(r-d,n)$. Edges with $y\ge n$
repeat edges with $y-n$, so $c_d:=\min(l_d,n)$ is also $Q$-connected, and $c\le\mathrm{LMAX}$.

Step 3 (worst bottoms and monotonicity). For every vector $V\le c$,
$b_d=r+1+t_d-l_d-d\le r+2-l_d-d\le r+2-V_d-d$. In the cover form, $C(F)$ depends on $b$ only through $\sum_Fb$, since $M$
depends only on the label values; so $C$ is increasing in $b$. Every cover that the program finds at the worst bottoms
$r+2-V_d-d$ is therefore a cover for $b$. Every cover family used lies in $D$: the evaluated vectors contain only labels
with $V_d>0$, which are edge labels; the prune keys contain only labels with $c_d>0$ and the label being cut, with
$c_i\ge\mathrm{lcut}\ge1$; the refinement keys contain edge labels and the helpers of the branch in question; and cached
families are rejected when one of their labels is missing from the key.

Step 4 (the enumeration reaches a vector $V\le c$). *Program B.* Follow the branch of the depth-first search that sets every
non-$A$ label $i$ to $c_i$. At label $i$, if $c_i\ge\mathrm{lcut}$, the prune cover has as decided labels exactly the values
$c$ on the path, plus label $i$ at $\mathrm{lcut}\le c_i$; by Step 3 it certifies $b$. Otherwise the path continues to the
leaf. There $g(v)=\min\{l_{A'}: Q\text{ connected}\}$ is computed exactly, because connectivity is monotone in the lengths;
the staircase point $(v^*,g(v^*))$, with $v^*$ the largest recorded $v\le c_A$, satisfies $g(v^*)=g(c_A)\le c_{A'}$. For
class strings without the class $1$ (such as $J=23$ and $J=236$) the index of $A$ or of $A'$ in the label list is absent,
and the staircase reduces to a single point or to a one-sided search, with the same argument. So a vector $V\le c$ is
evaluated. *Program C.* It follows a minimal $Q$-connected vector $V\le c$ (minimal vectors exist by lowering). Its three
extra cuts are sound: the kill list uses single labels and pairs at the maximal bottoms $r+1-d$, which are $\ge b$; the
compatibility filter removes only completions containing a killed single or pair; and the leaf "prefix already
$Q$-connected, rest $0$" is reached for minimal $V$, since a minimal $V$ has no connected proper prefix with positive entries
left over.

Step 5 (refinement branches). Take a label $d$ with $V_d>0$. If $l_d>V_d$, then $b_d\le r+1-V_d-d$: branch $t=0$. If
$l_d=V_d$ and $t_d=0$, then $b_d=r+1-V_d-d$: also branch $t=0$. If $l_d=V_d$ and $t_d=1$, then $b_d=r+2-V_d-d\ge2$, and
the helpers $h\in\{V_d,V_d+d\}$ lie in $D$, with $h\le r$, $b_h\le r+1-h$, and $b_h\ge2$ if $h<n$: branch $t=1$. So $b$ lies in
one of the program's branches. Every branch the program drops is impossible for $b$: "upper bound below lower bound"
violates $b\ge1$ (or $b\ge2$ below $n$); a helper $>r$, or a helper below $n$ with upper bound $<2$, cannot be in $D$; a BCP
at the upper bounds gives, since $b\le$ the upper bounds, a BCP of $b$, contradicting case L. (In branch $t=1$ Program B allows
$b\ge1$ for helpers $d>n$, where $b\ge2$ holds; this is weaker and still sound.) Every remaining branch has a cover at
its upper bounds, valid for $b$ by Step 3. Helpers are taken at arbitrary values in $[1,r]$, not restricted to $U(A)$.

Conclusion: no failure at $(n,m,J)$ implies $\operatorname{mintop}(b)\le T-1$ for every such $b$. ∎
