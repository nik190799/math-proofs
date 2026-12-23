# Opposite lists without a common colour in a 40-vertex example

**Background.** Let $`n(k)`$ be the least number of vertices of a bipartite graph that is not $`k`$-choosable ([Erdős problem 629](https://www.erdosproblems.com/629)). Hanson, MacGillivray and Toft [1] proved $`n(4)\le 40`$. In their examples every list on one side has a colour in common with every list on the other side. They asked whether this must always be so when the number of vertices is $`n(k)`$.

**Theorem.** There is an assignment of lists of 4 colours to the vertices of $`K_{20,20}`$, with 16 colours in all, such that

1. the graph has no proper colouring from its lists,
2. it gets one as soon as any vertex is removed, and
3. 24 pairs of lists on opposite sides have no common colour.

**Corollary.** If $`n(4)=40`$, the answer to the question of Hanson, MacGillivray and Toft is no, already for $`k=4`$.

The value $`n(4)=40`$ is claimed in a computer-assisted preprint of A. Castro Puertas [2], which is not peer reviewed. The theorem does not depend on it.

## The example

The colours are the 16 vectors of $`(\mathbb{Z}/2)^4`$, written as the numbers 0 to 15 in binary. Addition is then bitwise XOR. A plane is $`\{0,a,b,a+b\}`$ with $`a\ne b`$ both nonzero, and is written below by its three nonzero vectors. A plane has four translates, which split the 16 colours into four sets of 4.

- **Side A:** all translates of the planes {1, 10, 11}, {1, 14, 15}, {3, 13, 14}, {7, 8, 15}, {7, 10, 13}.
- **Side B:** all translates of the planes {2, 4, 6}, {2, 9, 11}, {3, 5, 6}, {4, 8, 12}, {5, 9, 12}.

Each side has 5 · 4 = 20 lists. Each nonzero vector lies in exactly two of the ten planes, so any two colours lie together in exactly two of the 40 lists.

## Proof

Suppose the graph had a proper colouring from the lists. Paint red the colours used on side A and blue all others. Then no list of A is all blue and no list of B is all red. So statement 1 follows if every blue/red painting of the 16 colours has an all-blue list in A or an all-red list in B. Conversely, a painting with neither gives a proper colouring: each vertex of A takes a red colour of its list, each vertex of B a blue one. So statement 2 says that after any one list is removed, some painting has neither.

Both are finite checks over the $`2^{16}=65536`$ paintings, done by `check.py`.

For statement 3, let $`P`$ be a plane of A and $`Q`$ a plane of B. If $`P\cap Q=\{0\}`$, every translate of $`P`$ meets every translate of $`Q`$ in one colour. If $`P\cap Q=\{0,v\}`$, each translate of $`P`$ meets two translates of $`Q`$ and misses the other two, which gives $`4\cdot 2=8`$ disjoint pairs. The only nonzero vectors that lie in both a plane of A and a plane of B are 3, 8 and 11, each in one plane of either side, and they give three different pairs of planes. This makes $`3\cdot 8=24`$ disjoint pairs. ∎

## How to check

`python3 check.py` (Python 3, no other packages, under a minute; last line: ALL CHECKS PASSED).

No human expert has read this note yet. Worked out with the help of an AI assistant.

## References

1. D. Hanson, G. MacGillivray and B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996), 183–192. The question is in Section 3 (Conclusion), p. 191.
2. A. Castro Puertas, [Hexagon 2612.06139v1](https://hexagonmath.org/2612.06139v1), December 2026.
