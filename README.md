# Math proofs

Proofs, partial results and computed data on open problems of Paul Erdős. The programs, data and certificates behind the computer-assisted proofs are here, so that anyone can re-run the checks.

**None of this is peer reviewed, and no human expert has read the proofs yet.** Corrections are welcome: please [open an issue](https://github.com/nik190799/math-proofs/issues).

## Main results

- **Erdős 336, the exact value for every r:** h(r) = ⌊r(r+4)/3⌋. Computer-assisted; the cases r = 4 to 11 are also checked in Lean 4. [Folder](erdos-336/all-r/) · [Paper](erdos-336/all-r/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25250460)
- **Deleting one element from a basis, a companion of 336:** the Erdős–Graham function X(h) is ⌊h(h+4)/3⌋ for every h ≥ 2, and the same bound holds in every infinite abelian group; in groups of exponent 2 or 3 the exact value is 2h, and for exponent p it is at most about (p+1)h/2. Partly rests on the proof for 336. [Folder](erdos-336/deletion/) · [Paper](erdos-336/deletion/proof.pdf) · [DOI](https://doi.org/10.5281/zenodo.25819776)
- **Erdős 629, lists of 2 colours against lists of b:** M · log₂N ≥ b² for every b, with the best possible constant. This proves a 2023 conjecture of D. G. Zhu, by hand and also in Lean 4. [Folder](erdos-629/lists-2-b/) · [Paper](erdos-629/lists-2-b/proof.pdf) · [DOI](https://doi.org/10.5281/zenodo.25574161)
- **Erdős 629, lower bounds for lists of 5 to 8 colours:** n(5) ≥ 68, n(6) ≥ 141, n(7) ≥ 294, n(8) ≥ 611. The best earlier bounds I found are 53, 113, 237 and 320. Computer-assisted. [Folder](erdos-629/larger-lists/) · [Paper](erdos-629/larger-lists/note.pdf) · [DOI](https://doi.org/10.5281/zenodo.25613495)
- **Erdős 1088, four points in the plane:** any 13 points contain four whose six distances are all different, and 13 is best possible: f₂(4) = 13. The best earlier bound I know of is 280. Computer-assisted. [Folder](erdos-1088/) · [Paper](erdos-1088/proof-13.pdf) · [DOI](https://doi.org/10.5281/zenodo.25573765)
- **Erdős 1088, n points in the plane:** explicit bounds for every n: any 240·n³·ln n points contain n whose distances are all different, with a table up to n = 15. Computer-assisted. [Paper](erdos-1088/all-n/all-n.pdf) · [Proof of the formula](erdos-1088/all-n/cubic.pdf) · [DOI](https://doi.org/10.5281/zenodo.25826582)
- **Long odd loops in k colours (Bondy–Erdős conjecture):** R_k(C₂ₗ₊₁) = 2ᵏ·l + 1 for every k ≥ 2 and every l ≥ 2^(12k + 182). It was known for sufficiently large l, without an explicit range. [Folder](erdos-555/) · [Proof](erdos-555/proof-cycles-odd-exact.md) · [Different odd lengths](erdos-555/proof-cycles-odd-mixed.md) · [One even length](erdos-555/proof-cycles-one-even.md) · [Two](erdos-555/proof-cycles-two-even.md) · [Three or more](erdos-555/proof-cycles-several-even.md) · [Four even, one odd: 12n](erdos-555/proof-cycles-four-even-one-odd.md) · [Shorter loops](erdos-555/proof-cycles-odd.md)
- **Erdős 555, long loops in k colours:** R_k(C₂ₙ) ≤ (2 + ε)·k·n for n ≥ C(ε)·log k, with an explicit C(ε), so the value is (2 + o(1))·k·n when k and n/log k grow. [Folder](erdos-555/) · [Proof](erdos-555/proof-cycles-long.md)
- **Erdős 555, long loops in four colours:** R₄(C₂ₙ) = 6n + o(n). The same value was claimed earlier, on 6 December 2026, by [Qiao, Lu and Ying](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles); this proof is independent. The published upper bound before that is 7n (2019); for three colours the value 4n has been known since 2007. Also the leading term for [any four even lengths](erdos-555/proof-cycles-four-any-lengths.md), by a formula for which I found no earlier claim. Computer-assisted. [Folder](erdos-555/) · [Paper](erdos-555/paper-four-colours.pdf) · [DOI](https://doi.org/10.5281/zenodo.25619528)
- **Erdős 555, long loops in 20 to 24 colours:** R_k(C₂ₙ) = 2(k − 1)·n + o(n) for 20 ≤ k ≤ 24, the first cases that [Qiao, Lu and Ying](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths) leave open. The proofs build on their method and depend on their text, which is not peer reviewed. [Folder](erdos-555/) · [20 colours](erdos-555/proof-cycles-twenty-colours.md) · [21 and 22 colours](erdos-555/proof-cycles-twenty-one-colours.md) · [23 and 24 colours](erdos-555/proof-cycles-twenty-three-colours.md)
- **Erdős 555, long loops in a fixed number k ≥ 5 of colours:** R_k(C₂ₙ) ≤ (2k − 1.52)·n + o(n), for k ≥ 24 also (2k − 7/4 + 7.5/k)·n + o(n), and R₅(C₂ₙ) ≤ 8.1·n + o(n), the last with a computer check. Stronger results were claimed earlier, on 22 December 2026, by [Qiao, Lu and Ying](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths): the factor 2k − 2 for 5 ≤ k ≤ 19, and a factor below 2k − 7/4 for every k ≥ 20. The proofs here are independent. The best factor before that is 2k − 1 (2019). [Folder](erdos-555/) · [Every k ≥ 5](erdos-555/proof-cycles-five-or-more-colours-3.md) · [Five colours](erdos-555/proof-cycles-five-colours-2.md)
- **Erdős 555, loops of length 4 in k colours:** R_k(C₄) ≤ k² + k + 1 − ⌊c·k^(2/3)⌋ for even k (c up to 9/10 for large k), k² + k + 1 − ⌊c·k^(3/5)⌋ for every k ≥ 6,700,000 (c from 0.0694 up to 1/5), and k² + k − 2 for every odd k ≥ 33. [Folder](erdos-555/) · [Even k](erdos-555/proof-quadrilaterals-even-two-thirds.md) · [Every k](erdos-555/proof-quadrilaterals-every-k.md) · [Odd k](erdos-555/proof-quadrilaterals-odd-33.md)
- **Erdős 555, loops of length 6 and 10 in k colours:** R_k(C₆) ≥ (8/9 − o(1))·k^(3/2) and R_k(C₁₀) ≥ (1.2033 − o(1))·k^(5/4), with 1.2349 for infinitely many k. The orders of growth were known; I found no earlier constants. [Folder](erdos-555/) · [Proof](erdos-555/proof-cycles-6-10.md) · [1.2349](erdos-555/proof-cycles-10-limsup.md) · [Two groups of points](erdos-555/proof-cycles-two-groups.md)

## All problems

| Problem | Question | What is here |
|---|---|---|
| [336](erdos-336/) | If every large number is a sum of at most r numbers from a set, how many are needed when the count must be the same every time? | The exact answer for every r ≥ 2, and for [deleting one element](erdos-336/deletion/) |
| [555](erdos-555/) | How many points force a one-colour loop of a given even length when all lines between them are coloured? | Upper bounds for loops of length 4; lower bounds for lengths 6 and 10; long loops, even and odd, with the asymptotic value for four colours; R₄(C₆) is 18 or 19; three exact mixed values |
| [629](erdos-629/) | What is the smallest bipartite graph that cannot always be coloured from lists of 4 colours? | n(4) ≥ 33 (a later computer-assisted preprint by [A. Castro Puertas](https://hexagonmath.org/2612.06139v1), also not peer reviewed, claims n(4) = 40); n(5) ≥ 68, n(6) ≥ 141, n(7) ≥ 294, n(8) ≥ 611; n(3,4) = 25; the lists-of-2 theorem; lists of 3 against five and of 4 against six lists of b; upper bounds for lists of 8 to 17 colours; a lower bound on the gap to Property B |
| [677](erdos-677/) | Can two disjoint blocks of consecutive integers of the same length have the same least common multiple? | Independent proofs for lengths 3 and 4 ([first published by Danesh and Bianchetti](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)), and bounds for every length |
| [1088](erdos-1088/) | How many points of the plane force four whose six distances are all different? | f₂(4) = 13 |

Each folder has a README with the exact statements, what has been checked and what has not, related work by others, and how to re-run the checks.

Worked out with the help of an AI assistant.

## Licence

- **Code** is under the [MIT License](LICENSE): all programs, scripts and Lean files (`.py`, `.c`, `.cpp`, `.h`, `.hpp`, `.sh`, `.diff`, `.lean`), in every folder.
- **Everything else** is under [CC BY 4.0](LICENSES/CC-BY-4.0.txt): the write-ups, PDFs, figures, data, certificates and program output.
