# Math proofs

Work on hard open problems in mathematics: proofs, partial results and computed data, each with code that reproduces every computation.

| Problem | What is here |
|---|---|
| [Erdős 336](erdos-336/): if every large number is a sum of at most r numbers from a set, how many are needed when the count must be exactly the same every time? | h(r) = ⌊r(r+4)/3⌋ for every r ≥ 2, by a computer-assisted proof with all programs and certificates; the values for r = 4, …, 11 (10, 15, 20, 25, 32, 39, 46, 55) also have proofs checked in Lean 4 |
| [Erdős 555](erdos-555/): how many points force a one-colour loop of a given even length when all lines between them are coloured? | R₄(C₆), R(C₆, C₆, C₆, C₄) and R(C₆, C₆, C₄, C₄) are each 18 or 19 (in print: 18 to 20), and R(C₄, C₈, C₈) = 13, R(C₆, C₆, C₈) = 13, R(C₆, C₈, C₈) = 15, by a computer-assisted proof with all programs and data. For loops of length 4 and k colours: at most k² + k + 1 − ⌊√k/4⌋ points for every k ≥ 25, at most k² + k − 1 for odd k ≥ 7, and at most k² + k + 1 − ⌊√(k/6)⌋ for even k ≥ 54 |
| [Erdős 629](erdos-629/): what is the smallest bipartite graph that cannot always be coloured from lists of 4 colours? | n(4) ≥ 33 (in print: 25 ≤ n(4) ≤ 40; an unreviewed online claim gives 31), by a computer-assisted proof with exact certificates and a verifier; also: any example with fewer than 40 vertices would need 12 to 21 colours; with lists of 3 colours on one side and 4 on the other, the smallest has exactly 25 vertices; with M lists of 2 colours on one side and N lists of b on the other, M · log₂N ≥ b² for every b, with the best possible constant (a 2023 conjecture of D. G. Zhu), proved by hand |
| [Erdős 677](erdos-677/): can two disjoint blocks of consecutive integers of the same length have the same least common multiple? | Proofs for small block lengths, bounds for every block length, and the arithmetic of the curves behind the problem |
| [Erdős 1088](erdos-1088/): how many points of the plane force four whose six distances are all different? | 13 ≤ f₂(4) ≤ 30 (best earlier upper bound I know of: 280), by a computer-assisted proof with all programs; one step is a randomised check with error probability at most 2⁻⁸⁰ |

Each problem has its own folder with a README, the write-ups, `code/` and `figures/`. Every step in a write-up is marked as checked or assumed.

Worked out with the help of an AI assistant. Not peer reviewed.

## Licence

- **Code** is under the [MIT License](LICENSE): all programs, scripts and Lean files (`.py`, `.c`, `.cpp`, `.h`, `.hpp`, `.sh`, `.diff`, `.lean`), in every folder.
- **Everything else** is under [CC BY 4.0](LICENSES/CC-BY-4.0.txt): the write-ups, PDFs, figures, data, certificates and program output.
