# Math proofs

Work on hard open problems in mathematics: proofs, partial results and computed data, each with code that reproduces every computation.

| Problem | What is here |
|---|---|
| [Erdős 336](erdos-336/): if every large number is a sum of at most r numbers from a set, how many are needed when the count must be exactly the same every time? | The values for r = 4, …, 11 are 10, 15, 20, 25, 32, 39, 46 and 55 (each was known only up to a range, from "10 or 11" for r = 4 to "55 to 70" for r = 11), with proofs checked in Lean 4 |
| [Erdős 629](erdos-629/): what is the smallest bipartite graph that cannot always be coloured from lists of 4 colours? | n(4) ≥ 33 (in print: 25 ≤ n(4) ≤ 40; an unreviewed online claim gives 31), by a computer-assisted proof with exact certificates and a verifier; also: any example with fewer than 40 vertices would need 12 to 21 colours |
| [Erdős 677](erdos-677/): can two disjoint blocks of consecutive integers of the same length have the same least common multiple? | Proofs for small block lengths, bounds for every block length, and the arithmetic of the curves behind the problem |

Each problem has its own folder with a README, the write-ups, `code/` and `figures/`. Every step in a write-up is marked as checked or assumed.

Worked out with the help of an AI assistant. Not peer reviewed.

Licensed under [CC BY 4.0](LICENSE).
