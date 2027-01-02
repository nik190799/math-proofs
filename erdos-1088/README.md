# Erdős problem 1088, four points in the plane: f₂(4) = 13

Let f₂(4) be the least m such that any m points of the plane contain four points whose six pairwise distances are all
different. This is the case of four points in dimension 2 of
[Erdős problem 1088](https://www.erdosproblems.com/1088).

## Result

**Any 13 points of the plane contain four whose six pairwise distances are all different, and 13 is best possible.** So f₂(4) = 13.
The regular 11-gon together with its centre has 12 points, and any four of them repeat a distance.

- [proof-13.md](proof-13.md) ([PDF](proof-13.pdf)): the proof. Arguments by hand reduce the statement to finitely many claims, which programs check.
- [verify/](verify/): all programs, the data they need and a [guide](verify/README.md).

Earlier versions proved the upper bounds [30](https://doi.org/10.5281/zenodo.25573766), [26](https://doi.org/10.5281/zenodo.25592784),
[22](https://doi.org/10.5281/zenodo.25610800), [17](https://doi.org/10.5281/zenodo.25642215), [16](https://doi.org/10.5281/zenodo.25665460) and
[15](https://github.com/nik190799/math-proofs/tree/a10fc7a/erdos-1088). The best bound by others that I know of is f₂(4) ≤ 280, by Yitzchak Shmalo
([repository](https://github.com/yspennstate/rainbow-distance-cube-certificates), Zenodo record 24733737).
The proof here uses the same covering idea for one of its steps.

## More than four points

[all-n/](all-n/all-n.md): bounds for n points instead of four. n² − n + 1 ≤ f₂(n) for every n ≥ 3, f₂(n) ≤ 8.8·n^3.75 and f₂(n) ≤ 240·n³·ln n for every n ≥ 5 ([proof of the second bound](all-n/cubic.md)), a table up to n = 15 with 26 ≤ f₂(5) ≤ 122 ([proof of f₂(5) ≤ 122](all-n/five-122/five-122.md); [an independent proof of f₂(5) ≤ 130](all-n/five-130/five-130.md); [a set with a rotation symmetry of order 5 or more and no five points with ten different distances has at most 25 points](all-n/symmetric/symmetric.md)), f₂(6) ≤ 507, f₂(7) ≤ 1855, f₂(8) ≤ 6055, and new sets for the lower bounds, for example 163 ≤ f₂(10) and 254 ≤ f₂(12).
This part has its own programs ([bounds for n points](all-n/verify/), [f₂(5) ≤ 122](all-n/five-122/verify/), [f₂(5) ≤ 130](all-n/five-130/verify/), [symmetric sets](all-n/symmetric/verify/)) and PDF files ([bounds](all-n/all-n.pdf), [second bound](all-n/cubic.pdf), [f₂(5) ≤ 122](all-n/five-122/five-122.pdf), [f₂(5) ≤ 130](all-n/five-130/five-130.pdf), [symmetric sets](all-n/symmetric/symmetric.pdf)). Archived on Zenodo: [doi:10.5281/zenodo.25826582](https://doi.org/10.5281/zenodo.25826582) (all versions).

## How the proof goes

Six points of a set without such a quadruple can have one of 561,432 patterns of equal distances. Exact algebra shows for each of 536,090 of them that it is
impossible, or that it fixes the six points up to finitely many shapes, or leaves it open. A fixed shape never extends to 13 points. A search shows that the
patterns that are left cannot be put together to 13 points. The proof does not use the earlier versions, and no step is randomised.

## Correction to the proof of 26

Section 8.5 of the proof of 26 has a gap: for a few four-point shapes on the edge of a chart its computation proved nothing. The proof of 22 closed it.

## What it rests on

- **Several claims rest on a single program**: the exact verdicts and the final search. The table in Section 9 of the proof says what was checked in a second way.
- **Trusted software:** Singular for Gröbner bases, FLINT for exact and certified arithmetic, the compilers.
- **Not peer reviewed.** No human expert has read the proof yet, and it is not formalised.
- **Earlier work not consulted:** I could not check Erdős's 1975 paper, MathSciNet or zbMATH, so an earlier result may exist there.

## Check it yourself

Singular, Python 3 with python-flint, and g++ with C++17:

    cd verify
    sh run_all.sh 4 results      # 4 processes; about 35 hours of CPU time in all; can be interrupted and started again

It ends with the line `ALL CLOSED: no set of 13 points`. The [guide](verify/README.md) says what each program does.

Archived on Zenodo: [doi:10.5281/zenodo.25573765](https://doi.org/10.5281/zenodo.25573765) (all versions).

Worked out with the help of an AI assistant.
