# Certificates for the two third moments

This directory accompanies [Note IX](../paper/moments.pdf) and its [source](../paper/moments.md). The interval bounds are partial results on Erdős problem 406. The numerical part uses Python 3.12, with no external packages.

## Checking the paper

Run the following from the repository root.

```sh
python -B moments/verify.py --full
```

The program uses one process. It checks the constants, two scalar polynomials and the exponents, reads the parameter arrays, encloses the signed envelope on every cell, generates the Fourier bounds and computes all four transfer maxima. For each maximum it compares the exact numerator, denominator, slope and endpoint with the record. The last line should read `PASS: envelope, four transfers, scalar and exponents`.

Two shorter commands are available.

```sh
python -B moments/verify.py
python -B moments/crosscheck.py
```

The first verifies the comparisons using the recorded maxima as inputs. It skips the envelope and the transfer search. The second checks 420 integer roots, 4,248 direct rotation sums, the interpolation indexing and some small Fourier examples. Only the second command uses floating point. Its midpoint quadrature and finite Fourier tests help detect indexing mistakes. They do not enter the certificate.

## What the data mean

[parameters.json](parameters.json) stores four arrays of 33 half-period knots at denominator 64, in units of $10^{-9}$. It also gives 603 cosine coefficients of $V$ starting at frequency zero and six coefficients of $g_*$ starting at one, all in units of $10^{-12}$.

The parameters were found by a numerical search. A linear program used positive and negative parts of the cosine coefficients, a bound on their total mass and successive supporting planes of the exponential at sampled points. The provisional violations supplied new sample locations. For the four positive potentials, iterating the normalized left side of the block inequality on sampled states suggested the knots. The final check needs only the resulting integer arrays. It makes no optimality assumption.

Each line of [records.txt](records.txt) contains the word `transfer` and nine fields.

| Field | Meaning |
|---|---|
| name | RA and RB concern the fixed translation. TA and TB concern the supremum. |
| mesh | Number of cells in one period |
| count | Number of unit slopes up to sign |
| width | Bytes per digit in the packed convolution |
| v, i | First maximizing slope and endpoint index |
| rate | Upward rounded rate in units of $10^{-10}$ |
| a, b | Integer numerator and denominator of the upper ratio in (30) |

For a row of block length $h$, the ratio $a/b$ is bounded by the displayed rate raised to $6h$, with the stated scaling.

| Test | Block size | Endpoints per slope | Slopes | Rate |
|---|---:|---:|---:|---:|
| RA | 4 | 65 | 27 | 2.5324074114 |
| RB | 5 | 65 | 81 | 2.6544892114 |
| TA | 6 | 129 | 243 | 2.5840417410 |
| TB | 6 | 129 | 243 | 2.6603144325 |

## Reading the programs

* [rigor.py](rigor.py) encloses the elementary functions and proves the signed six-digit envelope by adaptive bisection. The accepted half-period has 47,134 cells, with finest denominator $2^{21}$.
* [weights.py](weights.py) checks the positive comparison function for the scalar operator, integrates each Fourier term using the sign intervals and bounds the omitted tails.
* [transfer.py](transfer.py) handles the child interpolation, slope symmetry, integer roots and cyclic rotation sums. It includes direct comparisons at selected entries.
* [exponents.py](exponents.py) checks the two-child inequality, the moment constants and the interval exponents by rational inequalities.
* [verify.py](verify.py) combines the checks. [crosscheck.py](crosscheck.py) supplies the optional small comparisons.

Theorem D in Appendix A uses the two scalar comparisons and tests RA and RB. Its remaining estimates, including the negative moment, are analytic.

The proof in the paper justifies the reductions, including the estimate for a linear form in logarithms. These parts have no formal proof certificate. See the paper for prior work and the AI disclosure.
