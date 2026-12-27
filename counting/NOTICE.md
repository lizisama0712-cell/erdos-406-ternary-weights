# Interval counts and numerical inputs

The [third note](../paper/intervals.pdf) draws on two works.

- [Per Ullberg (lead), Mika and Nyx (AI), *Counting powers of two with missing ternary digits*, 3 December 2026](https://github.com/hmzakat-byte/erdos-406-research/tree/bea86bbbffd70a8f499f5c34ff2cd1e1efa949e3/counting). Their argument uses moments of two digit sums, a trigonometric majorant and records of three paths.
- [Jorge Camarero Vera (research direction and supervision), *Counting missing ternary digits of scaled powers of two on intervals*, Result IX, 2026](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts). The paper and research documentation of Result IX are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper here adapts the interval argument, including the separation of upper and lower digit conditions. Result IX identifies its own sources and describes its use of AI in [AI_DISCLOSURE.md](https://github.com/Shagai/erdos406-results/blob/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts/AI_DISCLOSURE.md). The code notice from Result IX is reproduced below. Third-party rights remain with the respective holders.

For the logarithmic spacing input see Bondareva, Luchin and Salikhov, [Theorem 1 on page 18](https://www.mathnet.ru/eng/cheb619). The numerical programs take that theorem as an external input.

## Changes in this note

The low target is allowed to be an arbitrary 3-adic translate with a unit first digit. This yields uniform estimates for affine translates of ordinary powers, including translations much larger than the powers. The leading condition can be any union of short arcs subject to the limits in Theorem C.

The new calculations use a single majorant, piecewise linear potentials, an elementary pair bound with $A=3.2$ and a different set of exceptional slope classes. Equation (17) links the rotation at an anchor to the two differences. The tilt cancels across anchors. Directed endpoint allocations in (16) can divide the cost of a correlation asymmetrically. The accompanying records and arrays were computed for these inequalities.

## How the parameters were selected

The search for a majorant began from the Fourier construction of Ullberg, Mika and Nyx as used in Result IX. We varied the 41 cosine coefficients and allowed ten harmonics for the auxiliary function. We used linear approximations to the effect of changing coefficients, added constraints near low points of the surplus in equation (9), tested candidates against the largest rates and rounded the selected coefficients to a common denominator. We searched for nearly level endpoint costs by iteratively adjusting positive knot values. The final input consists of `majorants.json` and `knots.json`. No claim of optimality is made.

These searches only selected rational witnesses. To check the proof one needs the witnesses and the finite verifiers, without the search heuristics, an optimizer or any upstream download. For the exact rounding rules see Sections 9, 13 and 17 of the paper. The short verifier accepts recorded maxima as inputs. The full verifier constructs the arrays and recomputes the maxima.

## Upstream code notice

MIT License

Copyright (c) 2026 Jorge Camarero Vera

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
