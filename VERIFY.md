# Reproducing the partial results on Erdős problem 406

The formal statements, computational examples and written proofs have different scopes. This file records the commands and the boundary of each check. All paths start at the repository root unless a command first changes directories.

## 1. Check the published files

The manifest lists the SHA-256 digest of each published file except the manifest itself. The text files use LF line endings. With GNU coreutils run

```sh
sha256sum -c SHA256SUMS
```

The digests detect differences from the published snapshot. To identify the snapshot, also record `git rev-parse HEAD`.

## 2. Inspect the counting proofs

Start with [variable/Contracts.lean](variable/Contracts.lean). It uses the literal list `Nat.digits 3 (2^n)`, least significant digit first. Prepending `p` zeroes implements multiplication by $3^p$. Both lists are read with a default of zero. The range of the longer list therefore includes every possible mismatch. The minimum is attained and strictly positive.

| Statement | Meaning |
| --- | --- |
| `best_shift_series` | A positive, attained minimum over all positive shifts has summable inverse 21st powers |
| `arbitrary_shifts` | The same summability holds for every choice of a positive shift for each exponent |
| `all_shifts` | An independent explicit upper bound for the size of the union over all positive shifts, including $K=0$ |
| `independent_progressions` | A completely explicit count of powers of two given by signed sums with possibly different steps |
| `multilinear_count` | An explicit count for arbitrary multilinear multipliers with at most $d$ variables |
| `multilinear_inverse_moment` | The uniform inverse moment of order $10+11d$ for any positive witnessing budgets |

Use Python 3, Git with SHA-256 object support and [Lean through elan](https://leanprover-community.github.io/get_started.html). A short checkout path helps on Windows. Run these commands in order.

```sh
cd variable
python upstream.py
lake exe cache get
lake build
lake env lean Contracts.lean
cd ..
```

The first command after `cd` fetches a sparse checkout into `variable/.upstream/cv`. The upstream repository uses Git's SHA-256 object format. The script checks the commit, Lean source tree and working copy. Rerunning it leaves a matching checkout in place and reports a mismatch for a modified source tree. The local dependency in `lakefile.toml` points to that directory. The [Mathlib cache](https://github.com/leanprover-community/mathlib4/tree/master/Cache) step saves compilation time and can be omitted when building from source. The last Lean command checks the external statements separately from the library build.

### Recorded versions

- Lean 4.36.0, selected by `variable/lean-toolchain`. The preparation script was tested with Python 3.12 and Git 2.56.1.windows.2.
- [Jorge Camarero Vera, Result V](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers) at `a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b`. See the [copyright notice](variable/NOTICE.md).
- Upstream Lean tree `b241c4f5dcfd56ff345bc417691527eacdb9e45326ef16a0f79111a74ca1b077`.
- Matveev at `4ecdc9f1dc6bac40a7f61ca41f620b176704e550` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All transitive pins appear in [lake-manifest.json](variable/lake-manifest.json).

The recorded local build used a fresh upstream checkout and Lake's `--packages` option for existing local checkouts of Matveev, Mathlib and their dependencies at the locked revisions. The cache download step was unnecessary there. This is a build with reused dependencies. Import warnings about the module system can occur in this configuration.

### Expected audit output

```text
'all_shifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'best_shift_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'arbitrary_shifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'independent_progressions' depends on axioms: [propext, Classical.choice, Quot.sound]
'multilinear_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'multilinear_inverse_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sparse406.product_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sparse406.product_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard axioms for propositional extensionality, classical choice and quotient soundness. No search table, Python check or unproved premise about the digits of powers of two is used by any of these theorems. A kernel check concerns the stated propositions. It does not establish novelty or verify every passage of the prose.

### Guide to the source

1. [LowWord](variable/LowWord.lean), [WindowCount](variable/WindowCount.lean), [DyadicShift](variable/DyadicShift.lean) and [Unbounded](variable/Unbounded.lean) implement the bound of order $K^{22}\log(2K)$ in Theorem 6.
2. [Cropped](variable/Cropped.lean) and [LocalOrbit](variable/LocalOrbit.lean) retain only packing centers that stay inside a moving low-digit boundary.
3. [Margins](variable/Margins.lean), [Boundary](variable/Boundary.lean) and [WeightedLocal](variable/WeightedLocal.lean) handle contraction, terminal events and induction at exponent $999/100$.
4. [LocalCount](variable/LocalCount.lean), [StrongCount](variable/StrongCount.lean) and [Converges](variable/Converges.lean) yield the count of order $K^{20.99}\log(2K)$ and Theorem 1.
5. [Cube](variable/Cube.lean) and [SignedSum](variable/SignedSum.lean) encode a multilinear polynomial recursively by $F_0+X_i F_1$, and allow signed power sums with repetitions. For $W=0$ all coefficients have magnitude at most one.
6. [CroppedSigned](variable/CroppedSigned.lean) and [SignedWindow](variable/SignedWindow.lean) prove the local estimate for varying signed coefficients. [Diameter](variable/Diameter.lean) bounds gaps and [Descent](variable/Descent.lean) proves the recursive count.
7. [Strip](variable/Strip.lean) removes powers of three in the common multiplier. [Progressions](variable/Progressions.lean) telescopes each signed progression using its own binomial. [GrowthBound](variable/GrowthBound.lean) gives (12) and the explicit integer bound in Corollary 5.
8. [CubeMoment](variable/CubeMoment.lean) proves a uniform summability statement for every choice of positive witnessing budgets. [ProductCount](variable/ProductCount.lean) embeds products of sparse factors into the multilinear class.

The direct Lean proof of Theorem 1 takes the separate route in Section 8. The count of order $K^{20.98}\log(2K)$ follows in the paper by applying the formal multilinear bound with $d=1$ and budget $2K$. This uses the elementary inequality $w((3^p-1)2^n)\le2\Delta_p(n)$. The passage from the signed-sum statement of Corollary 5 to partitions of the support of a clean word, and the inclusion-exclusion observation for overlapping covers, are given in the text.

## 3. Run the short arithmetic and example checks

```sh
python src/charges.py
python src/shifts.py
```

Both use the Python standard library. The first checks the rational inequalities in Section 5, including an upper bound below $999/1000$ for the contraction sum. The second recomputes [the examples](results/shifts.csv) for $0\leq n\leq512$ and compares 83,116 shifts by direct padding and by counting overlaps. Shifts at least as large as the digit length have disjoint supports and all give the same score. The sample includes the first such shift in each row. Its clean exponents are $0,2,8$.

To generate a longer sample, supply an unused output path, for instance `python src/shifts.py --last 600 --output sample600.csv`. The `balanced_weight_at_first_shift` column counts nonzero balanced trits of $(3^p-1)2^n$ at the smallest minimizing shift $p$.

## 4. Typeset the manuscript

The [Markdown source](paper/shifts.md) contains equations and page boundaries. The layout script generates the diagrams and embeds fonts from Matplotlib. In a Python 3.12 virtual environment run

```sh
python -m pip install -r paper/requirements.txt
python paper/printmath.py shifts --out build
```

This writes `build/shifts.pdf`. Font and rendering library versions can affect the bytes of a regenerated PDF.

## 5. Check the restrictions on exponents

[Note II](paper/weights.pdf) and its [source](paper/weights.md) use separate formal and computational evidence. Use Python 3.12 or later for the table scripts.

```sh
python src/examples.py
python src/audit.py results
python src/check.py results/direct.csv
```

The examples check the exponent with first 2 at position 203, four members of the stable family from §5.1 and the sharp tail example from §11.1. The audit uses Python integers to recover each recorded extremizer and test its budget and first failing digit. It checks that the listed valuations cover every required case for the primary tests and that the five-trit depths agree at all supplied comparisons. Command-line options `--only direct`, `--only radius` and `--only fold` select one part of the audit. In particular the direct option also checks the ten stable representatives at budget twenty.

| Files | Meaning and scope |
| --- | --- |
| [direct.csv](results/direct.csv) | All 692 six-trit tests for the weight-eighteen cutoff. Maximum relative index 162. |
| [crossdirect.csv](results/crossdirect.csv) | All 711 rows of the separate five-trit check, with valuation cutoffs 127 to 158. |
| [stable20.csv](results/stable20.csv) | Two representatives per center. These establish the five large-valuation exclusions in §5.1. |
| [radius.csv](results/radius.csv) and [crossradius.csv](results/crossradius.csv) | All 266 six-trit and 281 five-trit tests on the normalized tail with budget eight. |
| [four.csv](results/four.csv) and [fold.csv](results/fold.csv) | All 630 required short-step configurations starting at four, with 45,765 and 47,590 valuation rows. Maximum relative index 147. |

Only a completed exhaustive search supplies the upper bound on each extremum. In particular, success of the audit alone cannot rule out a missed branch. The independent algorithms share the mathematical normalization. The five-trit code uses a different coordinate for the product test. The `last` column is a zero-based index relative to position $r+1$. The `through` column is a length. Formula (12) converts between them. The remaining counters are for diagnosis.

### Lean 4.24.0

Use the toolchain file in [formal](formal/lean-toolchain), with Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and the transitive pins in [its manifest](formal/lake-manifest.json).

```sh
cd formal
lake exe cache get
lake build
lake env lean Contracts.lean
cd ..
```

[Contracts.lean](formal/Contracts.lean) exposes six audited statements. The local run used cached, pinned dependency checkouts, a successful 810-job Lake build and separate elaboration of this file. Each of `exponent`, `local_exponent`, `segment`, `covered_simultaneous`, `stable_exponent` and `fixed_example` reports only `propext`, `Classical.choice` and `Quot.sound`.

- `DirectData 163` states the finite exclusions at weight eighteen.
- `RadiusData` and `RangeData 216 148` suffice for the product and segment claims at steps starting at four. The generic implication with the stronger premise `FoldData` is also available in [Reduction.lean](formal/Reduction.lean). This version does not use that premise or claim the same bound at steps one to three.
- `StableTwenty` states ten exclusions at the two stable representatives. The per-center cutoffs are 169, 142, 143, 162, 155 in the order $0,2,8,-1,-3$.
- `fixed_example` uses no finite search hypothesis. [Witness.lean](formal/Witness.lean) verifies modular powering and the digits.

For the other statements the finite hypotheses remain in the types. The kernel has not certified execution of the C programs. The argument for the smaller steps in §11.1 is in the manuscript.

### Rebuild and test the search programs

The following example uses GCC or Clang on a 64-bit platform with 8-bit bytes, 32-bit `int`, 64-bit `long long` and signed `__int128`. Use a fresh build directory.

```sh
mkdir -p build/bin
cc -O3 -std=c17 -DSWITCH=5 src/sieve.c -o build/bin/sieve
cc -O3 -std=gnu17 src/paired.c -o build/bin/paired
cc -O3 -std=gnu17 src/prefix.c -o build/bin/exact
cc -O3 -std=gnu17 src/fold.c -o build/bin/fold
python src/small.py build/bin/fold --prefix build/bin/exact --weight 4
python src/run.py build/bin/sieve build/small --weight 5 --jobs 1
python src/check.py build/small/all.csv --brute
```

The small comparisons use direct Python digit recursion and modular powering. The recorded run covered 1,325 parameter choices at budget four and 94 cases at budget five. The recorded C builds used Clang with the same arithmetic parameters on Windows, with minimal declarations in place of missing C headers. For the weight-twenty representative rows at center -3 the optional two-block pruning is used. The other six-trit rows use the ordinary program.

### Replay exactly the published rows

[replay.py](src/replay.py) invokes the relevant executable for each specified row. It generates the five-trit constants in a temporary directory as needed. The five-trit tables use up to a few hundred megabytes of temporary space. For a short test run

```sh
python src/replay.py build/bin radius --start 1 --count 3
python src/replay.py build/bin crossradius --start 1 --count 5
python src/replay.py build/bin four --start 45765
python src/replay.py build/bin fold --start 47590
```

The following loop is the expensive part and can take many CPU-hours. It is single-process. Use `--start` and `--count` to check a range of one-based data rows. It fails on the first disagreement, including counters.

```sh
for name in direct crossdirect stable20 radius crossradius four fold
do
  python src/replay.py build/bin "$name" || exit 1
done
python src/audit.py results
```

To derive fresh case ranges from the representative tests, the drivers below create checkpoints in their output folders. Give each run an unused directory. Reusing a directory accepts existing case files and is useful only for resuming a run of the same code and parameters. The two direct methods use different representatives and block widths. The 711 five-trit rows cover all valuations required by that method.

```sh
python src/run.py build/bin/sieve build/d18 --weight 18 --jobs 1
python src/radius.py build/bin/sieve build/radius
python src/exact.py build/bin/exact build/four --first 4 --jobs 1
python src/campaign.py build/bin/fold build/fold --first 4 --chunk 3 --jobs 1
python src/campaign.py build/bin/fold build/crossradius --mode radius --jobs 1
python src/campaign.py build/bin/fold build/crossdirect --mode direct --chunk 1 --jobs 1
python paper/printmath.py weights --out build
```

## 6. Recompute the interval estimates

[Note III](paper/intervals.pdf) is independent of the Lean projects. The following checks were designed for a 64-bit Python 3.12 runtime. Run them from the repository root. Only the two longer checks require NumPy. A single worker suffices.

```sh
python -B counting/verify.py
python -m pip install numpy==2.3.5
python -B counting/verify.py --full
python -B counting/crosscheck.py
python paper/printmath.py intervals --out build
```

| File | Check |
| --- | --- |
| [envelope.py](counting/envelope.py) | Machin bounds, Taylor errors, second derivative estimate and 3,450 certified cells |
| [scaling.py](counting/scaling.py) | Pair polynomial, slope partition, deterministic and zero-group inequalities and the 26 entries in [records.txt](counting/records.txt) |
| [exponents.py](counting/exponents.py) | Logarithm intervals, spacing conditions and final balances |
| [grid.py](counting/grid.py), [regular.py](counting/regular.py) | Corrected endpoint sums for the eight simple rows |
| [joint.py](counting/joint.py) | Integer label bins, ordered edge checks and bounds for (18) in all 18 joint cases |
| [crosscheck.py](counting/crosscheck.py) | Selected off-mesh interpolation samples and direct sums, independently grouping by integer label at seven rotations for each of six joint cases |

The default call checks the first three rows of the table. It uses recorded maxima. With `--full` the fourth and fifth rows are also recomputed from the two JSON inputs, and every output record must match exactly. Allow several minutes and several hundred MiB of memory. The last program is a separate spot check. It shares the mesh and elementary arithmetic functions with the main implementation.

The upward-rounded rates for $U,T,Z$ in units of $10^{-10}$ should be `26805358418`, `26831627054` and `26227384135`. The two ordinary bounds in units of $10^{-16}$ should be `5472748296287179` and `5472748295087412`. The largest local bound in the same units is `5483417718515562`.

A regular record contains the family, alphabet, block length, slope count, mesh denominator, maximizing slope, endpoint index, rounded rate and the numerator and denominator for its $3h$-th power before taking the root. A joint record contains the slope, alphabet, $m$, mesh denominator, maximizing endpoint, rounded rate, the numerator of (18) over $10^{52}$ at 2.69 and two directed values $C_0(4),C_0(-4)$ scaled by $10^{16}$. All row indices start at zero.

The written proof explains all uses of the finite inequalities. Verifying the programs does not establish the cited spacing theorem or mechanically check the analytic reductions. See the [calculation notes and credit](counting/NOTICE.md).

## 7. Test the finite identities in Note IV

[Two ends of the ternary expansion of a power of two](paper/twosided.pdf) uses [Bugeaud and Kaneko, Theorem 2.1](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf#page=4). No search data or Lean modules are assumed. The first command uses only the standard library. The second uses the PDF dependencies of Section 4.

```sh
python src/twosided.py
python paper/printmath.py twosided --out build
```

On Python 3.12 the seeded checks include 3,600 signed lists, 5,768 retained progressions and 3,573 gaps in active lengths. The programs contain 84 uses whose lengths lie strictly inside unmarked gaps. Exact fractions are used to test both directions. These are finite examples. The general statements and the argument for their constants must be checked in the [manuscript](paper/twosided.md).

## 8. Check examples of long blocks

[Note V](paper/blocks.pdf) uses two external theorems stated with sources in the [manuscript](paper/blocks.md). The first command uses the standard library. The second uses the dependencies of Section 4.

```sh
python src/blocks.py
python paper/printmath.py blocks --out build
```

For exponents 1 through 256 the script finds 373,141 pairs of starts with a common first trit. In 3,223 pairs the maximal match from those starts overlaps. Each pair is checked against the cancellation formula of Section 4. The script also tests carry identities and 392 polynomial examples. These checks make no assertion about where the largest exceptions occur.

## 9. Check finite examples for sumsets and cubes

[Note VI](paper/rectangles.pdf) proves bounds for complete sumsets, cubes and multiplicities of sums of levels. The [source](paper/rectangles.md) includes the proof of the needed compact semigroup lemma. It uses the finite Ramsey theorem and the product compactness theorem. The qualitative bounds in Sections 16 and 28 do not depend on any search. Section 33 describes a terminating procedure without an estimate of its practical cost.

```sh
python src/rectangles.py
python paper/printmath.py rectangles --out build
```

The Python program uses just the standard library. It checks 16,129 ordered subset pairs at depth three, several larger product rectangles, all subset products in four finite-window constructions, a full integer example with a nonzero third-order carry, a ten-trit example involving powers of two, and ordered factorizations in the group ring of permutations of four objects. It does not implement the limiting argument or compute the asymptotic constants.

## 10. Verify ordinary ternary digit sums

[Note VII](paper/cyclic.pdf) uses the original clean-prefix and cyclic price tests from [Camarero Vera, Result III](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/003-56-ones) for the baseline row. The higher budgets use the tree comparison of Sections 4–5 and 11 of [the manuscript](paper/cyclic.md). Theorem 1 is a computer-assisted exclusion. Theorems 3 and 5 have written proofs independent of the calculation.

The short checks use Python 3.12 and its standard library. `costtree.py` compares all 143,929 residue classes in six examples with a shortest-path computation. The arithmetic check `cyclic.py` verifies exact integer identities and counters. It also reconstructs the [35 terminal cases](results/terminal58.csv) with ordinary modular exponentiation, verifying both prices and both prefix cuts. The exponent representative is $t+jC+iD+F$ in the notation of Section 14. The exhaustive and sample checks below additionally need GCC or Clang with unsigned and signed 128-bit integer support. Build the probe as its own translation unit. It includes the main source.

```sh
mkdir -p build
python src/costtree.py
python src/cyclic.py
cc -O3 -std=c17 -DCYDETAIL src/cyclic.c -o build/cyclic
cc -O3 -std=c17 -DCYFAST -DCYSCREEN -DCYDETAIL src/cyclic.c -o build/cyclic-fast
cc -O3 -std=c17 -DCYDETAIL src/cyclic_probe.c -o build/cyclic-probe
cc -O3 -std=c17 -DCYFAST -DCYSCREEN -DCYDETAIL src/cyclic_probe.c -o build/cyclic-probe-fast
python src/cyclic.py --probe build/cyclic-probe
python src/cyclic.py --probe build/cyclic-probe-fast
python paper/printmath.py cyclic --out build
```

The probes use 2,048 deterministic cases per mode. They compare the C intermediates to Python integer modular exponentiation, explicit phase sums and tree prices. Tests include the zero exponent residue and representatives before the eventual power periods start. The probes share code with the enumerator. The Python computations are separate.

For a **full replay**, choose either executable below. Each command runs all rows serially. The large budgets can take hours. `--budget 58` restricts the full check to the highest row.

```sh
python src/cyclic.py --replay build/cyclic-fast
python src/cyclic.py --replay build/cyclic
```

The optional `CYDETAIL` flag emits each individual success. The Python replay compares these records at budget 58 when present. The `CYFAST` flag uses direct multiplication by each lift factor, and the optional `CYSCREEN` with that flag tests a lower bound from 18 trits before evaluating the full price. Sections 20 and 20.1 justify these two changes.

The positional C arguments are the digit sum budget, inclusive beginning and exclusive end of the interval inside $[0,1062882)$, and an optional baseline switch. The row with budget 54 uses switch 1. All others use 0. To combine disjoint shards, keep the fixed budget and switch, add the event counts in the `total` and `low19` lines, and take the least of the `minimum` entries. The sentinel 500 means that a shard never reached the last loop.

For each budget the search tries 66,430 children at 72, 22,607 at 78, 1,558 at 54, 64 clean extensions per retained class, then 757 children at 108. `hits108` counts successes for the last individual test and `pass108` counts final survivors. `minimum` is conditional on reaching that stage. The CSV is a record of the computation. To check the absence of missing children one must run the full progression and audit the implementation and its mathematical reduction. Neither the counter identities nor the samples alone give that conclusion.

## 11. Check the packing examples

[Note VIII](paper/packing.pdf) is a written proof. Sections 1–19 give the shift bound, Sections 20–26 treat general polynomials, and Sections 27–34 allow the two varying coefficients. The references and the scope of the earlier Lean results are on the final page.

```sh
python src/packing.py
python paper/printmath.py packing --out build
```

The script uses the standard library. It compares greedy packings against brute force, tests the displacement lists and the behavior of scalar multiples, and inspects 30,661 selected minors for the content identity. The two rational checks at the end bound the sum in (10) for the examples in Section 36. The script illustrates the proofs and supplies no premise for them.

## 12. Check the four transfer inequalities

[Note IX](paper/moments.pdf) gives the interval argument and the analytic reductions. The [complete guide](moments/README.md) describes the certificates in [parameters.json](moments/parameters.json) and [records.txt](moments/records.txt).

```sh
python -B moments/verify.py
python -B moments/crosscheck.py
python -B moments/verify.py --full
python paper/printmath.py moments --out build
```

The first three commands need only Python 3.12. The first one treats the four recorded maxima as inputs. The optional second one runs small comparisons and includes floating-point diagnostics. The full command rebuilds the signed envelope certificate and each maximum using integer and rational arithmetic. It should report 47,134 accepted cells and the upward rates 25324074114, 26544892114, 25840417410 and 26603144325 in units of $10^{-10}$. The full command is the one required to check the numerical part of the argument. The typesetting command also needs the PDF dependencies in Section 4.

These programs do not check the mathematical reductions or the use of the lower bound for a linear form in logarithms. The Lean projects concern other notes.

## 13. Reproduce the bounds for arbitrary progressions

[Note X](paper/progressions.pdf) uses the full check from Section 12 above for the fixed gap and the few-change extension. Run the following from the repository root with Python 3.12.

```sh
python -B moments/verify.py --full
python -B src/progressions.py
python -B src/progression_samples.py
```

The [main program](src/progressions.py) imports the integer enclosures and convolution helpers of Note IX. It reads the [nine cosine polynomials and two tree potentials](src/progressions.json). The six certified upper rates at scale $10^{10}$ are 25697983667 for the extra fixed RC test, then 25667838082, 28196266847, 26111767348, 27719680868 and 28169082710 for RA, RB, RC, T3 and T4 on all pairs of three-trit lists. The last line reports 95,040 rotation sums and 297 fixed-prefix checks. The `--fixed` option skips the new variable-list tests, tree and polynomial checks.

The same program checks (3)–(6) at 6,336 small examples, including 2,659 wraps. These are consistency tests. The [additional program](src/progression_samples.py) uses ordinary floating point to compare 1,736 coefficients by integration between actual zeros, 216 partial sums, the six extremal examples by direct rotation, 900 envelope samples and 135 completed high sums. The analytic proof and its certified inequalities are independent of these floating-point checks.

## 14. Test the identities for variable shifts

Run `python -B src/cross.py` with Python 3.12 and its standard library. [Note XI](paper/cross.pdf) is a written proof building on Notes I, IV and VIII. The checks illustrate specific steps. The improved exponent has no Lean verification here.

- 17,488 products and 55,296 eligible positions in the support and local carry tests of Section 2A.
- 24,552 exact minima after cell deletion and 10,170 checks of the maximum radius in the selection of Section 8.
- 768 cut comparisons in Section 10, including both signs, distinct and equal labels and both signs of the input. There were 764 cuts with a common top zero. The remaining four also satisfy the identity by direct computation.

The examples in Section 17 give the inputs used for each test.

## 15. Check simultaneous tests and independent sets

Run `python -B src/graph.py` from the repository root with Python 3.12. [Note XII](paper/graph.pdf) is an analytic proof. The program uses integers and rational numbers to verify finite instances.

- For all distance subsets of the first seven positive integers and lengths 1 through 11, ordinary ternary multiplication and a separate graph recurrence give 1,408 matching independence polynomials. For the nonempty subsets the program checks 4,191 weighted bounds with root intervals of width $2^{-72}$.
- 672 affine families give 5,947 prefix comparisons in six bases. Of those, 2,690 also test the estimate for few distinct levels.
- 645 exponent progression classes contain 943 surviving indices across all examples. The digit masks, offsets, progressions and deterministic random seed are in the script.
- The checks for the tree constants and the two initial coefficients include the exact polynomial reduction at four leaves and the rational comparisons at five leaves.

The tests do not constitute a formal verification of the limiting dimensions.
