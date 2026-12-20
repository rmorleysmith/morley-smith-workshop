# The June thread: arithmetic functions on lattices, tensor composition, twists and torsion

20 December 2026 · STRUCTURES 1.492 · [Framework](FRAMEWORK.md) · [Timeline](TIMELINE.md) ·
[BSD, combined](BSD-COMBINED.md)

In the files of 29 May to 4 June 2026 an arithmetic function is placed on a lattice as the
count of its vectors, and two such objects are composed by a product. A script pictures one
factor of `E₈ × E₈` twisted against the other, and a Lean file names the commutator of two
operators their torsion. The same files state the Birch–Swinnerton-Dyer conjecture in that
framework. The present work uses these moves; in its Birch–Swinnerton-Dyer strand the lattices
are the maximal orders of a definite quaternion algebra. This page gives the June
constructions with their evidence, and then the place of each move in the present work.

## 1. The June constructions

The files are kept unchanged in [hsln-archive](https://github.com/rmorleysmith/hsln-archive)
(DOI [10.5281/zenodo.23690426](https://doi.org/10.5281/zenodo.23690426)). Scripts are in
`files/python.zip` and in the git bundle `git/hsln-2026-05.bundle`; Lean files are in
`files/lean.zip`.

| Move | June file | Bundle commit | What it does |
|---|---|---|---|
| An arithmetic function as the coefficient data | `dna_algebra.py`, `HSLNAlgebra.lean` | `9c7667e`, 31 May | The coefficient list of a form is an arithmetic function. Under pointwise addition and Dirichlet convolution these form a commutative ring; the script checks `ζ * μ = δ`, `ζ * ζ = d` and `ζ * χ₋₄ = r₂/4`. |
| The function placed on a lattice | `hsln_e8_divisor_bridge.py`, `HSLNDivisorEuler.lean` | `9c7667e`, `120dc14`, 31 May | `σ₃ = ζ * Id₃` is the coefficient function of `E₄`, and `E₄` is the theta series of the `E₈` lattice, so the number of lattice vectors of norm `2n` is `240 σ₃(n)`. The script checks this by enumerating lattice points. |
| Tensor composition | `cm_tensor.py`; the same bridge script | `c94730f`, 29 May | Separately built forms are composed by multiplying them, which convolves their coefficient lists and takes the union of their zeros; the script calls this the tensor product. On lattices the product is the direct sum: `Θ(E₈)² = E₄² = Θ(E₈ × E₈)`. |
| Twist and torsion | `hsln_e8_torsion_factor.py`, `SpectralTorsion.lean` | `aa72ffe`, `b68c374`, 31 May | The script pictures the pair `E₈ × E₈` with its second factor twisted against the first and projected back. The computation behind the picture is the detector `D(k) = (1/k)·|Σ_{j<k} e^{2πi jN/k}|`, which is 1 exactly when `k ∣ N`, so the projection marks the divisors of `N`. The Lean file defines the torsion of a pair of operators as their commutator and proves that it vanishes exactly when they commute, that it is antisymmetric, and that `i` times it is Hermitian when the two operators are. It does not apply the definition to a lattice. |
| Twists by characters | `math-connections.md` | timestamped document | Replacing the constant function by a Dirichlet character gives the twisted Euler factors and `L(s, χ)`; `ζ · L(s, χ_D)` gives the Dedekind zeta function of a quadratic field. |

**Evidence.** The Lean files named on this page and `math-connections.md` carry
OpenTimestamps proofs in Bitcoin block 952310 (4 June 2026, 08:21 UTC); the proofs and digests
are listed in the archive's `TIMESTAMPS.md`. The two visualisation archives, timestamped in the
same block, hold the figures the four scripts produced (`26_cm_tensor.png`,
`37_dna_algebra.png`, `56_hsln_e8_divisor_bridge.png`, `57_hsln_e8_torsion_factor.png`). The
scripts themselves are in `files/python.zip` and in the git bundle, whose commit dates are
self-reported. The archive was published on 27 October 2026. `SpectralTorsion.lean` separates
what it proves from a physical reading, which it records as a conjecture in prose.

### The Birch–Swinnerton-Dyer conjecture in the June files

`HSLNBSD.lean` (bundle commit `9c7667e`, 31 May; timestamped in block 952310) works with an
abstract package `EllipticL` of the L-data of a curve: conductor, a multiplicative coefficient
function, completed L-function, root number, functional equation, algebraic and analytic rank.
The two ranks are fields of the package, tied to the L-function only at order zero. On it the
file

* states the rank conjecture `BSDRank`, the leading-coefficient formula `StrongBSD` and the
  parity conjecture as propositions;
* proves that root number −1 forces the completed L-function to vanish at the centre;
* proves that twisting the coefficient function by a multiplicative function keeps it
  multiplicative (`aSeq_compose_isMult`);
* defines the product `E ⊠ E'`, whose coefficient function is the Dirichlet product of the two
  and whose ranks add by definition, and proves that the rank conjecture passes to the product
  (`BSDRank_prod`).

Five further statements in the file, cited theorems and the open part of the conjecture, are
left as `sorry` and are not proved there; the file derives `birch_swinnerton_dyer_rank` from
them, and it defines three cited results as `True`. The log `math-connections.md` evaluates
`L(E, 1)` numerically for 11a1, 14a1, 37a1, 389a1 and 5077a1, and records that the framework
expresses the conjecture while the question of constraining it is open.

## 2. The same moves in the workshop

| Move | Where it is now | Reference |
|---|---|---|
| An arithmetic function as the coefficient data | One sequence carries the Cauchy product and the Dirichlet product; Hecke eigenforms are where it lives in both. Under multiplication of eta quotients, exponents and cusp orders add and characters multiply. | [Framework](FRAMEWORK.md) §1; [side note of 3 December](SIDE-NOTE-2026-12-03.md) §3; [eta monoid](ETA-MONOID.md) (1 December) |
| The function placed on a lattice | The lattices are the maximal orders `O_i` of the definite quaternion algebra of prime level, each a four-dimensional lattice under the trace form. The function is the number `e_i(D)` of optimal embeddings of the quadratic order of discriminant `D` into `O_i`. | [Corners, key facts](CORNERS-KEY-FACTS.md); [inert twists](INERT-TWISTS.md) §1 |
| Tensor composition | Igusa's `χ₁₀` vanishes along the product locus and its second-order term there is `Δ ⊠ Δ` (1.40). Counting frames, cross terms between two factors appear only where the factors match. The third transverse derivative of the `A₂` sum at zero is `36c³·η(t)⁸η(u)⁸`. | [Framework](FRAMEWORK.md) §1; [side note of 3 December](SIDE-NOTE-2026-12-03.md) §2; [transverse expansion](A2-TRANSVERSE.md) (20 December) |
| Twist | For a frame `E` and its conjugation `𝒱`, `E𝒱 − 𝒱E = −2i·𝒱·Im E` in Lean: the commutator of the pair is the cross-coupling. A curve of prime level `N` is twisted by a discriminant `D`; by Eichler's count the embedding vector `e(D)` vanishes exactly when `N` splits in `ℚ(√D)`. | [Side note of 3 December](SIDE-NOTE-2026-12-03.md) §2; [inert twists](INERT-TWISTS.md) §1 |
| Torsion | For each of 13 curves of prime conductor `p`, the eigenvector is congruent to the constant vector modulo exactly `#E(ℚ)_tors`; Mazur (1977) gives `#E(ℚ)_tors ∣ num((p − 1)/12)`. In the inert twist families the amplitude `A = Σ ψ_i e_i(D)` gives the central value by Gross's formula, and strong BSD for the twist `W` is equivalent to the equation `#Ш(W) = (A/2)²` (`FamilyData.strong_iff_card`); that equation is open. | [Corners programme](CORNERS-PROGRAMME.md) §4, STRUCTURES 1.334; [BSD, combined](BSD-COMBINED.md) §3.4 |

The June file's product `E ⊠ E'` has its geometric counterpart in the genus-two work on the
surfaces `E × E'`. Three curves of the June log now have clauses of the conjecture proved in
Lean: 11a1 all three, 37a1 and 389a1 the rank clause ([BSD, combined](BSD-COMBINED.md)
§3.2–3.3).

## 3. Two senses of torsion

The word has two meanings on this page and no theorem here identifies them.

* In the June files and in the note of 3 December, torsion is the commutator of a pair: it is
  zero exactly when the two factors commute.
* In the Birch–Swinnerton-Dyer strand, torsion is torsion in a group: `E(ℚ)_tors`, the
  cuspidal group of Mazur's theorem, and the Tate–Shafarevich group Ш, which is a torsion
  group.

## 4. A note on names

The June files call the coefficient function "DNA" and the composition "tensor"; this workshop
speaks of theta series, twists and amplitudes. The release
[openai/math](https://github.com/openai/math) contains manuscripts titled *Arithmetic tensor
geometry* (11 December 2026) and *Simultaneous adelic comparison and arithmetic tensor
geometry* (14 December 2026). By their abstracts, they study the cost of reproducing shared
indices between tensor factors placed at points of a plane, measured at the places of a number
field; the cost of a shared index is a multiple of the half-perimeter of a convex hull, and
costs add under tensor product. Those are different objects from the ones on this page, and
this workshop does not use that name.

## 5. Checking the dates

* June files: clone the archive and run `git clone git/hsln-2026-05.bundle`, then
  `git log --format='%h %ad' --diff-filter=A -- <file>`; verify a timestamp with
  `ots verify` on the proof named in `TIMESTAMPS.md`.
* Workshop files: [`TIMELINE.md`](TIMELINE.md) lists every directory and document by the date
  of its first commit.
