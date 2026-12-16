# Prime-Level Strong BSD Generator (`scripts/numerics/prime_level/`)

Exact PARI/GP + Python certificate generator for unconditional `FormalConjectures.StrongBSD` on
rank-0 elliptic curves of prime conductor `N`.

## Architecture

Every curve is proved through the weight-12 Bézout and weight-14 CM-ideal pipeline in
`TauTrack/HeegnerDenom/` (and `TauTrack/NeumannSetzer/` for the `N = (4k + 1)² + 64` family):

1. **`common.py`**:
   - Quaternion maximal-order basis & Brandt eigenvector via `scripts/numerics/bocherer389/qalg.py`
     (extended to `p ≡ 1 (mod 8)` using Pizer's quadratic-nonresidue maximal order).
   - Fricke-dual closure (`A_k = N · G_k⁻¹`) with exact `qfisom` unimodular isometries and
     coordinate permutation `A[0][0] ≥ A[1][1] ≥ A[2][2] ≥ A[3][3]` to minimise inner 3D box volumes.
   - Weight-4 (Fricke, `T₀ ≠ O`) or weight-2 (Hecke `T₂`, `T₀ = O`) modular parametrization `(F, G)`
     with exact Weierstrass differential identity `4 H² = φ² F (4 G³ + b₂ G² F + 2 b₄ G F² + b₆ F³)`.
   - Weight-12 Bézout identity `U · F + V · (F|_w_N or F_{T₂}) = D · η(τ)¹² η(Nτ)¹²`.
   - Conductor-1 CM matrices `(γ₁, γ_N, γ_J)` over `Kneg2` or `Kneg7` and weight-14 CM-ideal
     decompositions for `F, G, φ, h` yielding exact `K`-rational `y_K`.
   - Fricke `L(f, 1)` bounds, real period `Ω` lower bounds, minimal quadratic twist `Emin`,
     `DupBounds` cofactors & piecewise Bernstein positivity certificates, and quadratic-residue sieve.
2. **`emit_modularity.py`**: emits `Lattices<N>`, `Theta<N>_<k>_Raw` (automatically using
   Cholesky-pruned 64-way `FastThetaPure` slice splits when `M > 600` to keep every module under
   ~3.5 GB), `Theta<N>_Facts_Raw`, `Theta<N>`, `Newform<N>`, `EtaCert<N>_Raw`, `EtaCert<N>`,
   `X0<N>_Raw`, `X0<N>`, `Modularity<N>`, `Bridge<N>`.
3. **`emit_chart.py`**: emits `Bezout<N>_Raw` (automatically switching from `BoxSlicePure`
   Kronecker integers to chunked `PolyTruncPure` `List Int` arithmetic when the Bézout integer
   `D_bez` exceeds 1024 bits), `Bezout<N>`, `Instance<N>`.
4. **`emit_basepoint.py`**: emits `BaseCert<N>_Raw` (with the same automatic `PolyTruncPure`
   chunked monomial + `A10`/`A11`/`A20`/`A21` checkpoint path when the CM scaling denominator
   exceeds 1200 bits), `BaseCert<N>`, `BasePoint<N>`.
5. **`emit_saturation.py`**: emits `Saturation<N>` (integral and `q²`-denominator descent via
   `ScaledIntegralDescent.lean`).
6. **`emit_sha_and_bsd.py`**: emits `StrongBSD<N>` (via `NeumannSetzer/Family.lean` for
   `N = (4k + 1)² + 64`, or `Cubic*.lean` + `ShaTwo<N>.lean` + `HeckePackaging.lean` for
   trivial-torsion curves).
7. **`stage0_check.py`**: exact numerical verification of all stages without writing Lean files.
8. **`generate.py`**: CLI driver.

## Usage

Always run Python under a 4 GB cap with `-I`:

```bash
# Exact Stage-0 verification of all 5 T017 curves:
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
  ~/Math/.venv/bin/python -I scripts/numerics/prime_level/stage0_check.py --all

# Generate a single curve (e.g. 89b1 -> tau-track/TauTrack/Level89/):
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
  ~/Math/.venv/bin/python -I scripts/numerics/prime_level/generate.py --curve 89b1

# Generate a custom prime-conductor curve:
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
  ~/Math/.venv/bin/python -I scripts/numerics/prime_level/generate.py \
  --level 139 --ainvs 1,1,0,-3,-4 --label 139a1 --chart wt2_hecke2 --cm Kneg2
```

Build each generated Lean module individually under the 8 GB cap (never whole-project `lake build`):

```bash
cd tau-track
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  /usr/bin/time -v lake build TauTrack.Level89.StrongBSD89
```
