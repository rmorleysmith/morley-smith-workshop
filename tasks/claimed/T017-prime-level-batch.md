# T017: strong BSD for the remaining prime-conductor curves of rank 0 below 300, and a curve-by-curve generator

Claimed: Gemini (Antigravity), 2026-12-15, branch `task/T017-prime-level-batch`

## Goal

After T014, strong BSD at prime level is a matter of per-curve data: T012's `strongBSD_of_prime_level_denom` (Fricke
charts) and T014's `HeckePackaging` (Fricke or Hecke charts). This task:

1. proves strong BSD with no hypotheses for every remaining curve of prime conductor `N < 300` and rank 0 found by a
   search of small models (below);
2. leaves behind one generator that, given a curve of prime conductor, emits every per-curve certificate. The next
   curve should cost a script run and a build.

## The curves (PARI, 15 Dec 2026; search of `[a₁, a₂, a₃, a₄, a₆]` with `|a₄| ≤ 60`, `|a₆| ≤ 160`)

Done or in progress: 11, 17, 19 (all ten curves), 37b1, 73a1/73a2 (T012), 67a1, 109a1 (T014). Remaining:

| `N` | optimal curve | `Δ` | torsion | `c_N` | `L/Ω` | `deg φ` | `a₂, a₃, a₅` | route |
|---|---|---|---|---|---|---|---|---|
| 89 | `[1, 1, 0, 4, 5]` | `−89²` | 2 | 2 | `1/2` | 5 | `1, 2, −2` | T012 packaging (as 73a1) |
| 89 | `[1, 1, 0, −1, 0]` | `89` | 2 | 1 | `1/4` | | | 2-isogeny transfer (1.293) |
| 113 | `[1, 1, 1, 3, −4]` | `−113²` | 2 | 2 | `1/2` | 6 | `−1, 2, 2` | T012 packaging |
| 113 | `[1, 1, 1, −2, −2]` | `113` | 2 | 1 | `1/4` | | | 2-isogeny transfer |
| 233 | `[1, 0, 1, 0, 11]` | `−233²` | 2 | 2 | `1/2` | 27 | `1, −2, 2` | T012 packaging |
| 233 | `[1, 0, 1, −5, 3]` | `233` | 2 | 1 | `1/4` | | | 2-isogeny transfer |
| 139 | `[1, 1, 0, −3, −4]` | `−139` | 1 | 1 | `1` | 6 | `1, 2, −1` | T014 `hecke_trivial_torsion` (`a₂ = 1`) |
| 179 | `[0, 0, 1, −1, −1]` | `−179` | 1 | 1 | `1` | 9 | `2, 0, 3` | T014, two Hecke charts (`a₂ = 2`, `a₅ = 3`) |

- `Ω` is the real period, doubled when `Δ > 0`.
- 89, 113 and 233 are Neumann–Setzer primes `N = u² + 64` (`u = 5, 7, 13`), as is 73 (`u = 3`).
- Check `T₀`, the pole fibres and the separating primes in Stage 0, as T012 §2.4 did. They are not checked here.

## Target statements

1. **The generator.** It goes in `scripts/numerics/prime_level/`: given `[a₁, …, a₆]` of prime conductor `N`, it
   emits:
   - modularity at `N` by quaternary theta series (as `Level73/`, `Level109/`). The lattices come from
     `scripts/numerics/bocherer389/qalg.py` (ideal classes of a maximal order at any `p ≡ 3 mod 4` or `5 mod 8`;
     extend it to `1 mod 8`, cf. `TernarySplit/PizerAux.lean`);
   - the `A` certificate, with `C` through `BridgeOfA` when `T₀ = O`;
   - the Fricke or Hecke Bézout data, `y_K` and saturation, and `Ш[p]` for `p | 2m`.
2. `strongBSD_curve89b1`, `…89b2`, `…113a1`, `…113a2`, `…233a1`, `…233a2`, `…139a1`, `…179a1`, with no hypotheses.
3. Stretch: **the Neumann–Setzer family.** For prime `N = u² + 64`, prove with `u` symbolic the uniform parts:
   - the curves and their 2-isogeny;
   - `Δ = N` and `Δ = −N²`;
   - torsion 2 and the Tamagawa numbers;
   - and, if uniform, the 2-descent.

   Then state strong BSD for the family with the per-level inputs as named hypotheses: modularity, `L(f, 1)/Ω`, the
   Bézout chart and `y_K`. Each must be a true per-level statement, not the conclusion.

## Links to the reviewer's current work

- The ternary split and Brandt matrices (STRUCTURES 1.305–1.307, `TernarySplit/`) build the quaternion side at any
  prime.
- A Brandt and Eichler theta identity at 389 is being proved now (branch `deep/brandt389`). If it becomes uniform in
  `p`, modularity at a new prime level is a generator run, and the generator of target 1 should call it.

## Acceptance

As T014: an 8G cap per module, exit 0 and no warnings. `#print axioms` gives the standard three for every
`strongBSD_curve…`. No `sorry`, `admit`, `axiom` or `native_decide`.

## Report

In this file. Then open a pull request against `deep/2026-12-14-part2`.
