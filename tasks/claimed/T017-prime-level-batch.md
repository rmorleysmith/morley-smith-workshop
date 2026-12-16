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

Completed 2026-12-16 on branch `task/T017-prime-level-batch` (rebased cleanly onto `origin/deep/2026-12-14-part2` at `d37cf61`).

### 1. Summary of proved target statements

All eight requested prime-conductor rank-0 elliptic curves below 300 are proved unconditionally (`FormalConjectures.StrongBSD` with **no hypotheses**), together with the symbolic Neumann–Setzer family `N = (4k + 1)² + 64`, eleven general constructor/kernel modules in `TauTrack/HeegnerDenom/`, and the curve-by-curve certificate generator in `scripts/numerics/prime_level/` (using the `p ≡ 1 (mod 8)` maximal order in `scripts/numerics/bocherer389/qalg.py`, now merged upstream in `4cafe39`).

#### 1.1 Unconditional Strong BSD declarations (all 8 curves; exact `a`-invariants verified by `rfl`)

| Curve | Exact `[a₁, a₂, a₃, a₄, a₆]` (`rfl`) | Declaration | Route | `#print axioms` |
|---|---|---|---|---|
| `89b1` | `[1, 1, 0, 4, 5]` | `TauTrack.Level89.strongBSD_curve89b1` | `strongBSD_neumannSetzer_family_light` (`k = 1`, `rfl`) | `[propext, Classical.choice, Quot.sound]` |
| `89b2` | `[1, 1, 0, −1, 0]` | `TauTrack.Level89.strongBSD_curve89b2` | `strongBSD_neumannSetzer_family_light` (`k = 1`, `rfl`) | `[propext, Classical.choice, Quot.sound]` |
| `113a1` | `[1, 1, 1, 3, −4]` | `TauTrack.Level113.strongBSD_curve113a1` | `strongBSD_neumannSetzer_family_light` (`k = −2`) + `strongBSD_of_variableChange` | `[propext, Classical.choice, Quot.sound]` |
| `113a2` | `[1, 1, 1, −2, −2]` | `TauTrack.Level113.strongBSD_curve113a2` | `strongBSD_neumannSetzer_family_light` (`k = −2`) + `strongBSD_of_variableChange` | `[propext, Classical.choice, Quot.sound]` |
| `233a1` | `[1, 0, 1, 0, 11]` | `TauTrack.Level233.strongBSD_curve233a1` | `strongBSD_neumannSetzer_family_light` (`k = 3`) + `strongBSD_of_variableChange` | `[propext, Classical.choice, Quot.sound]` |
| `233a2` | `[1, 0, 1, −5, 3]` | `TauTrack.Level233.strongBSD_curve233a2` | `strongBSD_neumannSetzer_family_light` (`k = 3`) + `strongBSD_of_variableChange` | `[propext, Classical.choice, Quot.sound]` |
| `139a1` | `[1, 1, 0, −3, −4]` | `TauTrack.Level139.strongBSD_curve139a1` | `strongBSD_of_prime_level_hecke_trivial_torsion` (wt-2 `T₂`, `a₂ = 1`) | `[propext, Classical.choice, Quot.sound]` |
| `179a1` | `[0, 0, 1, −1, −1]` | `TauTrack.Level179.strongBSD_curve179a1` | `strongBSD_of_prime_level_hecke_trivial_torsion` (wt-2 `T₂`, `a₂ = 2`, odd `p`) | `[propext, Classical.choice, Quot.sound]` |

Each level also exports `strongBSD_curve<label>_full : Module.finrank ℤ E.toAffine.Point = 0 ∧ E.sha = ⊥ ∧ E.BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD E.toAffine`.

#### 1.2 Full `#print axioms` verification

Verified under the 8G cap via `lake env lean --stdin`:
```text
'TauTrack.Level89.strongBSD_curve89b1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level89.strongBSD_curve89b2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level113.strongBSD_curve113a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level113.strongBSD_curve113a2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level139.strongBSD_curve139a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level179.strongBSD_curve179a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level233.strongBSD_curve233a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.Level233.strongBSD_curve233a2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.sha_torsionBy_two_nsE1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.sha_torsionBy_two_nsE2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.card_torsion_nsE1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.card_torsion_nsE2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.strongBSD_neumannSetzer_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.strongBSD_neumannSetzer_family_light' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.NeumannSetzer.strongBSD_of_variableChange' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelve.ofWeightFourFrickeBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelve.ofWeightFourFrickeBezout' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelve.ofWeightTwoHeckeTwoBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelve.ofWeightTwoHeckeTwoBezout' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelveInstance.ofWeightFourFrickeBridge_of_h' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.WeightTwelveInstance.ofWeightTwoHeckeTwoBridge_of_h' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.ringClassHeegnerPointsOfFrickeLight' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.strongBSD_of_prime_level_fricke_light' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.DenomBridge.ofA_of_rat_T0' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.PrimeLevelBridge.periodBridge_of_weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.PrimeLevelBridge.frickeRelation_of_two_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.PrimeLevelBridge.frickeRelation_of_trivial_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.exists_int_or_div_sq_of_nsmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.CmIdealFourteen.heckeBaseOne_of_wt4_cm_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.CmIdealFourteen.heckeBaseOne_of_wt2_cm_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.frobeniusTrace_eq_of_rel_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.frobeniusTrace_eq_one_of_split_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.FastThetaPure.boxPowP_eq_packP_of_even_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.HeegnerDenom.PolyTruncBridge.TCert.coeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

### 2. Stage 0 & per-level arithmetic data

Three architectural discoveries from Stage 0 (recorded in `tasks/ROUND-4.md`) shaped the entire implementation:

1. **Weight-12 Bézout route eliminates all high-weight `M_A`/`M_C` Sturm certificates.** Instead of clearing poles of `x = G/F` with `D(j)²` (which required high-weight modular forms at every level), we take the denominator directly from the modular parametrization's own `F` normalized by the nowhere-vanishing symmetric weight-12 eta product `η_sym(τ) = η(τ)¹² η(Nτ)¹²`:
   - For Neumann–Setzer curves (`T₀ ≠ O`, `F, G ∈ M₄(Γ₀(N))`): `d = F³ / η_sym`, `A = G F⁵ / η_sym²`, with a single **weight-12 Fricke–Bézout identity** `U · F + V · (F|_w_N) = D_bez · η_sym` (`U, V ∈ M₈(Γ₀(N))`).
   - For trivial-torsion curves (`T₀ = O`, `F, G ∈ M₂(Γ₀(N))`): `d = F⁶ / η_sym`, `A = G F¹¹ / η_sym²`, with a single **weight-12 Hecke-2 Bézout identity** `U · F + V · F_{T₂} = D_bez · η_sym` (`U ∈ M₁₀(Γ₀(N))`, `V ∈ M₆(Γ₀(N))`, where `F_{T₂}(τ) = F(2τ) F(τ/2) F((τ+1)/2) ∈ M₆(Γ₀(N))`).
   - Raising the identity to the 12th/24th power via `binom_split_pow` automatically yields the `FrickeBezout` / `HeckeBezout 2` certificate in `WeightTwelveChart.lean` — completely replacing `Cert<N>_MA` and `Cert<N>_MC` at all five levels.
2. **At level 179, `ℓ = 2` alone suffices.** `179a1` has `a₂ = 2`, which is invertible modulo every odd prime `p`, while `p = 2` is handled by 2-descent (`Cubic716.lean` + `ShaTwo179.lean`), so no second `ℓ = 5` chart is required.
3. **Uniform Neumann–Setzer models.** Every prime `N = u² + 64` with `u ≡ 1 (mod 4)` (`u = 4k + 1`, sign fixed so `k ∈ ℤ`) has global minimal models `nsCurve1 k = [1, k, 0, 4, 4k + 1]` (`Δ = −N²`) and `nsCurve2 k = [1, k, 0, −1, 0]` (`Δ = N`), matching `89b1/89b2` (`k = 1`) by `rfl` and `113a1/113a2` (`k = −2`), `233a1/233a2` (`k = 3`) via a single integral `VariableChange ℚ`.

| Quantity | `89b1 / 89b2` | `113a1 / 113a2` | `233a1 / 233a2` | `139a1` | `179a1` |
|---|---|---|---|---|---|
| Working model (`nsCurve1 k` or `curveN`) | `[1, 1, 0, 4, 5]` (`k = 1`) | `[1, −2, 0, 4, −7]` (`k = −2`) | `[1, 3, 0, 4, 13]` (`k = 3`) | `[1, 1, 0, −3, −4]` | `[0, 0, 1, −1, −1]` |
| `VariableChange` to LMFDB target(s) | `rfl` | `(u, r, s, t) = (1, 1, 0, 0)` | `(u, r, s, t) = (1, 1, −1, 0)` | `rfl` | `rfl` |
| `T₀` & chart route | `T₀ ≠ O`, wt-4 Fricke | `T₀ ≠ O`, wt-4 Fricke | `T₀ ≠ O`, wt-4 Fricke | `T₀ = O`, wt-2 Hecke `T₂` (`a₂ = 1`) | `T₀ = O`, wt-2 Hecke `T₂` (`a₂ = 2`) |
| Split node `(x₀, y₀)` & slopes mod `N` | `(21, 34)`, `(20, 68)` | `(30, 98)`, `(31, 81)` | `(55, 89)`, `(92, 140)` | `(47, 46)`, `(20, 118)` | `(66, 89)`, `(52, 127)` |
| Quaternion lattices (`nlat` / `dim M₂` / `nf`) | `9` / `8` / `7` | `13` / `10` / `7` | `27` / `20` / `13` | `15` / `12` / `5` | `19` / `16` / `7` |
| `TableEigen` `(S_nf, M_nf)` / `X0` `M_x0` | `(16, 225)` / `150` | `(20, 361)` / `190` | `(40, 1521)` / `390` | `(24, 529)` / `140` | `(31, 900)` / `180` |
| `(F, G)` weight & `F[2] = G[0]` | wt 4, `154440` | wt 4, `95760` | wt 4, `162456840` | wt 2, `4` | wt 2, `4` |
| Wt-12 Bézout `M_bez` / `bits(D_bez)` / `(nzU, nzV)` | `90` / `1202b` / `(54, 30)` | `114` / `1537b` / `(68, 38)` | `234` / `7541b` / `(138, 78)` | `140` / `358b` / `(106, 12)` | `180` / `604b` / `(80, 15)` |
| CM field `K`, split `π`, `(b, c)` | `ℚ(√−2)`, `(−9, 2)`, `(80, 18)` | `ℚ(√−7)`, `(3, −8)`, `(85, 16)` | `ℚ(√−2)`, `(−15, 2)`, `(218, 51)` | `ℚ(√−2)`, `(11, 3)`, `(100, 18)` | `ℚ(√−2)`, `(9, 7)`, `(156, 34)` |
| Wt-14 CM cert `M_cm` / `max bits(D)` | `105` / `534b` | `133` / `766b` | `273` / `1326b` | `163` / `729b` | `210` / `1312b` |
| Exact `y_K` on working model (`(x, y)`) | `(1/18 − 25/18 √−2, 11/27 + 25/108 √−2)` | `(1 + 2ω, −2 + 3ω)` | `(1/2 − 1/2 √−2, 7/2 − 1/4 √−2)` | `(−7/4, 7/8 + 3/8 √−2)` | `(1/2, −1/2 + 3/4 √−2)` |
| Minimal twist `Emin`, `P_min` vs `G` | `[0, −1, 0, 223, −1855]`, `G + T₂`, `G = (2563/9, −129700/27)` (`q = 3`) | `[1, 0, 0, 146, 1749]`, `G = (20, −123)` | `[0, 1, 0, 31, −5729]`, `G = (250, 3961)` | `[0, −1, 0, −225, 1409]`, `2G`, `G = (11, 12)` | `[0, 0, 0, −4, 6]`, `2G`, `G = (−1, 3)` |
| `Ш[2] = ⊥` proof | Uniform `NeumannSetzer` 2-descent | Uniform `NeumannSetzer` 2-descent | Uniform `NeumannSetzer` 2-descent | `Cubic139` (`X³ − 8X − 9`, `Δ = −139`, `h = 1`) + `ShaTwo139` | `Cubic716` (`X³ − 4X − 6`, `Δ = −716`, `h = 1`) + `ShaTwo179` |

---

### 3. Stretch: symbolic Neumann–Setzer family (`TauTrack/NeumannSetzer/`)

For arbitrary `k : ℤ` and prime `N : ℕ` with `(N : ℤ) = (4k + 1)² + 64`, `NeumannSetzer/Descent.lean` (1,365 lines) and `NeumannSetzer/Family.lean` (275 lines) prove **uniformly in `k` and `N`**:

- **Models & invariants**: `nsCurve1 k = [1, k, 0, 4, 4k + 1]`, `nsCurve2 k = [1, k, 0, −1, 0]`, `Δ_nsCurve1` (`Δ = −N²`), `Δ_nsCurve2` (`Δ = N`), `isCoprime_c₄_Δ_nsCurve{1,2}`, `isGlobalMinimal_nsE{1,2}`, `exists_nsCurve1_split_I2_node` (explicit symbolic split `I₂` node modulo `N`).
- **2-isogeny & invariants**: explicit degree-2 Vélu isogeny `isogeny_ns : nsE1 k → nsE2 k`, `pullbackDifferential_isogeny_ns` (`φ* ω₂ = ω₁`), `realKummerRatio_isogeny_ns`, `tamagawaProduct_nsE1` (`= 2`), `tamagawaProduct_nsE2` (`= 1`), `card_torsion_nsE{1,2}` (`= 2` on both curves, using `#E(𝔽₂) ∣ 4` and the odd-prime reduction / `2`-torsion check), and `frobeniusTrace_nsCurve1_two_ne_three` (`a₂ ≢ 3 (mod p)` for every odd prime `p`).
- **Uniform 2-descent**: `card_selmerGroup_dual_isogeny_ns_le` (`#Sel_{φ̂}(nsE2 k) ≤ 2`), `sha_torsionBy_two_nsE1 : (nsE1 k).sha.torsionBy 2 = ⊥`, `sha_torsionBy_two_nsE2 : (nsE2 k).sha.torsionBy 2 = ⊥`.
- **Uniform transfer**: `strongBSD_nsE2_of_nsE1` transfers `rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ StrongBSD` from `nsE1 k` to `nsE2 k` with zero extra per-level hypotheses.
- **Model transport**: `strongBSD_of_variableChange` transports the full Strong BSD package across any `VariableChange ℚ`.

#### Exact hypotheses of `strongBSD_neumannSetzer_family` / `strongBSD_neumannSetzer_family_light` / `strongBSD_neumannSetzer_family_of_chart`
All three theorems take only the true per-level inputs and output `rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD` for **both** `nsE1 k` and `nsE2 k`:
- **Finite arithmetic data (`decide` / `norm_num`)**: `k : ℤ`, `N : ℕ`, `[Fact N.Prime]`, `hN_eq : (N : ℤ) = (4 * k + 1) ^ 2 + 64`.
- **Per-level proofs**:
  1. Modular parametrization & denominator bridge: `D : DenomBridge N (nsE1 k)`, `fr : D.base.FrickeRelation (-1)`, `hT₀ : fr.T₀ ≠ 0`;
  2. Modularity: `hhecke` (Hecke eigenform at all primes `ℓ ≠ N`) and `htraces` (`a_ℓ(nsCurve1 k) = a_ℓ(f)` for all `ℓ ≠ N`);
  3. Coarse central value bounds: `hL_pos : 0 < (L(f, 1)).re` and `hL_lt : 2 * (L(f, 1)).re < 3 * Ω(nsE1 k)` (which automatically pin `L(f, 1) = Ω / 2` using `addOrderOf fr.T₀ = 2`);
  4. Separating chart & conductor-1 base point: `K` imaginary quadratic (`hK : finrank ℚ K = 2`), plus:
     - in `strongBSD_neumannSetzer_family`: `bez : D.FrickeBezout fr`, `base : DenomBaseOne D fr bez K hK`, and `h5` (non-divisibility of `base.yK` by odd primes `p`);
     - in `strongBSD_neumannSetzer_family_light`: `bez : D.FrickeBezout fr`, `base : HeckeBaseOne D fr K hK` (needs only `d₀ ∈ Kˣ`, no `df₀/u₀/v₀` evaluations), and `h5`;
     - in `strongBSD_neumannSetzer_family_of_chart`: per-odd-prime `ChartSeparation D fr hK p` (Fricke or Hecke).

Levels 89, 113, and 233 all instantiate `strongBSD_neumannSetzer_family_light` directly (`strongBSD_ns_{89,113,233}_pair`).

---

### 4. General constructors and kernels in `TauTrack/HeegnerDenom/`

| Module | Main declarations | Finite data (`decide` / `norm_num`) | Proof hypotheses |
|---|---|---|---|
| `WeightTwelveChart.lean` (2,575 lines) | `EvenQuatGram.thetaForm_fricke`, `FrickeDualMF`, `heckeProdTwoMF`, `ofWeightFourFrickeBridge`, `ofWeightFourFrickeBezout`, `ofWeightTwoHeckeTwoBridge`, `ofWeightTwoHeckeTwoBezout` | Prime `N ≠ 2`, `D_bez ≠ 0`, `q`-expansion identities up to Sturm bound for `U · F + V · (F|_w_N or F_{T₂}) = D_bez · η_sym` | Modularity & Fricke-duality of `F, G, U, V`, Weierstrass differential identity on dense open set, `PeriodBridge` + `FrickeRelation (-1)` |
| `WeightTwelveInstance.lean` (368 lines) | `ofWeightFourFrickeBridge_of_h`, `ofWeightTwoHeckeTwoBridge_of_h`, `hU_lift_of_weight_eq` | Leading `q`-coefficients of `F, G, φ, h` and `c₀ ≠ 0` | `PeriodBridge`, `FrickeRelation (-1)`, `q`-expansion Weierstrass identity `4 h² = φ² F I(G, F)` |
| `FrickeLight.lean` (1,206 lines) | `ringClassHeegnerPointsOfFrickeLight`, `strongBSD_of_prime_level_fricke_light` | Prime `N ≠ 2`, `m > 0`, `|Δ| = N^m`, `IsCoprime c₄ Δ`, `a₂ ≢ 3 (mod p)`, split `I_m` node | `DenomBridge`, `FrickeRelation (-1)`, `FrickeBezout`, `HeckeBaseOne` (no `df₀/u₀/v₀` pins!), Hecke/trace modularity, `L/Ω`, `Ш[p]` for `p ∣ 2m`, `(h5)` |
| `BridgeOfAFricke.lean` (788 lines) | `DenomBridge.ofA_of_rat_T0` | Rational `T₀` coordinates `(xT, yT)` with `T₀ ≠ O`, `d(∞) ≠ 0`, `d(0) ≠ 0` | `PeriodBridge`, `FrickeRelation (-1)`, `A` holomorphic/rational at `∞`, raw `q`-series proxy `C₀` near `∞` (removes `C` and `0`-cusp certs) |
| `PrimeLevelBridge.lean` (1,003 lines) | `periodBridge_of_weight_eq`, `L_re_bounds_of_fricke_table`, `minimalRealPeriod_ge_of_two_bounds`, `frickeRelation_of_{two,trivial}_torsion` | Prime `N`, newform coefficient table `tab` up to `M`, rational `qlo, qhi` bounds, `x`-bound on real roots | Hecke-eigenform & trace congruence `f`, `q`-expansion Weierstrass identity, torsion order `1` or `2` |
| `CmIdealFourteen.lean` (790 lines) | `eval_of_cm_ideal_fourteen_scaled`, `heckeBaseOne_of_wt{4,2}_cm_eval`, `heegnerPrime_Kneg{2,7}_of_split`, `hconj_of_fricke_gammaJ` | Split representation `N = a² + 2b²` or `a² + ab + 2b²`, CM matrices `(γ₁, γ_N, γ_J)`, weight-14 CM-ideal `q`-expansion identities | `E₄, E₆` CM ratios, `WeightTwelve` `DenomBridge` & `FrickeRelation (-1)` |
| `ScaledIntegralDescent.lean` (212 lines) | `exists_int_or_div_sq_of_nsmul_eq` | Integer `q > 0` (common denominator of `x(G) = a/q²`, e.g. `q = 3` at `89b1`), prime `p`, height bound `B` | `y² = x³ + A x + B` integral model & `DupBounds` height inequality; reduces `p • Q = G` to finitely many `x ∈ ℤ` or `x ∈ (1/q²)ℤ` |
| `HondaUnit.lean` (233 lines) | `frobeniusTrace_eq_of_rel_unit`, `frobeniusTrace_eq_one_of_split_node` | Prime `p ≠ 2`, good-reduction curve `W`, `u = F[2]` unit mod `p` (`F[2] ≢ 0 mod p`), or split node `(x₀, y₀, α)` | Modular relation `F` vs `G` mod `p` (proves `a_p(W) = a_p(f)` at every prime `p ∤ 2 · F[2]`) |
| `FastThetaPure.lean` (614 lines) | `B64`, `Chol4`, `boxB64SliceP`, `boxPowP_eq_packP_of_even_parts` | Zero-import: Gram matrix `q`, exact integer Cholesky lower bounds `Chol4`, slice bounds, packed bitstring `packP` | Exact equivalence to `BoxSlicePure.boxPowP` (no Mathlib imports; cuts 4D lattice enumeration by ~50× for `M = 900, 1521`) |
| `PolyTruncPure.lean` & `PolyTruncBridge.lean` (470 lines) | `addT`, `subT`, `scaleT`, `mulT`, `powT`, `shiftT`, `thetaT`, `eqTruncT`, `allZeroT`, `TCert` | Zero-import `List Int` truncated `ℤ⟦X⟧/(X^k)` kernel + `decide +kernel` checks | Soundness bridge `TCert M f l` into `PowerSeries ℤ` (handles 7541-bit `Bezout233` & 1326-bit `BaseCert233` under 5.3 GB RSS) |

---

### 5. Curve-by-curve generator (`scripts/numerics/prime_level/`) and `qalg.py`

- **`scripts/numerics/bocherer389/qalg.py`**: the `p ≡ 1 (mod 8)` Pizer maximal-order extension (`Alg(p, ell)`, matching `TernarySplit/PizerAux.lean`) landed independently in `origin/deep/2026-12-14-part2` (`4cafe39`) with the exact same order; rebasing onto `d37cf61` adopts upstream's `qalg.py` directly (zero diff on pre-existing files), validated on `N = 89, 113, 233`.
- **`scripts/numerics/prime_level/`** (9 files, 14,768 lines):
  - `common.py`: quaternion ideal classes, Brandt eigenvector, Fricke-dual `qfisom` closure, optimal coordinate permutation, weight-4/weight-2 `(F, G)` parametrization, weight-12 Bézout linear algebra, weight-14 CM-ideal decomposition, `L(f, 1)` & `Ω` bounds, minimal twist & `DupBounds` Bernstein positivity certificates, quadratic-residue sieve.
  - `emit_modularity.py`, `emit_chart.py`, `emit_basepoint.py`, `emit_saturation.py`, `emit_sha_and_bsd.py`: emit the full warning-free Lean module tree for any prime-conductor rank-0 curve, automatically selecting `FastThetaPure` slice splits (`M > 600`) and `PolyTruncPure` chunked checkpoints (`bits > 1024 / 1200`) to stay well under the 8 GB build cap.
  - `stage0_check.py`: exact end-to-end arithmetic verification without emitting Lean files; `stage0_check.py --all` passes all 5 optimal levels in 52s under the 4G cap (`RSS = 1.36 GB`).
  - `generate.py`: CLI driver (`--curve 89b1` or custom `--level N --ainvs ... --chart ... --cm ...`).
  - *Link to `deep/brandt389`*: `emit_modularity.py` isolates the quaternion theta / `TableEigen` stage into `Lattices<N>`, `Theta<N>*`, and `Newform<N>`, so once a uniform Brandt–Eichler theta identity lands in `TauTrack`, only `emit_modularity.py` needs to swap in the uniform constructor.

---

### 6. Module inventory, commits, line counts, and capped builds

Every Lean module was built individually under:
`systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.<Module>`
with **exit code 0**, **0 warnings**, and **0 swap**.

| Group | Commit(s) | Files | Lines | Peak RSS (under 8G cap) / Notes |
|---|---|---:|---:|---|
| `scripts/numerics/prime_level/` | `a978aba`–`308784c` | 9 | 14,773 | Full generator + `stage0_check.py` (4G cap, peak 1.36 GB) |
| `TauTrack/NeumannSetzer/` (`Descent`, `Family`) | `62bd1d0`, `8da9140` | 2 | 1,640 | Symbolic `N = (4k+1)² + 64` family (≤ 6.1 GB) |
| `TauTrack/HeegnerDenom/` (11 new general modules) | `8da9140`–`308784c` | 11 | 8,259 | Weight-12 charts, `FrickeLight`, `CmIdealFourteen`, `FastThetaPure`, `PolyTrunc*` (≤ 6.3 GB) |
| `TauTrack/Level89/` (13 + 15 `_Raw`) | `a978aba` | 28 | 7,372 | `strongBSD_curve89b1`, `strongBSD_curve89b2` (≤ 6.0 GB) |
| `TauTrack/Level113/` (13 + 21 `_Raw`) | `f0ca2d4` | 34 | 10,020 | `strongBSD_curve113a1`, `strongBSD_curve113a2` (≤ 6.3 GB) |
| `TauTrack/Level139/` (15 + 19 `_Raw`) | `e644382` | 34 | 12,402 | `strongBSD_curve139a1` (`Cubic139`, `ShaTwo139`, ≤ 6.4 GB) |
| `TauTrack/Level179/` (15 + 68 `_Raw`) | `6f0e80b` | 83 | 14,890 | `strongBSD_curve179a1` (`FastThetaPure`, `Cubic716`, `ShaTwo179`, ≤ 6.5 GB) |
| `TauTrack/Level233/` (18 + 215 `_Raw`) | `308784c` | 233 | 45,294 | `strongBSD_curve233a1`, `strongBSD_curve233a2` (`FastThetaPure` ≤ 3.46 GB; `PolyTruncPure` `BaseCert233_*_Raw` ≤ 5.27 GB; `EtaCert233` 6.64 GB; `Bezout233` 6.50 GB; `StrongBSD233` 6.04 GB) |
| **Total** | | **434** (425 Lean + 9 script/doc) | **114,650** | **0 pre-existing files modified, 0 warnings** |

### 7. Scope & hygiene verification

- `git diff --name-status origin/deep/2026-12-14-part2 -- 'tau-track/*.lean'`: **425 `A` (added), 0 `M` (modified)** — zero pre-existing files touched anywhere in the repository (only `tasks/open/T017-prime-level-batch.md` → `tasks/claimed/T017-prime-level-batch.md`).
- AST-stripped regex scan across all 425 added Lean files for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `\bnative_decide\b`: **0 matches**.
- `scripts/numerics/prime_level/stage0_check.py --all` under 4G cap (`~/Math/.venv/bin/python -I`): exit `0` (`ALL REQUESTED CURVES PASSED EXACT VERIFICATION`).
- All 34 headline declarations (all 8 `strongBSD_curve*`, 7 `NeumannSetzer` theorems, 19 `HeegnerDenom` general constructors) checked by `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

