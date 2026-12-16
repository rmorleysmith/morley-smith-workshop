/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RamanujanTau.Basic
import TauTrack.Heegner.Level11Identities

/-!
# Ramanujan's table `τ(1), …, τ(12)`

`Heegner.Level11.dT` lists the first twelve coefficients of `Δ`, certified there through
`E₄³ − E₆² = 1728Δ` (`coeff_dl_le`). This file identifies the list with `ramanujanTau`:
`τ(1), …, τ(12) = 1, −24, 252, −1472, 4830, −6048, −16744, 84480, −113643, −115920, 534612,
−370944`, the values Ramanujan tabulated in 1916.
-/

namespace TauTrack

open ModularForm

/-- **Ramanujan's table**: `τ(n) = dT n` for `n ≤ 12`. -/
theorem ramanujanTau_eq_dT {n : ℕ} (hn : n ≤ 12) : ramanujanTau n = Heegner.Level11.dT n := by
  have h2 := Heegner.Level11.coeff_dl_le n hn
  have hf : (⇑Heegner.Level11.dl : UpperHalfPlane → ℂ) = ModularForm.discriminant :=
    funext Heegner.Level11.dl_apply
  rw [hf, ramanujanTau_spec] at h2
  exact_mod_cast h2

/-- `τ(12) = −370944`. -/
theorem ramanujanTau_twelve : ramanujanTau 12 = -370944 := ramanujanTau_eq_dT (by norm_num)

/-- `τ(11) = 534612`. -/
theorem ramanujanTau_eleven : ramanujanTau 11 = 534612 := ramanujanTau_eq_dT (by norm_num)

end TauTrack
