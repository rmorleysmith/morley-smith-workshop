/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TwoCoordinates

/-!
# The first two coordinates of a finite abelian p-group
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension


open TauCeti.AddCommGroup
variable {p m : ℕ} [hp : Fact p.Prime]

/-- Place a shorter cyclic factor inside the working modulus.
The construction follows KolyvaginDeep.Structure's interlacing proof. -/
private theorem cyclic_pad {d : ℕ} (hd : d ∣ p^(m+1)) :
    ∃ f : ZMod d →+ ZMod (p^(m+1)), Function.Injective f := by
  obtain ⟨a,ha⟩ := hd
  have pos : 0 < d*a := ha ▸ pow_pos hp.out.pos _
  have pa : 0 < a := Nat.pos_of_mul_pos_left pos
  have : NeZero d := ⟨(Nat.pos_of_mul_pos_right pos).ne'⟩
  let f : ZMod d →+ ZMod (p^(m+1)) :=
    { toFun := fun z => ((z.val * a : ℕ) : ZMod (p^(m+1)))
      map_zero' := by simp
      map_add' := fun x y => by
        rw [← Nat.cast_add, ← add_mul]
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        have hmod : (x+y).val ≡ x.val+y.val [MOD d] := by
          rw [Nat.ModEq,ZMod.val_add]; exact Nat.mod_mod _ _
        rw [ha,Nat.ModEq,Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,hmod] }
  refine ⟨f,(injective_iff_map_eq_zero _).mpr fun z hz => ?_⟩
  have dv : p^(m+1) ∣ z.val*a := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [ha] at dv
  have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.mul_dvd_mul_iff_right pa).mp dv) z.val_lt
  exact ZMod.val_injective d (by simpa using h0)

/-- Two homomorphisms with common kernel killed by the third invariant
factor. Missing coordinates are filled by the zero homomorphism. -/
theorem leading_coordinates {V : Type*} [AddCommGroup V] [Finite V]
    (kill : ∀ v : V, p^(m+1) • v = 0) :
    ∃ f g : V →+ ZMod (p^(m+1)), ∀ v, f v = 0 → g v = 0 →
      p^(invFactorExp p V 2) • v = 0 := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors V
  let l := invariantFactors V
  have get (k : ℕ) : ∃ f : V →+ ZMod (p^(m+1)), ∀ v, f v = 0 →
      ∀ i : Fin l.length, l.length-1-i.val = k → e v i = 0 := by
    by_cases lt : k < l.length
    · let i : Fin l.length := ⟨l.length-1-k,by omega⟩
      obtain ⟨eq,_,le⟩ := mem_invariantFactors_eq_pow kill (List.getElem_mem i.isLt)
      obtain ⟨a,ia⟩ := cyclic_pad (d := l[i.val]) (p := p) (m := m)
        (eq.symm ▸ Nat.pow_dvd_pow p le)
      let r : V →+ ZMod l[i.val] :=
        { toFun := fun v => e v i
          map_zero' := by simp
          map_add' := fun v w => by simp }
      refine ⟨a.comp r,fun v hv j hj => ?_⟩
      have ji : j = i := Fin.ext (by dsimp [i]; omega)
      rw [ji]
      exact ia (hv.trans (map_zero a).symm)
    exact ⟨0,fun _ _ _ _ => by omega⟩
  obtain ⟨f,hf⟩ := get 0
  obtain ⟨g,hg⟩ := get 1
  refine ⟨f,g,fun v fv gv => e.injective ?_⟩
  rw [map_nsmul,map_zero]
  funext i
  rw [Pi.smul_apply,Pi.zero_apply]
  by_cases h0 : l.length-1-i.val = 0
  · rw [hf _ fv i h0,smul_zero]
  by_cases h1 : l.length-1-i.val = 1
  · rw [hg _ gv i h1,smul_zero]
  have hi : l.length-1-i.val < l.length := by omega
  have le := invFactorExp_antitone kill (show 2 ≤ l.length-1-i.val by omega)
  rw [invFactorExp_of_lt hi,List.getElem_reverse] at le
  have eq : (invariantFactors V).length - 1 - (l.length-1-i.val) = i.val := by
    change l.length - 1 - _ = _
    omega
  simp only [eq] at le
  rw [nsmul_eq_mul]
  suffices z : ((p^invFactorExp p V 2 : ℕ) : ZMod l[i.val]) = 0 by rw [z,zero_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact (mem_invariantFactors_eq_pow kill (List.getElem_mem i.isLt)).1.symm ▸ Nat.pow_dvd_pow p le

end TauTrack.Corners.InertTwists
