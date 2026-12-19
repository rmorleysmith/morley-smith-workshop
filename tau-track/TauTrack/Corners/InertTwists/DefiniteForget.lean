/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteRelax

/-!
# How much of a local law survives after forgetting the maps?

The old comparison and seed are convenient intermediate consequences.
With their maps existentially quantified they carry exactly the weak
information below. For the arithmetic input use DefiniteFirstLaw.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite
open Bipartite
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ}
    {N q p : ℕ} [hp : Fact p.Prime] {ε : ℕ → ℤ}

local notation "G" => Global K E (p^1)
local notation "F" => ZMod p
local notation "V" => TauCeti.GlobalNumberFields.Place K
local notation "H" => kummer K E (p^1)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

private theorem dual_one {X : Type*} [AddCommGroup X] [Module (ZMod (p^1)) X]
    {a : X} (h : a ≠ 0) : ∃ f : Module.Dual (ZMod (p^1)) X, f a = 1 := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  exact Module.Projective.exists_dual_eq_one _ h

private theorem quotient_pair {X : Type} [AddCommGroup X] [Module (ZMod (p^1)) X]
    (S : AddSubgroup X) (a b : X) (h : a = 0 → b ∈ S) :
    ∃ (T : Type) (_ : AddCommGroup T) (π f : X →+ T), π.ker = S ∧ π b = f a := by
  let π := QuotientAddGroup.mk' S
  by_cases ha : a = 0
  · refine ⟨X ⧸ S,inferInstance,π,0,QuotientAddGroup.ker_mk' _,?_⟩
    change π b = 0
    rw [← AddMonoidHom.mem_ker,show π.ker = S from QuotientAddGroup.ker_mk' _]
    exact h ha
  obtain ⟨f,hf⟩ := dual_one (p := p) ha
  refine ⟨X ⧸ S,inferInstance,π,π.comp (f.smulRight b).toAddMonoidHom,
    QuotientAddGroup.ker_mk' _,?_⟩
  change π b = π (f a • b)
  rw [hf,one_smul]

theorem comparison_iff (v : V) (a b : G) :
    Nonempty (Comparison v a b) ↔ (a = 0 → b ∈ H v) := by
  refine ⟨fun ⟨C⟩ => C.closed,fun h => ?_⟩
  obtain ⟨T,inst,π,f,hπ,hf⟩ := @quotient_pair p hp G inferInstance inferInstance (H v) a b h
  exact ⟨⟨T,π,f,hπ,hf⟩⟩

theorem seed_iff (x u v : V) {z : F} (hz : IsUnit z) :
    Nonempty (Seed E x u v z) ↔ ∃ d : G, Relaxed x d := by
  refine ⟨fun ⟨S⟩ => S.relaxed hz,?_⟩
  rintro ⟨d,hd,h⟩
  obtain ⟨f,hf⟩ := dual_one (p := p) hd
  let π := ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)
  obtain ⟨u',rfl⟩ := hz
  have edge (w : V) : Comparison w d d :=
    Classical.choice ((comparison_iff w d d).mpr (fun e => (hd e).elim))
  exact ⟨⟨d,d,d,d,h,(fun w hw _ => h w hw),(fun w hw _ => h w hw),
    (fun w hw _ _ => h w hw),edge u,edge v,edge u,edge v,
    π.toAddMonoidHom.comp f.toAddMonoidHom,u'⁻¹,by
      change π (f d) = _ * u'.val
      rw [hf,map_one]
      exact (Units.inv_mul _).symm⟩⟩

variable [IsGalois ℚ K]

def Square.reunit {x y : V} {t : Site E N q p 1 ε} {L : Lines K t}
    {d : G} {b l m z z' : F} (S : Square x y L d b l m z)
    (hz : IsUnit z) (hw : IsUnit z') : Square x y L d b l m z' :=
  { S with
    top_eq := by
      obtain ⟨u,hu⟩ := S.top_eq
      obtain ⟨w,rfl⟩ := hw
      refine ⟨u * hz.unit * w⁻¹,?_⟩
      rw [hu,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]
      rfl }

theorem Responds.reunit {x y : V} {b l m z z' : F} (h : Responds E N q x y b l m z)
    (hz : IsUnit z) (hw : IsUnit z') : Responds E N q x y b l m z' := by
  intro d hd
  obtain ⟨B,hB⟩ := h d hd
  refine ⟨B,?_⟩
  intro sign t L ht hd'
  obtain ⟨a,b',⟨S⟩⟩ := hB L ht hd'
  exact ⟨a,b',⟨S.reunit hz hw⟩⟩

end TauTrack.Corners.InertTwists.Definite
