/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteLocal

/-!
# A single choice of signed sites for countably many requests

Allocate a strictly increasing sequence of detecting primes. Copy the sign
and both integral eigenlines to the resulting sparse site family, omitting
all unused primes. Each requested class has arbitrarily late witnesses.
-/

open WeierstrassCurve TauCeti TauCeti.ContCohomology
open NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

set_option maxHeartbeats 600000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p k N q : ℕ} [hp : Fact p.Prime] {ε ε' : ℕ → ℤ}
    {E : WeierstrassCurve ℚ}

omit [Fact p.Prime] in
theorem copy_eligible (l : Site E N q p k ε) (hs : ε' l.val = ε l.val) :
    Eligible E N q p k ε' l.val := by
  unfold Eligible
  rw [hs]
  exact l.property

abbrev copy_lines {l : Site E N q p k ε} (D : Lines K l) (hs : ε' l.val = ε l.val) :
    Lines K (⟨l.val,copy_eligible l hs⟩ : Site E N q p k ε') where
  toAbove := D.toAbove
  π := D.π
  basis := D.basis
  frobenius := fun a b => by dsimp; rw [hs]; exact D.frobenius a b
  projects := D.projects

theorem detect_sequence [IsTotallyComplex K] {C : WeierstrassCurve ℤ} [(C⁄ℚ).IsElliptic]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ))
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hρ : RhoBarSurjective (C⁄ℚ) p)
    (hN : N ≠ 0) (hq : q ≠ 0) (hΔ : C.Δ ≠ 0)
    (x : ℕ → Global K (C⁄ℚ) (p^k)) :
    ∃ (ε : ℕ → ℤ) (L : ∀ l : Site (C⁄ℚ) N q p k ε, Lines K l),
      ∀ n bound : ℕ, ∃ l, bound < l.val ∧
        ordExp p (projection (L l) (x n)) = ordExp p (x n) := by
  let y := fun n => x (Nat.unpair n).1
  choose s a A ha _ he using fun (n b : ℕ) =>
    detect_fresh hK hd hp2 hk hρ hN hq hΔ (y n) (fun _ => 0) b
  let t : ℕ → ℕ := Nat.rec 0 (fun n b => (a n b).val)
  let r := fun n => (a n (t n)).val
  have hm : StrictMono r := strictMono_nat_of_lt_succ (fun n => ha (n+1) (t (n+1)))
  let ε : ℕ → ℤ := Function.extend r (fun n => s n (t n) (r n)) (fun _ => 0)
  have hs (n : ℕ) : ε (r n) = s n (t n) (r n) := hm.injective.extend_apply _ _ _
  let site := fun n => (⟨r n,copy_eligible (a n (t n)) (hs n)⟩ : Site (C⁄ℚ) N q p k ε)
  have sur : Function.Surjective site := by
    intro l
    by_cases hz : ∃ n, r n = l.val
    · obtain ⟨n,hn⟩ := hz
      exact ⟨n,Subtype.ext hn⟩
    · have hzero : ε l.val = 0 := by simp [ε,hz]
      have h := l.property.2.2.2.2.1
      rw [hzero] at h
      norm_num at h
  have inj : Function.Injective site := fun _ _ h => hm.injective (congrArg Subtype.val h)
  let e := Equiv.ofBijective site ⟨inj,sur⟩
  have lift (l : Site (C⁄ℚ) N q p k ε) :
      ∃ D : Lines K l, ordExp p (projection D (y (e.symm l))) = ordExp p (y (e.symm l)) := by
    obtain ⟨n,rfl⟩ := e.surjective l
    rw [e.symm_apply_apply]
    exact ⟨copy_lines (A n (t n)) (hs n),he n (t n)⟩
  choose L hL using lift
  refine ⟨ε,L,fun n b => ?_⟩
  let m := Nat.pair n (b+1)
  have hy : y m = x n := by simp [y,m]
  have hb : b < r m := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair n _))
    (hm.id_le m)
  refine ⟨e m,hb,?_⟩
  have h := hL (e m)
  rwa [e.symm_apply_apply,hy] at h

end TauTrack.Corners.InertTwists.Definite
