/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSystem

/-!
# Lifting residual uniqueness for a fixed family of signed Brandt rows

The kernel modulo p need only have dimension at most one. A supplied
primitive eigenfunction ensures it has dimension exactly one. Each
cross difference vanishes at a pivot coordinate. Division by p then
reduces the precision without losing this exact zero.

These implications require neither eigenvalue separation in
characteristic zero nor a lift of an eigenform to characteristic zero.
-/

open WeierstrassCurve NumberField TauCeti TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

namespace Rows

variable {ι : Type} [Fintype ι] (R : Set (ι → ℤ)) (p : ℕ)

/-- The simultaneous residual eigenspace, with eigenvalues already
subtracted from the given integral rows. -/
def residual (v : ι → ZMod p) : Prop :=
  ∀ r ∈ R, ∑ i, (r i : ZMod p) * v i = 0

/-- One nonzero coordinate determines every residual solution. This
predicate is also true when the residual space is zero. -/
def multiplicityOne : Prop :=
  ∀ f g, residual R p f → residual R p g → ∀ i j, f i * g j = g i * f j

def solves (n : ℕ) (f : ι → ℤ) : Prop :=
  ∀ r ∈ R, (p : ℤ)^n ∣ ∑ i, r i * f i

variable {p R} {n : ℕ} {f g : ι → ℤ}

theorem solves.reduce (hf : solves R p (n+1) f) :
    residual R p (fun i => (f i : ZMod p)) := by
  intro r hr
  have h := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero n)).trans (hf r hr)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simpa only [Int.cast_sum,Int.cast_mul] using h

theorem solves.cross (hf : solves R p n f) (hg : solves R p n g) (i : ι) :
    solves R p n (fun j => f i * g j - g i * f j) := by
  intro r hr
  have h := dvd_sub (dvd_mul_of_dvd_right (hg r hr) (f i))
    (dvd_mul_of_dvd_right (hf r hr) (g i))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib] at h
  convert h using 1
  exact Finset.sum_congr rfl fun j _ => by ring

variable [hp : Fact p.Prime]

/-- Vanishing at the pivot removes the ambiguity at every successive digit. -/
theorem kill_of_pivot (h : multiplicityOne R p) {i : ι}
    (hf : residual R p (fun j => (f j : ZMod p))) (hi : ¬ (p : ℤ) ∣ f i)
    (hg : solves R p n g) (hz : g i = 0) : ∀ j, (p : ℤ)^n ∣ g j := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have pz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h1 (j) : (p : ℤ) ∣ g j := by
      have e := h _ _ hf hg.reduce i j
      rw [hz,Int.cast_zero,zero_mul] at e
      have hn : (f i : ZMod p) ≠ 0 := by
        rwa [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp e).resolve_left hn)
    choose v hv using h1
    have hv0 : v i = 0 := (mul_eq_zero.mp ((hv i).symm.trans hz)).resolve_left pz
    have hs : solves R p n v := by
      intro r hr
      apply (mul_dvd_mul_iff_left pz).mp
      rw [← pow_succ',Finset.mul_sum]
      convert hg r hr using 1
      exact Finset.sum_congr rfl fun j _ => by rw [hv j]; ring
    intro j
    rw [hv j,pow_succ']
    exact mul_dvd_mul_left _ (ih hs hv0 j)

theorem multiple (h : multiplicityOne R p) (hf : solves R p n f)
    (hg : solves R p n g) (hi : ∃ i, ¬ (p : ℤ) ∣ f i)
    (hj : ∃ j, ¬ (p : ℤ) ∣ g j) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ a ∧ ∀ j, (p : ℤ)^n ∣ g j - a * f j := by
  cases n with
  | zero =>
    exact ⟨1,by rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]; exact hp.out.not_dvd_one,by simp⟩
  | succ n =>
    obtain ⟨i,hi⟩ := hi
    have hd := kill_of_pivot h hf.reduce hi (hf.cross hg i) (by ring)
    have hc : IsCoprime (f i) ((p : ℤ)^(n+1)) := by
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
      exact (hp.out.coprime_iff_not_dvd.mpr (by
        rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hi)).symm
    obtain ⟨u,v,hu⟩ := hc
    have eq (j) : (p : ℤ)^(n+1) ∣ g j - u * g i * f j := by
      convert dvd_add (dvd_mul_of_dvd_right (hd j) u)
        (dvd_mul_of_dvd_left (dvd_mul_left ((p : ℤ)^(n+1)) v) (g j)) using 1
      linear_combination -g j * hu
    refine ⟨u * g i,?_,eq⟩
    obtain ⟨j,hj⟩ := hj
    intro ha
    apply hj
    exact (dvd_sub_left (dvd_mul_of_dvd_left ha _)).mp
      ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans (eq j))

omit hp in
theorem multiplicityOne.of_subset {R₀ : Set (ι → ℤ)} (h : multiplicityOne R₀ p)
    (hr : R₀ ⊆ R) : multiplicityOne R p := by
  intro f g hf hg
  exact h _ _ (fun r h => hf r (hr h)) (fun r h => hg r (hr h))

/-- Finitely many rows witness the residual condition. There is no
asserted effective bound on the Hecke indices of those rows. -/
theorem finite_test : multiplicityOne R p ↔
    ∃ S : Finset (ι → ℤ), ↑S ⊆ R ∧ multiplicityOne (↑S : Set (ι → ℤ)) p := by
  refine ⟨fun h => ?_,fun ⟨_,hs,hm⟩ => hm.of_subset hs⟩
  let bad := {v : ι → ZMod p // ¬ residual R p v}
  have fails (v : bad) : ∃ r ∈ R, ∑ i, (r i : ZMod p) * v.1 i ≠ 0 := by
    simpa only [residual,not_forall,exists_prop] using v.2
  choose r hr he using fails
  let S := Finset.univ.image r
  have imp {v} (hv : residual (↑S : Set (ι → ℤ)) p v) : residual R p v := by
    by_contra hn
    let w : bad := ⟨v,hn⟩
    exact he w (hv (r w) (Finset.mem_image_of_mem r (Finset.mem_univ w)))
  refine ⟨S,?_,fun _ _ hf hg => h _ _ (imp hf) (imp hg)⟩
  intro a ha
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
  exact hr v

end Rows

variable {E : WeierstrassCurve ℚ} {N q p k : ℕ} {ε : ℕ → ℤ}
    {K : Type} [Field K] [NumberField K] {s : Finset (Site E N q p k ε)}

namespace Raised

def digits (p q k : ℕ) := k + if p = 3 ∧ q = 3 then 1 else 0

/-- Signed Brandt equations for the fixed support. -/
def selected (s : Finset (Site E N q p k ε)) (l : ℕ) (a : ℤ) : Prop :=
  (l.Prime ∧ ¬ l ∣ level s ∧ a = E.LFunction l) ∨
    ∃ r ∈ s, l = r.val ∧ a = ε r.val

def rows (B : Raised K s) : Set (Fin B.C.h → ℤ) :=
  {r | ∃ l a, selected s l a ∧ ∃ i, ∀ j, r j = B.C.θ.bZ l i j - if i = j then a else 0}

def multiplicityOne (B : Raised K s) : Prop := Rows.multiplicityOne B.rows p

theorem equations (B : Raised K s) {l : ℕ} {a : ℤ} (h : selected s l a) (i : Fin B.C.h) :
    (p : ℤ)^digits p q k ∣ (∑ j, B.C.θ.bZ l i j * B.F j) - a * B.F i := by
  rcases h with ⟨hp,hn,rfl⟩ | ⟨r,hr,rfl,rfl⟩
  · exact B.eigen _ hp hn _
  · exact B.signs _ hr _

theorem solves (B : Raised K s) : Rows.solves B.rows p (digits p q k) B.F := by
  rintro r ⟨l,a,h,i,he⟩
  simp only [he,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib]
  simpa using B.equations h i

/-- Relabel the ideal classes and reindex the CM orbit. Only the selected
Hecke operators have to agree under the relabelling. -/
structure Alignment (B D : Raised K s) where
  e : Fin B.C.h ≃ Fin D.C.h
  hecke : ∀ l a, selected s l a → ∀ i j, B.C.θ.bZ l i j = D.C.θ.bZ l (e i) (e j)
  σ : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K)
  orbit : ∀ A, e (B.orbit.ord A) = D.orbit.ord (σ A)

variable {B D : Raised K s}

theorem Alignment.solves (t : Alignment B D) :
    Rows.solves B.rows p (digits p q k) (D.F ∘ t.e) := by
  rintro r ⟨l,a,h,i,he⟩
  have ht := D.equations h (t.e i)
  rw [← Equiv.sum_comp t.e] at ht
  simpa [he,sub_mul,ite_mul,Finset.sum_sub_distrib,t.hecke l a h] using ht

variable [hp : Fact p.Prime]

/-- Every coefficient, including signs at the added primes, uses one
common multiplier at the full raised precision. -/
theorem coefficients_unique (h : B.multiplicityOne) (t : Alignment B D) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ a ∧
      ∀ i, (p : ℤ)^digits p q k ∣ D.F (t.e i) - a * B.F i := by
  refine Rows.multiple h B.solves t.solves B.primitive ?_
  obtain ⟨j,hj⟩ := D.primitive
  exact ⟨t.e.symm j,by simpa using hj⟩

/-- Exactly one extra digit at p = q = 3. Away from this intersection
the quadratic unit index is prime to the coefficient prime. -/
theorem cancel_index {z : ℤ} :
    (p : ℤ)^digits p q k ∣ GrossIntegral.unitIndex q * z ↔ (p : ℤ)^k ∣ z := by
  by_cases hq : q = 3
  · subst q
    by_cases h3 : p = 3
    · subst p
      simp only [digits, GrossIntegral.unitIndex, and_self, ↓reduceIte]
      rw [Nat.cast_ofNat,pow_succ',mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)]
    have hc : IsCoprime ((p : ℤ)^k) 3 := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hp.out.coprime_iff_not_dvd.mpr
        (fun hd => h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hd))
    simp only [digits,h3,false_and,GrossIntegral.unitIndex,↓reduceIte,add_zero]
    exact ⟨hc.dvd_of_dvd_mul_left,fun hz => dvd_mul_of_dvd_right hz _⟩
  simp [digits,hq,GrossIntegral.unitIndex]

theorem scalar_multiple (h : B.multiplicityOne) (t : Alignment B D) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ a ∧ (p : ℤ)^k ∣ D.scalar - a * B.scalar := by
  obtain ⟨a,ha,hf⟩ := coefficients_unique h t
  refine ⟨a,ha,cancel_index (q := q) |>.mp ?_⟩
  rw [mul_sub,mul_left_comm _ a,← D.period_eq,← B.period_eq,period,period,
    ← Equiv.sum_comp t.σ,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro A _
  rw [← t.orbit]
  exact hf _

theorem scalar_unique (h : B.multiplicityOne) (t : Alignment B D) :
    ∃ u : ZMod (p^k), IsUnit u ∧ (D.scalar : ZMod (p^k)) = u • (B.scalar : ZMod (p^k)) := by
  obtain ⟨a,ha,hd⟩ := scalar_multiple h t
  have hc : IsCoprime a ((p^k : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp.out.coprime_iff_not_dvd.mpr (by
      rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at ha)).symm.pow_right k
  refine ⟨a,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := hc
    have e := congrArg (Int.cast : ℤ → ZMod (p^k)) hxy
    push_cast at e
    rw [← Nat.cast_pow,ZMod.natCast_self,mul_zero,add_zero] at e
    exact ⟨⟨a,x,by rw [mul_comm]; exact e,e⟩,rfl⟩
  · rw [smul_eq_mul,← Int.cast_mul,← sub_eq_zero,← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact hd

theorem depth_unique (h : B.multiplicityOne) (t : Alignment B D) :
    divExp p k (D.scalar : ZMod (p^k)) = divExp p k (B.scalar : ZMod (p^k)) := by
  obtain ⟨u,hu,he⟩ := scalar_unique h t
  rw [he,divExp,divExp,ordExp_smul_eq_of_isUnit hu]

theorem unit_iff (h : B.multiplicityOne) (t : Alignment B D) :
    IsUnit (D.scalar : ZMod (p^k)) ↔ IsUnit (B.scalar : ZMod (p^k)) := by
  rw [Bipartite.unit_iff, Bipartite.unit_iff, depth_unique h t]

end Raised
end TauTrack.Corners.InertTwists.Definite
