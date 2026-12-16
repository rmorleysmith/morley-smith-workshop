import TauTrack.TernarySplit.Quat389Orders
import TauTrack.TernarySplit.Quat389Lemmas

/-!
# Level 389: the left and right orders of the lattices `I_i⁻¹ I_j`

For a lattice `latt b = Ī_i I_j / nrd(I_i)` (the lattices of `Quat389Pair*`, `Level389AllPair*`):

* `leftOrder_pair389`: **`{x : x L ⊆ L} = O_i`**;
* `rightOrder_pair389`: **`{x : L x ⊆ L} = O_j`**;

from the certificates of `Quat389Orders.lean` for `I_i` and `I_j` alone (`QuatZ.mul_mem_prodLatt`,
`QuatZ.mem_of_mul_prodLatt_le` and their right-hand versions). The conjugate lattices are
handled by `QuatZ.leftOrder_star`, `QuatZ.rightOrder_star`. `unitOrder389_eq` identifies
`Ī_i I_i / nrd(I_i)` with `O_i`.
-/

open Quaternion

namespace TauTrack.TernarySplit.Quat389

open TauTrack.TernarySplit.QuatZ

/-- `s_i = 1/nrd(I_i)`. -/
def sI389 (i : Fin 33) : ℚ := ((1 : ℤ) : ℚ) / ((nI389 i : ℕ) : ℤ)

theorem star_mem_ordB389 (i : Fin 33) {x : B389} (hx : x ∈ latt (ordB389 i)) :
    star x ∈ latt (ordB389 i) :=
  star_mem_latt (ordB389_zero i) (two_re_ordB389 i) hx

theorem ideal_mul_order_mem389 (i : Fin 33) {y x : B389} (hy : y ∈ ideal389 i)
    (hx : x ∈ latt (ordB389 i)) : y * x ∈ ideal389 i :=
  mul_mem_of_basis (ideal_mul_order389 i) hy hx

theorem order_mul_ideal_mem389 (i : Fin 33) {o y : B389} (ho : o ∈ latt (ordB389 0))
    (hy : y ∈ ideal389 i) : o * y ∈ ideal389 i :=
  mul_mem_of_basis (order_mul_ideal389 i) ho hy

theorem star_ideal_mul_mem389 (i : Fin 33) {y y' : B389} (hy : y ∈ ideal389 i)
    (hy' : y' ∈ ideal389 i) : sI389 i • (star y * y') ∈ latt (ordB389 i) :=
  smul_star_mul_mem (star_ideal_mul389 i) hy hy'

theorem ideal_mul_star_mem389 (i : Fin 33) {y y' : B389} (hy : y ∈ ideal389 i)
    (hy' : y' ∈ ideal389 i) : sI389 i • (y * star y') ∈ latt (ordB389 0) :=
  smul_mul_star_mem (ideal_mul_star389 i) hy hy'

theorem one_mem_star_ideal389 (i : Fin 33) :
    (1 : B389) ∈ prodLatt (sI389 i) (ideal389 i) (ideal389 i) :=
  one_mem_prodLatt (one_star_ideal389 i)

theorem one_mem_ideal_star389 (i : Fin 33) :
    (1 : B389) ∈ prodLattR (sI389 i) (ideal389 i) (ideal389 i) :=
  one_mem_prodLattR (one_ideal_star389 i)

/-- **The left order of `Ī_i I_j / nrd(I_i)` is `O_i`.** -/
theorem leftOrder_pair389 (i j : Fin 33) {b : Fin 4 → B389}
    (hb : latt b = prodLatt (sI389 i) (ideal389 i) (ideal389 j)) :
    {x | ∀ y ∈ latt b, x * y ∈ latt b} = (order389 i : Set B389) := by
  rw [hb, coe_order389]
  ext x
  constructor
  · intro hx
    exact mem_of_mul_prodLatt_le (O₀ := latt (ordB389 0)) (fun y hy y' hy' ↦
      star_ideal_mul_mem389 i hy hy') (one_mem_star_ideal389 i)
      (fun w hw w' hw' ↦ ideal_mul_star_mem389 j hw hw') (one_mem_ideal_star389 j)
      (fun o ho y hy ↦ order_mul_ideal_mem389 i ho hy) hx
  · intro hx z hz
    exact mul_mem_prodLatt (fun y hy x hx ↦ ideal_mul_order_mem389 i hy hx)
      (fun x hx ↦ star_mem_ordB389 i hx) hx hz

/-- **The right order of `Ī_i I_j / nrd(I_i)` is `O_j`.** -/
theorem rightOrder_pair389 (i j : Fin 33) {b : Fin 4 → B389}
    (hb : latt b = prodLatt (sI389 i) (ideal389 i) (ideal389 j)) :
    {x | ∀ y ∈ latt b, y * x ∈ latt b} = (order389 j : Set B389) := by
  rw [hb, coe_order389]
  ext x
  constructor
  · intro hx
    exact mem_of_prodLatt_mul_le (O₀ := latt (ordB389 0)) (fun w hw w' hw' ↦
      star_ideal_mul_mem389 j hw hw') (one_mem_star_ideal389 j)
      (fun y hy y' hy' ↦ ideal_mul_star_mem389 i hy hy') (one_mem_ideal_star389 i)
      (fun o ho w hw ↦ order_mul_ideal_mem389 j ho hw) hx
  · intro hx z hz
    exact prodLatt_mul_mem (fun y hy x hx ↦ ideal_mul_order_mem389 j hy hx) hx hz

/-- **`Ī_i I_i / nrd(I_i) = O_i`.** -/
theorem unitOrder389_eq (i : Fin 33) :
    prodLatt (sI389 i) (ideal389 i) (ideal389 i) = latt (ordB389 i) :=
  prodLatt_self_eq (fun _ hy _ hy' ↦ star_ideal_mul_mem389 i hy hy') (one_mem_star_ideal389 i)
    (fun _ hy _ hx ↦ ideal_mul_order_mem389 i hy hx)

end TauTrack.TernarySplit.Quat389
