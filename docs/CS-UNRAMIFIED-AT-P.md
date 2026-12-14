# Construction sheet: the Kolyvagin classes at the places above `p`

Status: plan, 14 December 2026. Target: `Ш(11a1/ℚ)[p] = 0` for every prime `p`, hence the full Birch–Swinnerton-Dyer formula for 11a1 (`birchSwinnertonDyer_curve11a2_of_sha_split`, `Index11/ShaInert.lean`).

## 1. Where the hypothesis "`p` inert in `K`" is used

`kolyvagin_selmer_eq_span` (`Kolyvagin/Main.lean`) assumes `(h1) : (Ideal.span {(p : 𝓞 K)}).IsPrime`. It is used once, in the local Selmer condition of the classes `κ_n` at a place `w ∣ p`: when `w = (p)` and `p ∤ n`, the place splits completely in the ring class field `K[n]` (`localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert`), so `κ_{n,w}` is the Kummer class of a point of `E(K_w)`.

Nothing else in the argument uses it: the Chebotarev step, the finite–singular comparison at the Kolyvagin primes, the reciprocity sum and the descent to `ℚ` are stated for any odd `p` with surjective `ρ̄_p`.

## 2. The statement that replaces it

Let `w ∣ p`, `p ∤ n`, `L = K[n]_{w'}`, `G = Gal(L/K_w)`. Then `L/K_w` is unramified, `G = ⟨σ⟩` is cyclic, `res_L κ_{n,w}` is the Kummer class of `P_n ∈ E(L)`, and the image of `κ_{n,w}` in `H¹(K_w, E)[p]` lies in `H¹(G, E(L))[p]`.

> **(U)** If `E` has good reduction at `w`, then `H¹(G, E(L))[p] = 0`.

With (U) as a fourth alternative in `IsSelmerAway`, hypothesis (h1) disappears, and for 11a1 one field gives every `p ∉ {2, 5, 11}`: `K = ℚ(√−7)` for `p ≠ 7`, `ℚ(√−2)` for `p = 7`. The non-divisibility of the Heegner points by every `n ≥ 3` is already proved (`Index11/AllPrimes.lean`); `Ш[2] = 0` and the case `p = 5` are in `Index11/ShaInert.lean`.

When `p` splits in `K`, `K_w = ℚ_p` and `L` is an unramified extension of `ℚ_p` with `p` odd; that is the only case needed.

## 3. Proof of (U): objects and steps

Objects: the reduction `E(L) → Ẽ(k_L)`; its kernel `E₁(L)`; the filtration `E_m(L)` (points with `v(x) ≤ −2m`); `G` acting on all of them.

- **U1 (reduction is onto).** `0 → E₁(L) → E(L) → Ẽ(k_L) → 0` is exact (Hensel; the curve is smooth).
- **U2 (the formal part).** `H¹(G, E₁(L)) = 0`. For cyclic `G` this says: if `N(P) = 0` then `P = σQ − Q`. The quotients `E_m/E_{m+1}` are `k_L` with `G` acting through `Gal(k_L/k)` (the uniformiser `p` is fixed by `G`); a trace-zero element of `k_L` is `σx − x` (count: the kernel of the trace and the image of `σ − 1` both have `|k_L|/|k|` elements); successive approximation converges because `E₁(L)` is complete for the filtration.
- **U3 (the special fibre, `p`-part).** `H¹(G, Ẽ(k_L))[p] = 0`. It is enough that `Ẽ(k̄)[p^∞]` is `p`-divisible: the coinvariants of a divisible group with finitely many invariants vanish. Divisibility of `Ẽ(k̄)[p^∞]` by lifting: a point `Q̄ ∈ Ẽ(k_L)` lifts to `Q ∈ E(L)` (U1); `Q = pR` with `R ∈ E(L')`, `L'/L` finite (the same division that defines the Kummer map); reduce `R` over `L'`.
  When the reduction is supersingular `Ẽ(k̄)[p] = 0` and U3 is empty.
- **U4.** The long exact sequence gives `H¹(G, E(L))[p] = 0`.

This avoids Lang's theorem in general (surjectivity of `Frob − 1` on `Ẽ(k̄)`), which would need the surjectivity of a non-constant map of curves.

## 4. The prime `p = 11`

At `w ∣ 11` the reduction is split multiplicative and `Δ = −11⁵`. The analogue of (U):

> **(U′)** `H¹(G, E(L))[11] = 0` for `L/ℚ₁₁` unramified.

Steps: `E⁰(L)` (points with non-singular reduction) maps onto `Ẽ_ns(k_L) ≅ k_L^×` with kernel `E₁(L)`; `H¹(G, k_L^×) = 0` (Hilbert 90) and U2 give `H¹(G, E⁰(L)) = 0`; if `N·E(L) ⊆ E⁰(L)` with `11 ∤ N`, then `N` kills `H¹(G, E(L))`, and its 11-torsion vanishes. The component group has order 5; the missing fact is `5·E(L) ⊆ E⁰(L)`.

Routes to it: (a) the valuation invariant of a point reducing to the node (Tate's normal form for type `I₅`); (b) a pair of homomorphisms `E(L) ⇄ E′(L)` composing to `[5]`, with `E′` = 11a3 (`Δ = −11`, where every point has non-singular reduction because `v(a₆) = 1` at the node).

The other hypotheses at `p = 11`: `ρ̄₁₁` is surjective (`torsionCoeff_surjective_11a1` needs only `p ≠ 2, 5`); condition (h3) concerns places `w ∤ p`, all of good reduction when `p = 11`.

## 5. Order of work

1. U2 and U1 for an unramified extension of `ℚ_p`: the statement is local and independent of the rest.
2. U3, then (U); the new alternative in `IsSelmerAway`; remove (h1) from the chain; `Ш(11a1)[p] = 0` for all `p ≠ 11`.
3. (U′) and `p = 11`.

Section 6 (what the libraries already provide for each step) is filled in from the scan.
