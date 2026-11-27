module

public import TauTrack.S48.MarkmanShape
public import TauTrack.S51.SeedMember
import Mathlib.Tactic

/-!
# The shape of Markman's theorem, with the seed member supplied

S48's `weil_algebraic_of_semiregularTransport` with `P₀ = seedP Z`, the member that `SeedCoordinates.lean`
(`seed_member`) identifies with `X × X̂`. This is a specialisation and nothing more: no property of `seedP Z` is used,
and the theorem holds verbatim for any `P₀`. The content of stage 13 is the identification in `SeedCoordinates.lean`.

`hseed` (the Weil classes are algebraic at `seedP Z`) is the conclusion at the seed, kept as a hypothesis because
`Alg` is abstract. At `X × X̂` it holds because the Weil classes are polynomials in divisor classes: S48's `weil_mem`
puts `weilClassRe/Im` (`WeilHodge.lean`) in `ℝ[A, B, π]`, with `A`, `B`, `π` divisor classes (`[hand]`). That these
are MarkmanShape's `weilRe/weilIm` under the `K`-coordinates `Φ` is `[script]` (S48 stage 6(a)), not Lean: the two
files declare `weilRe` with the same name and cannot be imported together. S51 stage 13 (`docs/S51-PROGRESS.md`).
-/

@[expose] public section

namespace TauTrack.S51

open Matrix Complex TauTrack.S47 TauTrack.Siegel

section Seed

variable {k : ℕ}

/-- **The shape of Markman's theorem with the seed member supplied.** S48's
`weil_algebraic_of_semiregularTransport`, with `P₀ = seedP Z` (the member that `seed_member` identifies with
`X × X̂`). Its hypotheses that remain: the family contains `seedP Z`, consists of invertible members polarised by
one `K`-rational `H`, and is connected; the two Weil classes are algebraic at `seedP Z` (polynomials in divisor classes there); and the
transport (Markman's semiregular sheaf, with Buchweitz–Flenner, supplies the transport, not the seed). -/
theorem weil_algebraic_of_seed (Z : SiegelUpperHalfSpace (Fin k))
    {Fam : Set (Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)} (hFam : ∀ P ∈ Fam, IsUnit P.det)
    (hconn : IsPreconnected Fam) (hZ : seedP Z ∈ Fam) {d : ℝ} {H : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ}
    (hH : TauTrack.S48.IsKRational d H) (hpol : ∀ P ∈ Fam, TauTrack.S48.IsPolarisedBy H P)
    {Alg : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → Set (TauTrack.S48.WClass k k)}
    (hseed : TauTrack.S48.weilRe k k ∈ Alg (seedP Z) ∧ TauTrack.S48.weilIm k k ∈ Alg (seedP Z))
    (hRe : TauTrack.S48.SemiregularTransport d H Fam Alg (TauTrack.S48.weilRe k k))
    (hIm : TauTrack.S48.SemiregularTransport d H Fam Alg (TauTrack.S48.weilIm k k)) :
    ∀ P ∈ Fam, TauTrack.S48.weilRe k k ∈ Alg P ∧ TauTrack.S48.weilIm k k ∈ Alg P :=
  TauTrack.S48.weil_algebraic_of_semiregularTransport hFam hconn hH hpol hZ hseed hRe hIm

end Seed

end TauTrack.S51
