module

public import TauTrack.S48.MarkmanShape
public import TauTrack.S51.SeedMember
import Mathlib.Tactic

/-!
# The shape of Markman's theorem, with the seed member supplied

S48's `weil_algebraic_of_semiregularTransport` with `P₀ = seedP Z`, the member that `SeedCoordinates.lean`
(`seed_member`) identifies with `X × X̂`. S51 stage 13 (`docs/S51-PROGRESS.md`).
-/

@[expose] public section

namespace TauTrack.S51

open Matrix Complex TauTrack.S47 TauTrack.Siegel

section Seed

variable {k : ℕ}

/-- **The shape of Markman's theorem with the seed member supplied.** S48's
`weil_algebraic_of_semiregularTransport`, with `P₀ = seedP Z` (the member that `seed_member` identifies with
`X × X̂`). Its hypotheses that remain: the family contains `seedP Z` and consists of invertible members, it is
connected, the two Weil classes are algebraic at `seedP Z` (Markman's sheaf), and the transport. -/
theorem weil_algebraic_of_seed (Z : SiegelUpperHalfSpace (Fin k))
    {Fam : Set (Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)} (hFam : ∀ P ∈ Fam, IsUnit P.det)
    (hconn : IsPreconnected Fam) (hZ : seedP Z ∈ Fam)
    {Alg : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → Set (TauTrack.S48.WClass k k)}
    (hseed : TauTrack.S48.weilRe k k ∈ Alg (seedP Z) ∧ TauTrack.S48.weilIm k k ∈ Alg (seedP Z))
    (hRe : TauTrack.S48.SemiregularTransport Fam Alg (TauTrack.S48.weilRe k k))
    (hIm : TauTrack.S48.SemiregularTransport Fam Alg (TauTrack.S48.weilIm k k)) :
    ∀ P ∈ Fam, TauTrack.S48.weilRe k k ∈ Alg P ∧ TauTrack.S48.weilIm k k ∈ Alg P :=
  TauTrack.S48.weil_algebraic_of_semiregularTransport hFam hconn hZ hseed hRe hIm

end Seed

end TauTrack.S51
