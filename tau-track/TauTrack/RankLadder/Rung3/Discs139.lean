/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung3.Ball

/-!
# Discs for the `−139` distinctness certificate

Centres and radii in units of `2⁻¹⁰⁰` (`Ball.GB`), written by
`scripts/numerics/rank_ladder/gen_distinct139.py`: `π`, `√139`, and at the three Heegner points
`τ₀ = (−3 + √−139)/74`, `τ₁ = (71 + √−139)/370`, `τ₂ = (−151 + √−139)/370` the values `q = e^{2πiτ}`,
`f_a(τ)`, `f_b(τ)`. The membership proofs are in `Distinct139`; this file holds only the numbers.
-/

namespace TauTrack.RankLadder.Rung3.Discs139

open TauTrack.RankLadder.Rung3.Ball

/-- A disc for `π`. -/
def Bpi : GB := ⟨3982441812995697363691338480552, 0, 6338253003⟩

/-- A disc for `√139`. -/
def Bsqrt : GB := ⟨14945380160838989120087689629294, 0, 1⟩

/-- A disc for `q(τ0)`. -/
def Bq0 : GB := ⟨450821711886885272673116668766, -117384843981535982812254322255, 2497955341⟩

/-- A disc for `f_a(τ0)`. -/
def Ba0 : GB := ⟨35290319162040891867274543745, 138688908909937618512949771075, 4560039488⟩

/-- A disc for `f_b(τ0)`. -/
def Bb0 : GB := ⟨472411790399199683810268856320, -120208335260068784441612864184, 3127356852⟩

/-- A disc for `q(τ1)`. -/
def Bq1 : GB := ⟨370488075190261178688536708187, 969251915744800566981094815228, 4260429157⟩

/-- A disc for `f_a(τ1)`. -/
def Ba1 : GB := ⟨4922690592010390293723583388917, -1524005382610370095779298486227, 81577478197369214359349⟩

/-- A disc for `f_b(τ1)`. -/
def Bb1 : GB := ⟨664779467940564561135138626116, 2347199517628943797028389134863, 81577478197282140702385⟩

/-- A disc for `q(τ2)`. -/
def Bq2 : GB := ⟨-869443130873205136015674183519, -566373844920957913408963273540, 19705732856⟩

/-- A disc for `f_a(τ2)`. -/
def Ba2 : GB := ⟨-5052407620160127270335032377069, 1014224980231693629644728189083, 81577478197837547895555⟩

/-- A disc for `f_b(τ2)`. -/
def Bb2 : GB := ⟨-537953474954402898286699306467, -2379471238607655061421365712634, 81577478197467985868552⟩

end TauTrack.RankLadder.Rung3.Discs139
