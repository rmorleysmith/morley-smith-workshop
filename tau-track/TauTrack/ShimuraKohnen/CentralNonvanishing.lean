module

public import TauTrack.ShimuraKohnen.PeterssonNorms
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import all TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.PeterssonNorms
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.ShimuraKohnen.TwistCentral
import all TauTrack.Siegel.PlusSpaceLevelFour
import Aesop.Search.Queue
import TauCeti.Analysis.Contour.PolarPart.Decomposition

/-!
# `L(ΔE₆ ⊗ χ₋₄, 9) ≠ 0`: exact coefficients to `q⁷⁵` and an explicit tail

Item 1 of round 11 of Kohnen–Zagier at `D = −4`, `λ = 9`: the central value on the right of
`KohnenZagierMinusFour` is a positive real number.

* **The coefficients.** `E₄`, `E₆` to `q⁷⁵` as literal integer lists `LA`, `LB`, checked against
  `1 + 240σ₃`, `1 − 504σ₅` (`LA_eq`, `LB_eq`); then `E₄³ − E₆² = 1728·Σ τ(n)qⁿ` and
  `ΔE₆ = Σ τ₁₈(n)qⁿ` by exact list convolution (`LA3_sub_LB2`, `convL_LT_LB`), all by
  `decide +kernel`. **`dE6_eq_LD`**: the coefficient `dE6 m` of the corpus's `ΔE₆` is the list
  entry `τ₁₈(m)` for `m ≤ 75`; on the way, `LT` is Ramanujan's `τ(n)` for `n ≤ 75`.
* **`norm_dE6_le`**: `|τ₁₈(n)| ≤ 4106088·(n + 1)²¹`, from `σ_k(n) ≤ n^{k+1}` and a convolution
  lemma (`abs_coeff_mul_le`); crude, and enough against exponential decay.
* **`Gint_eight`**: `G₈(y) = ∫₁^∞ t⁸e^{−yt} dt = e^{−y}·p₈(y)`, `p₈` the explicit
  polynomial in `1/y` (`8!/y⁹ + …`), by a primitive and `integral_Ioi_of_hasDerivAt_of_nonneg`;
  `e^{−π/2} ∈ [1/5, 21/100]`.
* **`L_deltaE6_chiNeg4_nine_pos`**: in `L_deltaE6_chiNeg4_nine`
  (`L = 2(π/2)⁹/8! · Σ χ₋₄(j)τ₁₈(j)G₈(πj/2)`) every term is real; the `j = 1` term is at least
  `666`, the terms `3 ≤ j ≤ 75` total at most `413` in absolute value (`finBoundQ`, exact `ℚ`
  arithmetic by `decide +kernel`), and the tail `j ≥ 76` at most `1` (ratio `≤ 1/2`). The sum is
  `590.89…` and `L(ΔE₆ ⊗ χ₋₄, 9) = 1.7064561493…` (`shk_kz_constant.py`).
  **`L_deltaE6_chiNeg4_nine_ne_zero`** follows.

No bound of Hecke or Deligne type is needed: the first term dominates the absolute sum of the
rest. Absence check (8 Dec 2026): Octo over Mathlib, Tau Ceti and the local library found no
table of `τ(n)`; `git grep` for `4830`, `−16744`, `534612` (`τ(5)`, `τ(7)`, `τ(11)`) over
formal-workshop `*.lean` and morley-smith-formal `origin/main` found none; the corpus had
`τ(1..3)` (`Hub/RamanujanEuler`) and `ramanujanTau_le_sigma` (S47).

**Links reached.** The twisted central-value series of round 10 (Mellin of `ΔE₆ ⊗ χ₋₄` against
the incomplete gamma `G₈`), made effective by the corpus's exact-arithmetic tail technique
(`BSDLadder/Rank37Derivative`, `finBoundQ`), reaches the classical non-vanishing of the
central twisted value, which Kohnen–Zagier's formula needs for `c(4) ≠ 0`.

Sources: Ramanujan, *Trans. Camb. Phil. Soc.* 22 (1916) (the `τ` table); Serre, *A Course in
Arithmetic*, VII.4 (`E₄`, `E₆`, `Δ`); Dokchitser, *Exp. Math.* 13 (2004) (the smoothed series)
`[memory]`. No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm PowerSeries
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.ShimuraKohnen

/-! ## The coefficients of `ΔE₆` to `q⁷⁵`, by exact convolution -/

section Coefficients

/-- Truncated convolution of two coefficient lists (the length of the first). -/
def convL (a b : List ℤ) : List ℤ :=
  (List.range a.length).map fun n ↦
    ((List.range (n + 1)).map fun i ↦ a.getD i 0 * b.getD (n - i) 0).sum

/-- `E₄ = 1 + 240 Σ σ₃(n) qⁿ` to `q⁷⁵`. -/
def LA : List ℤ :=
  [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560, 527520,
    743040, 846720, 1123440, 1179360, 1635120, 1646400, 2207520, 2311680, 2877120, 2920320, 3931200,
    3780240, 4747680, 4905600, 6026880, 5853600, 7620480, 7150080, 8987760, 8951040, 10614240,
    10402560, 13262640, 12156960, 14817600, 14770560, 17690400, 16541280, 20805120, 19081920,
    23336640, 22891680, 26282880, 24917760, 31456320, 28318320, 34022160, 33022080, 38508960,
    35730720, 44150400, 40279680, 48297600, 46099200, 52682400, 49291200, 61810560, 54475680,
    64350720, 62497920, 71902320, 66467520, 80559360, 72183360, 86093280, 81768960, 93623040,
    85898880, 106282800, 93364320, 109412640, 105846720]

/-- `E₆ = 1 − 504 Σ σ₅(n) qⁿ` to `q⁷⁵`. -/
def LB : List ℤ :=
  [1, -504, -16632, -122976, -532728, -1575504, -4058208, -8471232, -17047800, -29883672, -51991632,
    -81170208, -129985632, -187132176, -279550656, -384422976, -545530104, -715608432, -986161176,
    -1247954400, -1665307728, -2066980608, -2678616864, -3243917376, -4159663200, -4923450504,
    -6175361808, -7261732800, -8954092224, -10337619600, -12685958208, -14429092608, -17456963832,
    -19805530752, -23615078256, -26481071232, -31587041304, -34949354832, -41182495200,
    -45660250944, -53291422800, -58391525808, -68210360064, -74092255776, -85796909856,
    -93416358672, -107049273408, -115589884032, -133109345376, -142375996728, -162473866632,
    -174608457408, -197798710032, -210770528976, -239637182400, -253738070208, -286539422400,
    -304500873600, -341141446800, -360321847200, -406335085632, -425676536208, -476160056064,
    -502284758976, -558622843128, -584975182176, -653582514816, -680463054432, -756398112624,
    -791515839744, -873875350656, -909331593408, -1010815205400, -1044828083376, -1153328709456,
    -1201321922976]

/-- `E₄² = E₈` to `q⁷⁵`. -/
def LA2 : List ℤ :=
  [1, 480, 61920, 1050240, 7926240, 37500480, 135480960, 395301120, 1014559200, 2296875360,
    4837561920, 9353842560, 17342613120, 30119288640, 50993844480, 82051050240, 129863578080,
    196962563520, 296296921440, 429058435200, 619245426240, 864918850560, 1206645690240,
    1634316215040, 2219855529600, 2929725000480, 3885388234560, 5023266412800, 6527607394560,
    8279940628800, 10584585480960, 13206054773760, 16622537994720, 20466207521280, 25408170694080,
    30883295301120, 37928302819680, 45567301024320, 55348538140800, 65901003544320, 79263452059200,
    93482051463360, 111574531722240, 130472933331840, 154460002193280, 179445684375360,
    210826791740160, 243179097822720, 284141508839040, 325547470268640, 377934525061920,
    430954088981760, 497359813312320, 563861347122240, 648001367251200, 730778303842560,
    835534141804800, 938779856217600, 1068112341115200, 1194552712713600, 1354908992613120,
    1508516561290560, 1703581065815040, 1891577921475840, 2127684863324640, 2353099544288640,
    2640140770245120, 2909141570555520, 3252442811405760, 3575883878507520, 3983945093844480,
    4365657676028160, 4854825057794400, 5302751289167040, 5878181832137280, 6410238301050240]

/-- `E₄³` to `q⁷⁵`. -/
def LA3 : List ℤ :=
  [1, 720, 179280, 16954560, 396974160, 4632858720, 34413301440, 187477879680, 814940600400,
    2975469665040, 9486467837280, 27053330840640, 70485969919680, 169930679355360, 384163875688320,
    820167497170560, 1668890801059920, 3249626139960480, 6096884624994960, 11045508493118400,
    19428434736248160, 33213183182000640, 55431582035319360, 90344577991916160, 144355754667499200,
    226066346180748720, 348188710747580640, 527108064779721600, 786767305782407040,
    1156841469349797600, 1680521624263117440, 2409208948515479040, 3417886973693900880,
    4792384327947390720, 6658492910869487520, 9154704614903527680, 12486419299988799120,
    16869989146561642080, 22632233085199281600, 30102943879644209280, 39789443702690690400,
    52181705197042878240, 68053817808375759360, 88114798556810717760, 113523922997379385920,
    145290076483587971040, 185116016143755699840, 234407920308594842880, 295640558456818196160,
    370725722864866650960, 463209976371349727280, 575665535182772039040, 713090632320510202080,
    878881669179406558560, 1080044519703337238400, 1320947128834811936640, 1611299409988012617600,
    1956688559471177683200, 2370368004282742802400, 2859354281704033915200, 3441709142939466967680,
    4125950629387083836640, 4936469203992962280960, 5883616229822714597760, 6999832775669602170960,
    8297414257352564151360, 9819595313364201281280, 11580269611064189964480,
    13636596525234769729440, 16004359240315226887680, 18757989860749410136320,
    21914808370540966995840, 25572186509166944902800, 29747282835124871120160,
    34566607997453259565920, 40047203913237565450560]

/-- `E₆²` to `q⁷⁵`. -/
def LB2 : List ℤ :=
  [1, -1008, 220752, 16519104, 399517776, 4624512480, 34423752384, 187506813312, 814794618960,
    2975666040144, 9486668147040, 27052407031104, 70486610910912, 169931677686624, 384163181281152,
    820165393918080, 1668889095288912, 3249638073414432, 6096879911992464, 11045490070184640,
    19428447021913440, 33213190473275904, 55431604206748224, 90344545776342144, 144355717880176320,
    226066390243409520, 348188686787630304, 527108191405971840, 786767263192100736,
    1156841247463140960, 1680521674741176960, 2409209039828473344, 3417887313602394192,
    4792384095147387648, 6658492624466592672, 9154704754652970240, 12486419010924646032,
    16869989461426248672, 22632233527349691840, 30102944131223687808, 39789442997600335200,
    52181704664610754464, 68053817633385153024, 88114798586403941184, 113523924357227022912,
    145290077432079723360, 185116016916929476224, 234407915664856641792, 295640558026963902144,
    370725725797222528656, 463209975313845868080, 575665538190002434944, 713090630850966581472,
    878881671937390804704, 1080044516664307232640, 1320947124372811877760, 1611299412432325848960,
    1956688554828598375680, 2370368009608022561760, 2859354290670977977920, 3441709146035454618240,
    4125950617366288708704, 4936469201801450417664, 5883616226534609856384, 6999832771005217355856,
    8297414262174504156480, 9819595318951401355008, 11580269637816786820032,
    13636596507668725512096, 16004359232196902235648, 18757989857395423514880,
    21914808353621280445824, 25572186525756713688720, 29747282832595439715744,
    34566607989896509007712, 40047203924341355972160]

/-- **Ramanujan's `τ(n)`, `n ≤ 75`**: `Δ = (E₄³ − E₆²)/1728`. -/
def LT : List ℤ :=
  [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
    401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
    21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304,
    134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400,
    308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272,
    -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697920, 2582175960,
    -1414533120, 2686677840, -3081759120, -5189203740, -1791659520, 6956478662, 1268236032,
    1902838392, 2699296768, -2790474540, -3233333376, -15481826884, 10165534848, 4698104544,
    1940964480, 9791485272, -9600560640, 1463791322, 4373119536, -6425804700]

/-- **The coefficients `τ₁₈(n)` of `ΔE₆`, `n ≤ 75`.** -/
def LD : List ℤ :=
  [0, 1, -528, -4284, 147712, -1025850, 2261952, 3225992, -8785920, -110787507, 541648800,
    -753618228, -632798208, 2541064526, -1703323776, 4394741400, -14721941504, -5429742318,
    58495803696, 1487499860, -151530355200, -13820149728, 397910424384, -317091823464, 37638881280,
    289428769375, -1341682069728, 1027850138280, 476517730304, 2433410602590, -2320423459200,
    -8849722053088, 8924773220352, 3228500488752, 2866903943904, -3309383893200, -16364644233984,
    12691652946662, -785399926080, -10885920429384, 9013036032000, 48864151002282, 7297039056384,
    -91019974317844, -111318455694336, 113651364055950, 167424482788992, -49304994276048,
    63068797403136, -222223489603143, -152818390230000, 23261016090312, 375345723264512,
    22940453195766, -542704873011840, 773099259193800, -28343307632640, -6372449400240,
    -1284840798167520, 32695090729980, 649156041676800, -1308285854869378, 4672653244030464,
    -357399611281944, -2782645943533568, -2606751043997100, -1704648258061056, 5196143861984132,
    -802038097276416, 1358421371719776, 1747354695609600, -3709489877412408, 973370173501440,
    3402372968272586, -6701192755837536, -1239912848002500]

theorem LA_eq :
    LA = (List.range 76).map fun n ↦ (if n = 0 then 1 else 0) + 240 * (σ 3 n : ℤ) := by
  decide +kernel

theorem LB_eq :
    LB = (List.range 76).map fun n ↦ (if n = 0 then 1 else 0) - 504 * (σ 5 n : ℤ) := by
  decide +kernel

theorem convL_LA_LA : convL LA LA = LA2 := by decide +kernel

theorem convL_LA2_LA : convL LA2 LA = LA3 := by decide +kernel

theorem convL_LB_LB : convL LB LB = LB2 := by decide +kernel

theorem LA3_sub_LB2 : List.zipWith (· - ·) LA3 LB2 = LT.map (1728 * ·) := by decide +kernel

theorem convL_LT_LB : convL (LT.map (1728 * ·)) LB = LD.map (1728 * ·) := by decide +kernel

theorem length_LA : LA.length = 76 := by decide +kernel
theorem length_LB : LB.length = 76 := by decide +kernel
theorem length_LA2 : LA2.length = 76 := by decide +kernel
theorem length_LB2 : LB2.length = 76 := by decide +kernel
theorem length_LT : LT.length = 76 := by decide +kernel

theorem list_sum_map_range (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem getD_map_range (f : ℕ → ℤ) {m n : ℕ} (hn : n < m) :
    ((List.range m).map f).getD n 0 = f n := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hn]

theorem getD_convL (a b : List ℤ) {n : ℕ} (hn : n < a.length) :
    (convL a b).getD n 0 = ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0 := by
  rw [convL, getD_map_range _ hn, list_sum_map_range]

/-- **Coefficients of a product from coefficient lists.** -/
theorem coeff_mul_eq_convL {F G : ℤ⟦X⟧} {a b : List ℤ}
    (hF : ∀ n < a.length, coeff n F = a.getD n 0)
    (hG : ∀ n < a.length, coeff n G = b.getD n 0) {n : ℕ} (hn : n < a.length) :
    coeff n (F * G) = (convL a b).getD n 0 := by
  rw [getD_convL a b hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hF i (by omega), hG (n - i) (by omega)]

/-- The integer series of `E₄` and `E₆`. -/
noncomputable def serA : ℤ⟦X⟧ := 1 + 240 * TauCeti.divisorSumSeries 3
noncomputable def serB : ℤ⟦X⟧ := 1 - 504 * TauCeti.divisorSumSeries 5

theorem coeff_serA (n : ℕ) : coeff n serA = (if n = 0 then 1 else 0) + 240 * (σ 3 n : ℤ) := by
  simp [serA, coeff_one, TauCeti.coeff_divisorSumSeries]

theorem coeff_serB (n : ℕ) : coeff n serB = (if n = 0 then 1 else 0) - 504 * (σ 5 n : ℤ) := by
  simp [serB, coeff_one, TauCeti.coeff_divisorSumSeries]

theorem qExpansion_E₄_eq_map : qExpansion 1 E₄ = serA.map (Int.castRingHom ℂ) :=
  TauCeti.ModularForm.qExpansion_E₄_eq

theorem qExpansion_E₆_eq_map : qExpansion 1 E₆ = serB.map (Int.castRingHom ℂ) :=
  TauCeti.ModularForm.qExpansion_E₆_eq

/-- `1728 ΔE₆ = (E₄³ − E₆²)E₆` on integer coefficients. -/
theorem dE6_eq_coeff (m : ℕ) :
    dE6 m = ((coeff m ((serA ^ 3 - serB ^ 2) * serB) : ℤ) : ℂ) / 1728 := by
  rw [dE6, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    qExpansion_E₄_eq_map, qExpansion_E₆_eq_map, smul_mul_assoc, coeff_smul,
    ← map_pow, ← map_pow, ← map_sub, ← map_mul, coeff_map, smul_eq_mul]
  simp only [eq_intCast]
  ring

theorem coeff_serA_list {n : ℕ} (hn : n < LA.length) : coeff n serA = LA.getD n 0 := by
  rw [length_LA] at hn
  rw [coeff_serA, LA_eq, getD_map_range _ hn]

theorem coeff_serB_list {n : ℕ} (hn : n < LA.length) : coeff n serB = LB.getD n 0 := by
  rw [length_LA] at hn
  rw [coeff_serB, LB_eq, getD_map_range _ hn]

theorem coeff_serA2_list {n : ℕ} (hn : n < LA2.length) :
    coeff n (serA * serA) = LA2.getD n 0 := by
  rw [length_LA2, ← length_LA] at hn
  rw [← convL_LA_LA]
  exact coeff_mul_eq_convL (fun _ h ↦ coeff_serA_list h) (fun _ h ↦ coeff_serA_list h) hn

theorem coeff_serA3_list {n : ℕ} (hn : n < 76) : coeff n (serA ^ 3) = LA3.getD n 0 := by
  rw [pow_three, ← mul_assoc, ← convL_LA2_LA]
  exact coeff_mul_eq_convL (fun _ h ↦ coeff_serA2_list h)
    (fun _ h ↦ coeff_serA_list (by rw [length_LA2] at h; rwa [length_LA]))
    (by rwa [length_LA2])

theorem coeff_serB2_list {n : ℕ} (hn : n < 76) : coeff n (serB ^ 2) = LB2.getD n 0 := by
  rw [pow_two, ← convL_LB_LB]
  exact coeff_mul_eq_convL (fun _ h ↦ coeff_serB_list (by rwa [length_LA, ← length_LB]))
    (fun _ h ↦ coeff_serB_list (by rwa [length_LA, ← length_LB])) (by rwa [length_LB])

theorem getD_zipWith_sub {a b : List ℤ} {n : ℕ} (ha : n < a.length) (hb : n < b.length) :
    (List.zipWith (· - ·) a b).getD n 0 = a.getD n 0 - b.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]

theorem getD_map_mul {a : List ℤ} (c : ℤ) (n : ℕ) :
    (a.map (c * ·)).getD n 0 = c * a.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[n]? <;> simp

theorem coeff_disc_list {n : ℕ} (hn : n < 76) :
    coeff n (serA ^ 3 - serB ^ 2) = (LT.map (1728 * ·)).getD n 0 := by
  have hA3 : LA3.length = 76 := by decide +kernel
  rw [map_sub, coeff_serA3_list hn, coeff_serB2_list hn, ← LA3_sub_LB2,
    getD_zipWith_sub (by rw [hA3]; exact hn) (by rw [length_LB2]; exact hn)]

/-- **`τ₁₈(m)` for `m ≤ 75`**, from the lists. -/
theorem dE6_eq_LD {m : ℕ} (hm : m < 76) : dE6 m = (LD.getD m 0 : ℂ) := by
  have hT : (LT.map (1728 * ·)).length = 76 := by simp [length_LT]
  have h := coeff_mul_eq_convL (F := serA ^ 3 - serB ^ 2) (G := serB)
    (a := LT.map (1728 * ·)) (b := LB) (fun _ h ↦ coeff_disc_list (by rwa [hT] at h))
    (fun _ h ↦ coeff_serB_list (by rw [hT] at h; rwa [length_LA])) (n := m) (by rwa [hT])
  rw [convL_LT_LB, getD_map_mul] at h
  rw [dE6_eq_coeff, h]
  push_cast
  ring

end Coefficients

/-! ## An explicit bound for every coefficient -/

section CoeffBound

theorem sigma_le_pow (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_apply]
  calc ∑ d ∈ n.divisors, d ^ k ≤ ∑ _d ∈ n.divisors, n ^ k :=
        Finset.sum_le_sum fun d hd ↦ Nat.pow_le_pow_left (Nat.divisor_le hd) k
    _ = n.divisors.card * n ^ k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = n ^ (k + 1) := by ring

theorem abs_coeff_serA_le (n : ℕ) : |((coeff n serA : ℤ) : ℝ)| ≤ 240 * ((n : ℝ) + 1) ^ 4 := by
  rw [coeff_serA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hs : ((σ 3 n : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast sigma_le_pow 3 n
    have hn' : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
    simp only [hn.ne', ↓reduceIte, zero_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    linarith

theorem abs_coeff_serB_le (n : ℕ) : |((coeff n serB : ℤ) : ℝ)| ≤ 504 * ((n : ℝ) + 1) ^ 6 := by
  rw [coeff_serB]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hs : ((σ 5 n : ℕ) : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast sigma_le_pow 5 n
    have hn' : (n : ℝ) ^ 6 ≤ ((n : ℝ) + 1) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 6
    simp only [hn.ne', ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    linarith

/-- **Coefficient bounds multiply**: `|aᵢ| ≤ α(i + 1)^p`, `|bⱼ| ≤ β(j + 1)^q` give
`|(ab)ₙ| ≤ αβ(n + 1)^{p+q+1}`. -/
theorem abs_coeff_mul_le {F G : ℤ⟦X⟧} {α β : ℝ} {p q : ℕ}
    (hF : ∀ n, |((coeff n F : ℤ) : ℝ)| ≤ α * ((n : ℝ) + 1) ^ p)
    (hG : ∀ n, |((coeff n G : ℤ) : ℝ)| ≤ β * ((n : ℝ) + 1) ^ q) (n : ℕ) :
    |((coeff n (F * G) : ℤ) : ℝ)| ≤ α * β * ((n : ℝ) + 1) ^ (p + q + 1) := by
  have hα : 0 ≤ α := by simpa using (abs_nonneg _).trans (hF 0)
  have hβ : 0 ≤ β := by simpa using (abs_nonneg _).trans (hG 0)
  rw [coeff_mul, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      |((coeff x.1 F * coeff x.2 G : ℤ) : ℝ)| ≤ α * β * ((n : ℝ) + 1) ^ (p + q) := by
    intro x hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 : (x.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : x.1 ≤ n := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : (x.2 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : x.2 ≤ n := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [Int.cast_mul, abs_mul]
    calc |((coeff x.1 F : ℤ) : ℝ)| * |((coeff x.2 G : ℤ) : ℝ)|
        ≤ (α * ((x.1 : ℝ) + 1) ^ p) * (β * ((x.2 : ℝ) + 1) ^ q) :=
          mul_le_mul (hF _) (hG _) (abs_nonneg _) (by positivity)
      _ ≤ (α * ((n : ℝ) + 1) ^ p) * (β * ((n : ℝ) + 1) ^ q) := by gcongr
      _ = α * β * ((n : ℝ) + 1) ^ (p + q) := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

theorem abs_coeff_P_le (n : ℕ) :
    |((coeff n ((serA ^ 3 - serB ^ 2) * serB) : ℤ) : ℝ)| ≤ 7095320064 * ((n : ℝ) + 1) ^ 21 := by
  have e : (serA ^ 3 - serB ^ 2) * serB = serA * serA * serA * serB - serB * serB * serB := by
    ring
  rw [e, map_sub, Int.cast_sub]
  have h1 := abs_coeff_mul_le (abs_coeff_mul_le (abs_coeff_mul_le abs_coeff_serA_le
    abs_coeff_serA_le) abs_coeff_serA_le) abs_coeff_serB_le n
  have h2 := abs_coeff_mul_le (abs_coeff_mul_le abs_coeff_serB_le abs_coeff_serB_le)
    abs_coeff_serB_le n
  norm_num only at h1 h2
  have h3 : ((n : ℝ) + 1) ^ 20 ≤ ((n : ℝ) + 1) ^ 21 :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
  have h4 := abs_sub (((coeff n (serA * serA * serA * serB) : ℤ) : ℝ))
    ((coeff n (serB * serB * serB) : ℤ) : ℝ)
  nlinarith

/-- **`|τ₁₈(n)| ≤ 4106088 (n + 1)²¹`** for every `n` (from `1728ΔE₆ = (E₄³ − E₆²)E₆` and
`σₖ(n) ≤ n^{k+1}`). -/
theorem norm_dE6_le (n : ℕ) : ‖dE6 n‖ ≤ 4106088 * ((n : ℝ) + 1) ^ 21 := by
  rw [dE6_eq_coeff, norm_div, Complex.norm_intCast, Complex.norm_ofNat,
    div_le_iff₀ (by norm_num)]
  linarith [abs_coeff_P_le n]

end CoeffBound

/-! ## `G₈` in closed form, and bounds -/

section GEight

open MeasureTheory Set Filter Topology

/-- The polynomial part of `G₈(y) = e^{−y} p₈(y)`. -/
noncomputable def p8 (y : ℝ) : ℝ :=
  1 / y + 8 / y ^ 2 + 56 / y ^ 3 + 336 / y ^ 4 + 1680 / y ^ 5 + 6720 / y ^ 6 + 20160 / y ^ 7 +
    40320 / y ^ 8 + 40320 / y ^ 9

/-- A primitive of `t⁸ e^{−yt}`. -/
noncomputable def prim8 (y t : ℝ) : ℝ :=
  -(Real.exp (-(y * t)) * (1 / y * t ^ 8 + 8 / y ^ 2 * t ^ 7 + 56 / y ^ 3 * t ^ 6 +
    336 / y ^ 4 * t ^ 5 + 1680 / y ^ 5 * t ^ 4 + 6720 / y ^ 6 * t ^ 3 + 20160 / y ^ 7 * t ^ 2 +
    40320 / y ^ 8 * t ^ 1 + 40320 / y ^ 9))

theorem hasDerivAt_mono (c : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ c * t ^ m) (c * (m * t ^ (m - 1))) t :=
  (hasDerivAt_pow m t).const_mul c

theorem hasDerivAt_prim8 {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (prim8 y) (t ^ 8 * Real.exp (-(y * t))) t := by
  have he : HasDerivAt (fun t ↦ Real.exp (-(y * t))) (Real.exp (-(y * t)) * (-y)) t := by
    have h := ((hasDerivAt_id t).const_mul y).neg
    simp only [id, mul_one] at h
    exact (Real.hasDerivAt_exp _).comp t h
  have hP := (((((((((hasDerivAt_mono (1 / y) 8 t).add (hasDerivAt_mono (8 / y ^ 2) 7 t)).add
    (hasDerivAt_mono (56 / y ^ 3) 6 t)).add (hasDerivAt_mono (336 / y ^ 4) 5 t)).add
    (hasDerivAt_mono (1680 / y ^ 5) 4 t)).add (hasDerivAt_mono (6720 / y ^ 6) 3 t)).add
    (hasDerivAt_mono (20160 / y ^ 7) 2 t)).add (hasDerivAt_mono (40320 / y ^ 8) 1 t)).add_const
    (40320 / y ^ 9))
  have h := (he.mul hP).neg
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

theorem tendsto_pow_mul_exp_neg_mul {y : ℝ} (hy : 0 < y) (m : ℕ) :
    Tendsto (fun t ↦ t ^ m * Real.exp (-(y * t))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop hy)).div_const (y ^ m)
  rw [zero_div] at h
  refine h.congr fun t ↦ ?_
  simp only [Function.comp, id, mul_pow]
  field_simp

theorem tendsto_prim8 {y : ℝ} (hy : 0 < y) : Tendsto (prim8 y) atTop (𝓝 0) := by
  have T := tendsto_pow_mul_exp_neg_mul hy
  have h := ((((((((((T 8).const_mul (1 / y)).add ((T 7).const_mul (8 / y ^ 2))).add
    ((T 6).const_mul (56 / y ^ 3))).add ((T 5).const_mul (336 / y ^ 4))).add
    ((T 4).const_mul (1680 / y ^ 5))).add ((T 3).const_mul (6720 / y ^ 6))).add
    ((T 2).const_mul (20160 / y ^ 7))).add ((T 1).const_mul (40320 / y ^ 8))).add
    ((T 0).const_mul (40320 / y ^ 9))).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [prim8, pow_zero, one_mul]
  ring

/-- **`G₈(y) = e^{−y}(1/y + 8/y² + ⋯ + 8!/y⁹)`** (`= y^{−9} Γ(9, y)`). -/
theorem Gint_eight {y : ℝ} (hy : 0 < y) : Gint 8 y = Real.exp (-y) * p8 y := by
  rw [Gint, integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_prim8 hy.ne' 1).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_prim8 hy.ne' t)
    (fun t _ ↦ mul_nonneg (pow_nonneg (by linarith [‹t ∈ Ioi (1 : ℝ)›.out]) _)
      (Real.exp_pos _).le) (tendsto_prim8 hy)]
  simp only [prim8, p8, mul_one, one_pow]
  ring

theorem p8_anti {y y' : ℝ} (hy : 0 < y) (h : y ≤ y') : p8 y' ≤ p8 y := by
  have hy' : 0 < y' := hy.trans_le h
  unfold p8
  gcongr

theorem p8_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ p8 y := by
  unfold p8
  positivity

/-- `e^{π/2} ≥ 100/21`: `π > 3.14` and `e^{0.57} ≥ Σ_{m<4} 0.57^m/m! − 0.57⁴·5/96`. -/
theorem exp_neg_pi_half_le : Real.exp (-(π / 2)) ≤ 21 / 100 := by
  have h1 : Real.exp (157 / 100) ≤ Real.exp (π / 2) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_gt_d2])
  have h2 := Real.exp_bound (x := 57 / 100) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h2' := (abs_le.mp h2).1
  have h3 : Real.exp (157 / 100) = Real.exp 1 * Real.exp (57 / 100) := by
    rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have hpos := Real.exp_pos (57 / 100)
  have h4 : (100 / 21 : ℝ) ≤ Real.exp (π / 2) := by nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `e^{π/2} ≤ 5`: `π < 3.15` and `e^{0.575} ≤ Σ_{m<5} 0.575^m/m! + 0.575⁵·6/600`. -/
theorem exp_neg_pi_half_ge : 1 / 5 ≤ Real.exp (-(π / 2)) := by
  have h1 : Real.exp (π / 2) ≤ Real.exp (1575 / 1000) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  have h2 := Real.exp_bound' (x := 575 / 1000) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (1575 / 1000) = Real.exp 1 * Real.exp (575 / 1000) := by
    rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (575 / 1000)
  have hpos1 := Real.exp_pos 1
  have h4 : Real.exp (π / 2) ≤ 5 := by nlinarith
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

end GEight



/-! ## `L(ΔE₆ ⊗ χ₋₄, 9) > 0` -/

section NonVanishing

open Filter Topology TauCeti.Multiquadratic

/-- The terms `χ₋₄(j) τ₁₈(j) G₈(πj/2)` of the central-value series. -/
noncomputable def cvTerm (j : ℕ) : ℂ := chiNeg4 j * dE6 j * (Gint 8 (j * (π / 2)) : ℂ)

theorem chiNeg4_even {j : ℕ} (hj : j % 2 = 0) : chiNeg4 (j : ZMod (-4 : ℤ).natAbs) = 0 := by
  refine MulChar.map_nonunit _ fun h ↦ ?_
  have hc := (ZMod.isUnit_iff_coprime j _).mp h
  have h4 : (-4 : ℤ).natAbs = 4 := by decide
  rw [h4] at hc
  have h2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hj) (by norm_num : 2 ∣ 4)
  rw [Nat.Coprime.gcd_eq_one hc] at h2
  norm_num at h2

theorem norm_cvTerm_le (j : ℕ) : ‖cvTerm j‖ ≤ ‖dE6 j‖ * Gint 8 (j * (π / 2)) := by
  rw [cvTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gint_nonneg _ _)]
  have h := DirichletCharacter.norm_le_one chiNeg4 (j : ZMod _)
  have hG := Gint_nonneg 8 (j * (π / 2))
  calc ‖chiNeg4 j‖ * ‖dE6 j‖ * Gint 8 (j * (π / 2)) ≤ 1 * ‖dE6 j‖ * Gint 8 (j * (π / 2)) := by
        gcongr
    _ = _ := by ring

theorem Gint_le_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    Gint 8 (j * (π / 2)) ≤ (21 / 100) ^ j * p8 (157 / 100 * j) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hy : 0 < (j : ℝ) * (π / 2) := by positivity
  rw [Gint_eight hy]
  have he : Real.exp (-(j * (π / 2))) = Real.exp (-(π / 2)) ^ j := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [he]
  have h1 : Real.exp (-(π / 2)) ^ j ≤ (21 / 100) ^ j :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_half_le j
  have h2 : p8 (j * (π / 2)) ≤ p8 (157 / 100 * j) :=
    p8_anti (by positivity) (by nlinarith [Real.pi_gt_d2])
  exact mul_le_mul h1 h2 (p8_nonneg hy) (by positivity)

theorem Gint_one_ge : 1 / 5 * p8 (15708 / 10000) ≤ Gint 8 ((1 : ℕ) * (π / 2)) := by
  have hy : 0 < ((1 : ℕ) : ℝ) * (π / 2) := by positivity
  rw [Gint_eight hy]
  refine mul_le_mul (by simpa using exp_neg_pi_half_ge) (p8_anti hy ?_) (p8_nonneg (by norm_num))
    (Real.exp_pos _).le
  have := Real.pi_lt_d4
  push_cast
  linarith

/-- `p₈` over `ℚ`. -/
def p8q (y : ℚ) : ℚ :=
  1 / y + 8 / y ^ 2 + 56 / y ^ 3 + 336 / y ^ 4 + 1680 / y ^ 5 + 6720 / y ^ 6 + 20160 / y ^ 7 +
    40320 / y ^ 8 + 40320 / y ^ 9

theorem p8q_cast (y : ℚ) : ((p8q y : ℚ) : ℝ) = p8 y := by
  simp only [p8q, p8]
  push_cast
  ring

/-- The bound on the `j`-th term, `j ≠ 1` odd: `|τ₁₈(j)| (0.21)^j p₈(1.57 j)`. -/
def wq (j : ℕ) : ℚ :=
  if j = 1 ∨ j % 2 = 0 then 0 else
    ((LD.getD j 0).natAbs : ℚ) * ((21 / 100) ^ j * p8q (157 / 100 * j))

/-- **The terms `3 ≤ j ≤ 75` total at most `413`**, in exact rational arithmetic. -/
theorem finBoundQ : ∑ j ∈ Finset.range 76, wq j ≤ 413 := by decide +kernel

theorem firstTermQ : (666 : ℚ) ≤ 1 / 5 * p8q (15708 / 10000) := by
  norm_num [p8q]

theorem re_cvTerm_ge {j : ℕ} (hj : j < 76) :
    (if j = 1 then Gint 8 ((1 : ℕ) * (π / 2)) else 0) - (wq j : ℝ) ≤ (cvTerm j).re := by
  by_cases h1 : j = 1
  · subst h1
    have hw : wq 1 = 0 := by decide
    have hL : LD.getD 1 0 = 1 := by decide
    rw [hw, cvTerm, dE6_eq_LD (by norm_num), hL]
    simp
  by_cases h2 : j % 2 = 0
  · have hw : wq j = 0 := by simp [wq, h2]
    rw [hw, cvTerm, chiNeg4_even h2]
    simp [h1]
  have hj1 : 1 ≤ j := by omega
  have hw : (wq j : ℝ) = ((LD.getD j 0).natAbs : ℝ) * ((21 / 100) ^ j * p8 (157 / 100 * j)) := by
    simp only [wq, h1, h2, or_self, ↓reduceIte]
    push_cast
    rw [p8q_cast]
    push_cast
    ring_nf
  simp only [h1, ↓reduceIte, zero_sub]
  rw [hw, neg_le]
  refine (Complex.neg_re _ ▸ (Complex.re_le_norm (-cvTerm j))).trans ?_
  rw [norm_neg]
  refine (norm_cvTerm_le j).trans ?_
  rw [dE6_eq_LD hj, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (Gint_le_of_one_le hj1) (abs_nonneg _)

/-- `f(j) = (j + 1)²¹ (0.21)^j`, the tail majorant. -/
noncomputable def fT (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 21 * (21 / 100) ^ j

theorem fT_succ_le {j : ℕ} (hj : 76 ≤ j) : fT (j + 1) ≤ fT j / 2 := by
  have hj' : (76 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : ((j : ℝ) + 1 + 1) ≤ 78 / 77 * ((j : ℝ) + 1) := by linarith
  have h2 : ((j : ℝ) + 1 + 1) ^ 21 ≤ (78 / 77) ^ 21 * ((j : ℝ) + 1) ^ 21 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 21
  have h3 : (78 / 77 : ℝ) ^ 21 * (21 / 100) ≤ 1 / 2 := by norm_num
  have h4 : 0 ≤ ((j : ℝ) + 1) ^ 21 * (21 / 100 : ℝ) ^ j := by positivity
  unfold fT
  push_cast
  rw [pow_succ (21 / 100 : ℝ) j]
  have hq : 0 ≤ (21 / 100 : ℝ) ^ j := by positivity
  calc ((j : ℝ) + 1 + 1) ^ 21 * ((21 / 100) ^ j * (21 / 100))
      ≤ (78 / 77) ^ 21 * ((j : ℝ) + 1) ^ 21 * ((21 / 100) ^ j * (21 / 100)) := by gcongr
    _ = ((78 / 77 : ℝ) ^ 21 * (21 / 100)) * (((j : ℝ) + 1) ^ 21 * (21 / 100) ^ j) := by ring
    _ ≤ 1 / 2 * (((j : ℝ) + 1) ^ 21 * (21 / 100) ^ j) := by gcongr
    _ = ((j : ℝ) + 1) ^ 21 * (21 / 100) ^ j / 2 := by ring

theorem fT_le (i : ℕ) : fT (76 + i) ≤ fT 76 * (1 / 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc fT (76 + (i + 1)) = fT (76 + i + 1) := by rw [add_assoc]
      _ ≤ fT (76 + i) / 2 := fT_succ_le (by omega)
      _ ≤ fT 76 * (1 / 2) ^ i / 2 := by gcongr
      _ = fT 76 * (1 / 2) ^ (i + 1) := by ring

theorem p8_ge_119_le_one {y : ℝ} (hy : 119 ≤ y) : p8 y ≤ 1 :=
  (p8_anti (by norm_num) hy).trans (by norm_num [p8])

theorem norm_cvTerm_tail (i : ℕ) : ‖cvTerm (i + 76)‖ ≤ 4106088 * fT 76 * (1 / 2) ^ i := by
  have hj1 : 1 ≤ i + 76 := by omega
  have hp : p8 (157 / 100 * ((i + 76 : ℕ) : ℝ)) ≤ 1 := by
    refine p8_ge_119_le_one ?_
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hG := Gint_le_of_one_le hj1
  have hd := norm_dE6_le (i + 76)
  have hfT := fT_le i
  rw [add_comm 76 i] at hfT
  have hq : 0 ≤ ((21 : ℝ) / 100) ^ (i + 76) := by positivity
  calc ‖cvTerm (i + 76)‖ ≤ ‖dE6 (i + 76)‖ * Gint 8 ((i + 76 : ℕ) * (π / 2)) := norm_cvTerm_le _
    _ ≤ (4106088 * (((i + 76 : ℕ) : ℝ) + 1) ^ 21) *
        ((21 / 100) ^ (i + 76) * p8 (157 / 100 * ((i + 76 : ℕ) : ℝ))) :=
        mul_le_mul hd hG (Gint_nonneg _ _) (by positivity)
    _ ≤ (4106088 * (((i + 76 : ℕ) : ℝ) + 1) ^ 21) * ((21 / 100) ^ (i + 76) * 1) := by gcongr
    _ = 4106088 * fT (i + 76) := by rw [fT]; ring
    _ ≤ 4106088 * (fT 76 * (1 / 2) ^ i) := by gcongr
    _ = 4106088 * fT 76 * (1 / 2) ^ i := by ring

theorem summable_cvTerm : Summable cvTerm := by
  refine (summable_nat_add_iff 76).1 ?_
  refine Summable.of_norm_bounded ((summable_geometric_two).mul_left (4106088 * fT 76)) ?_
  intro i
  simpa [one_div] using norm_cvTerm_tail i

set_option maxRecDepth 20000 in
theorem tail_ge : -1 ≤ (∑' i : ℕ, cvTerm (i + 76)).re := by
  have hs : Summable fun i : ℕ ↦ ‖cvTerm (i + 76)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) norm_cvTerm_tail
      ((summable_geometric_two).mul_left (4106088 * fT 76) |>.congr fun i ↦ by simp [one_div])
  have h1 := Complex.abs_re_le_norm (∑' i : ℕ, cvTerm (i + 76))
  have h2 := norm_tsum_le_tsum_norm hs
  have h3 : ∑' i : ℕ, ‖cvTerm (i + 76)‖ ≤ ∑' i : ℕ, 4106088 * fT 76 * (1 / 2 : ℝ) ^ i :=
    hs.tsum_le_tsum norm_cvTerm_tail
      ((summable_geometric_two).mul_left (4106088 * fT 76) |>.congr fun i ↦ by simp [one_div])
  rw [tsum_mul_left, tsum_geometric_two] at h3
  have h4 : 4106088 * fT 76 * 2 ≤ 1 := by norm_num [fT]
  have h5 := neg_abs_le (∑' i : ℕ, cvTerm (i + 76)).re
  linarith

set_option maxRecDepth 20000 in
/-- **`Re Σⱼ χ₋₄(j) τ₁₈(j) G₈(πj/2) > 0`**: `G₈(π/2) ≥ 666` against `413` for `3 ≤ j ≤ 75`
and `1` for the tail. -/
theorem re_tsum_cvTerm_pos : 0 < (∑' j : ℕ, cvTerm j).re := by
  rw [← summable_cvTerm.sum_add_tsum_nat_add 76, Complex.add_re, Complex.re_sum]
  have hfin := Finset.sum_le_sum fun j (hj : j ∈ Finset.range 76) ↦
    re_cvTerm_ge (Finset.mem_range.mp hj)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range 76) 1] at hfin
  simp only [Finset.mem_range, show 1 < 76 by norm_num, ↓reduceIte] at hfin
  have hw : ∑ j ∈ Finset.range 76, (wq j : ℝ) ≤ 413 := by
    have := (Rat.cast_le (K := ℝ)).2 finBoundQ
    push_cast at this
    exact this
  have hG1 : (666 : ℝ) ≤ Gint 8 ((1 : ℕ) * (π / 2)) := by
    refine le_trans ?_ Gint_one_ge
    have := (Rat.cast_le (K := ℝ)).2 firstTermQ
    rw [Rat.cast_mul, p8q_cast] at this
    push_cast at this
    exact this
  have ht := tail_ge
  linarith

theorem im_cvTerm (j : ℕ) : (cvTerm j).im = 0 := by
  simp [cvTerm, dE6_eq_coeff, fundamentalDiscriminantCharCast, MulChar.ringHomComp_apply]

/-- **`L(ΔE₆ ⊗ χ₋₄, 9)` is a positive real number.** -/
theorem L_deltaE6_chiNeg4_nine_pos :
    0 < (ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9).re ∧
      (ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9).im = 0 := by
  have hc : 2 * ((π : ℂ) / 2) ^ 9 / (Nat.factorial 8 : ℂ) =
      ((2 * (π / 2) ^ 9 / (Nat.factorial 8 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hcpos : 0 < 2 * (π / 2) ^ 9 / (Nat.factorial 8 : ℝ) := by positivity
  have him : (∑' j : ℕ, cvTerm j).im = 0 := by
    rw [Complex.im_tsum summable_cvTerm]
    simp [im_cvTerm]
  rw [L_deltaE6_chiNeg4_nine, hc]
  change 0 < (_ * ∑' j : ℕ, cvTerm j).re ∧ (_ * ∑' j : ℕ, cvTerm j).im = 0
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨mul_pos hcpos re_tsum_cvTerm_pos, rfl⟩

/-- **`L(ΔE₆ ⊗ χ₋₄, 9) ≠ 0`.** -/
theorem L_deltaE6_chiNeg4_nine_ne_zero :
    ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 ≠ 0 := fun h ↦ by
  have := L_deltaE6_chiNeg4_nine_pos.1
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

end NonVanishing

end TauTrack.ShimuraKohnen
