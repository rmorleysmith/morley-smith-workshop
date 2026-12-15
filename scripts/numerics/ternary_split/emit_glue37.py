import os as _os
HERE = _os.path.dirname(_os.path.abspath(__file__))
REPO = _os.path.abspath(_os.path.join(HERE, '..', '..', '..'))
OUT = _os.environ.get('TERNARY_OUT', _os.path.join(HERE, 'out'))
_os.makedirs(OUT, exist_ok=True)
import json
d = json.load(open(OUT + '/glue37_data.json'))
kap = {'A': -148, 'B': 148, 'C': 148, 'D': -148}
SS = {'A': ('SA','SA'), 'B': ('SA','SC'), 'C': ('SC','SC'), 'D': ('SC','SC')}

def m6(A):
    return "!![" + ";\n      ".join(", ".join(str(x) for x in row) for row in A) + "]"
def m3(A):
    return "!![" + "; ".join(", ".join(str(x) for x in row) for row in A) + "]"
def v(vv):
    return "![" + ", ".join(str(x) for x in vv) + "]"

out = []
for X in 'ABCD':
    e = d[X]
    S1, S2 = SS[X]
    out.append(f"""
/-! ### `gram{X}` -/

/-- The gluing matrix of `gram{X}`: column `k` is `ι(e_k)` in the bases of `S({S1})` and `S({S2})`. -/
def iota{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['iota'])}

/-- `74·ι{X}⁻¹`. -/
def adj{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['K'])}

/-- The remainder matrix in `adj{X} = 37·a·λᵀ + 2·b·μᵀ + 74·C`. -/
def rem{X} : Matrix (Fin 6) (Fin 6) ℤ :=
  {m6(e['C'])}

/-- The parity functional of `gram{X}`. -/
def lam{X} : Fin 6 → ℤ := {v(e['lam'])}

/-- The mod-`37` functional of `gram{X}`. -/
def mu{X} : Fin 6 → ℤ := {v(e['mu'])}

theorem iota{X}_adj{X} (w : Fin 6 → ℤ) : iota{X} *ᵥ (adj{X} *ᵥ w) = (74 : ℤ) • w := by
  funext i
  fin_cases i <;> simp [iota{X}, adj{X}, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem adj{X}_iota{X} (w : Fin 6 → ℤ) : adj{X} *ᵥ (iota{X} *ᵥ w) = (74 : ℤ) • w := by
  funext i
  fin_cases i <;> simp [iota{X}, adj{X}, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

theorem adj{X}_eq (w : Fin 6 → ℤ) :
    adj{X} *ᵥ w = (37 * (lam{X} ⬝ᵥ w)) • {v(e['a'])} + (2 * (mu{X} ⬝ᵥ w)) • {v(e['b'])} +
      (74 : ℤ) • (rem{X} *ᵥ w) := by
  funext i
  fin_cases i <;> simp [adj{X}, rem{X}, lam{X}, mu{X}, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
    ring

theorem lam{X}_iota{X} (w : Fin 6 → ℤ) : lam{X} ⬝ᵥ (iota{X} *ᵥ w) = 2 * ({v(e['l2'])} ⬝ᵥ w) := by
  simp [lam{X}, iota{X}, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  ring

theorem mu{X}_iota{X} (w : Fin 6 → ℤ) : mu{X} ⬝ᵥ (iota{X} *ᵥ w) = 37 * ({v(e['l37'])} ⬝ᵥ w) := by
  simp [mu{X}, iota{X}, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  ring

theorem form_add{X} (w : Fin 6 → ℤ) :
    N₁ {S1} (iota{X} *ᵥ w) + N₂ {S2} (iota{X} *ᵥ w) = 2 * (w ⬝ᵥ (wedge2Gram gram{X}.G *ᵥ w)) := by
  simp only [N₁, N₂, tf, {S1}, {S2}, iota{X}, gram{X}, wedge2Gram, KleinQuadric.wedge2, KleinQuadric.pI,
    KleinQuadric.pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Matrix.of_apply]
  simp
  ring

theorem form_sub{X} (w : Fin 6 → ℤ) :
    N₁ {S1} (iota{X} *ᵥ w) - N₂ {S2} (iota{X} *ᵥ w) = {kap[X]} * pfInt w := by
  simp only [N₁, N₂, tf, {S1}, {S2}, iota{X}, pfInt, KleinQuadric.pf, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Fin.sum_univ_three, Matrix.of_apply]
  simp
  ring

theorem sq₁{X} (w : Fin 6 → ℤ) : (37 : ℤ) ∣ N₁ {S1} w - 8 * muL mu{X} w ^ 2 :=
  ⟨tf {m3(e['Q1'])} (w 0) (w 1) (w 2), by simp [N₁, muL, mu{X}, tf, {S1}]; ring⟩

theorem sq₂{X} (w : Fin 6 → ℤ) : (37 : ℤ) ∣ N₂ {S2} w - 8 * muR mu{X} w ^ 2 :=
  ⟨tf {m3(e['Q2'])} (w 3) (w 4) (w 5), by simp [N₂, muR, mu{X}, tf, {S2}]; ring⟩

theorem par{X} (w : Fin 6 → ℤ) : 2 ∣ N₁ {S1} w + N₂ {S2} w - lam{X} ⬝ᵥ w := by
  have h1 := two_dvd_tf_sub_diag {S1} (by decide) (by decide) (by decide) (w 0) (w 1) (w 2)
  have h2 := two_dvd_tf_sub_diag {S2} (by decide) (by decide) (by decide) (w 3) (w 4) (w 5)
  have e : N₁ {S1} w + N₂ {S2} w - lam{X} ⬝ᵥ w =
      (tf {S1} (w 0) (w 1) (w 2) - ({S1} 0 0 * w 0 + {S1} 1 1 * w 1 + {S1} 2 2 * w 2)) +
      (tf {S2} (w 3) (w 4) (w 5) - ({S2} 0 0 * w 3 + {S2} 1 1 * w 4 + {S2} 2 2 * w 5)) := by
    simp [N₁, N₂, lam{X}, {S1}, {S2}, dotProduct, Fin.sum_univ_six]
    ring
  rw [e]
  exact h1.add h2

/-- **The ternary gluing of `gram{X}`** (`{X}`: `S₁ = {S1}`, `S₂ = {S2}`, `κ = {kap[X]}`). -/
def glue{X} : TernaryGlue 37 where
  L := gram{X}
  S₁ := {S1}
  S₂ := {S2}
  ι := iota{X}
  q := 37
  κ := {kap[X]}
  c := 8
  lam := lam{X}
  mu := mu{X}
  hq := by norm_num
  hq2 := by norm_num
  hκ := by norm_num
  hc := by norm_num
  form_add := form_add{X}
  form_sub := form_sub{X}
  inj := injective_of_mulVec_left_inv adj{X}_iota{X} (by norm_num)
  range_iff := range_iff_of_decomp (by norm_num) iota{X}_adj{X} adj{X}_eq
    (fun w ↦ ⟨_, lam{X}_iota{X} w⟩) (fun w ↦ ⟨_, mu{X}_iota{X} w⟩)
  par := par{X}
  sq₁ := sq₁{X}
  sq₂ := sq₂{X}
  d₁ := 1
  d₂ := 1
  bound₁ := bound_{S1}
  bound₂ := bound_{S2}
""")
open(OUT + '/glue37_instances.lean','w').write("".join(out))

# witnesses for surjectivity of the reduction map
import itertools
wit = {}
for X in 'ABCD':
    e_ = d[X]
    lam, mu = e_['lam'], e_['mu']
    E = None; Fv = None
    basis = [[int(i==j) for j in range(6)] for i in range(6)]
    for coeffs in itertools.product(range(-2,3), repeat=6):
        vv = list(coeffs)
        l = sum(a*b for a,b in zip(lam, vv)); m = sum(a*b for a,b in zip(mu, vv))
        if E is None and l % 2 == 1 and m % 37 == 0: E = vv
        if Fv is None and l % 2 == 0 and m % 37 == 1: Fv = vv
        if E and Fv: break
    wit[X] = (E, Fv)
    print(X, E, Fv)
json.dump(wit, open(OUT + '/glue37_wit.json','w'))
