# Ternary gluings (STRUCTURES 1.305)

Generators for `tau-track/TauTrack/TernarySplit/`. Run them with `~/Math/.venv/bin/python -I` under a 4G memory cap.
Intermediate JSON and the generated Lean go to `out/` (or to `$TERNARY_OUT`).

- `gen_glue37.py`, then `emit_glue37.py`: the four level-37 gluings `Λ²(I_i⁻¹I_j) → S_i ⊕ S_j` (`Glue37.lean`).
- `gen_glue_p.py <p>`, then `emit_glue_p.py <p>`, for `p = 43, 53, 61`: the gluings of the dual families
  (`Level43/53/61.lean`). The corpus Gram matrices are recomputed and checked.
- `gross389.py`: at 389, `S ⊕ ⟨1⟩` is an even quaternary form of level 3112 for every Gross lattice, and Gross's
  389a1 relation and its product with `θ₁` hold to `q²⁰⁰⁰`. This is the route to a Lean proof through weight 2 and
  Sturm's bound (bound 780). It uses `scripts/numerics/bocherer389/`.
