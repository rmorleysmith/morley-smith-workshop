# Ternary gluings (STRUCTURES 1.305–1.307)

Generators for `tau-track/TauTrack/TernarySplit/`. Run them with `~/Math/.venv/bin/python -I` under a 4G memory cap.
Intermediate JSON and the generated Lean go to `out/` (or to `$TERNARY_OUT`).

- `gen_glue37.py`, then `emit_glue37.py`: the four level-37 gluings `Λ²(I_i⁻¹I_j) → S_i ⊕ S_j` (`Glue37.lean`).
- `gen_glue_p.py <p>`, then `emit_glue_p.py <p>`, for `p = 43, 53, 61`: the gluings of the dual families
  (`Level43/53/61.lean`). The corpus Gram matrices are recomputed and checked.
- `gross389.py`: at 389, `S ⊕ ⟨1⟩` is an even quaternary form of level 3112 for every Gross lattice, and Gross's
  389a1 relation and its product with `θ₁` hold to `q²⁰⁰⁰`. This is the route to a Lean proof through weight 2 and
  Sturm's bound (bound 780). It uses `scripts/numerics/bocherer389/`.
- `gen_gross389.py`: the 33 Gross lattices at 389, `φ`, the weights, the 14 forms `S ⊕ ⟨1⟩` of level 3112, and the
  ternary certificates to `q⁷⁸⁰` (`Gross389Forms.lean`, `Gross389Cert.lean`).
- `gen_level389_glue.py`, `gen_level389_bilinear.py`: the gluings of row 0 and of the 253 pairs over the support of
  `φ` (`Level389Row0*.lean`, `Level389Pair*.lean`, `Level389Bilinear.lean`).
- A prime level `p` (`p ≠ 2`) in three steps, all modules `Q{p}*.lean` in namespace `TauTrack.TernarySplit.Q{p}`:
  1. `gen_quat.py <p> [--out DIR] [--per-pair 12] [--per-row 11]`: the right ideal classes of Pizer's maximal order
     (`qalg.maximal_order`, with the auxiliary prime when `p ≡ 1 mod 8`), the lattices `I_i⁻¹I_j` with their
     quaternion identifications, theta tables to Sturm's bound, `#O_i^× = 2w_i`, the mass and `B(1) = 1`
     (`Q{p}Orders`, `Q{p}Pair*`, `Q{p}Theta*`, `Q{p}Table`, `Q{p}Rows*`, `Q{p}ThetaTable`, `Q{p}Spec`, `Q{p}Brandt`).
     `gen_quat.py 389 --compare389` compares the data with the 389 files of `gen_quat389.py` and writes nothing.
  2. `gen_brandt_system.py <p> --scheme q [--m0 M0]`: the Brandt system `brandtTheta{p}` (`Q{p}System*`), from
     `brandt_system_q_template.lean`. Take `--m0 3` when `B(2)` has no cyclic basis vector (at 113).
  3. `gen_quat_eigen.py <p>`: the isogeny classes of conductor `p` by PARI, and for each the eigenline of the
     Brandt matrices, the theta cusp form and, where the corpus has the newform, Eichler's identity (`Q{p}Eigen`).
  4. `gen_quat_corpus.py <p>` (where the corpus has quaternary lattices with theta tables): each corpus lattice
     has the theta series of a named `I_i⁻¹I_j` (`Q{p}Corpus`); PARI's `qfisom` isometries are recorded.
- `allp/`: checks for the every-prime split (`Pizer.lean`, `PizerAux.lean`, `Hurwitz.lean`). `pizer1t.py` checks the
  auxiliary-prime order symbolically, and `hur2.py` and `hur3.py` check the gluing at 2 and `ε₂`.
