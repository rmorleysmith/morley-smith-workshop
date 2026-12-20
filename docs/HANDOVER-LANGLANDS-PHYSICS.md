# Handover: the physics side, building on `l-functions-and-physics` (4 Dec 2026)

Paste everything below the line into a new session started in `~/Math`.

---

You are continuing the owner's physics-facing work in the public repo `~/Math/l-functions-and-physics`
(github.com/rmorleysmith/l-functions-and-physics). It may be renamed to `langlands-and-physics`. The rename is
**the owner's decision and needs his explicit yes**, because a public URL, the Zenodo DOI, `CITATION.cff` and
the badges all change. Do not rename without it.

## Spirit

- The work is curious and creative, bounded by the Lean compiler as our formal checker.
- The aim is unification of ideas across disciplines, in the spirit of the Langlands programme.
  - The owner's guiding conjecture: the frontier math problems, at heart, aptly describe the fundamental
    properties of emergent physical phenomena on the lattice we use to model space at the Planck length.
  - Call them "frontier math problems" in general. Name a specific problem only when the work meets it
    directly.
  - Treat that as a stated conjecture and a picture to work from, never as a result.
- The register is casual but formal, like the existing notes: formal notes with proofs, evidence and genuine
  calculations. A paper comes later, once the repo has plenty in it.
- Read these first and follow their style:
  - `README.md`, `OVERVIEW.md` and `DERIVATIONS.md`;
  - notes `00`–`19` in `notes/`, one folder per note, LaTeX with `preamble.tex`;
  - `scripts/` (asserting scripts) and the `Makefile`.

## Rules (the owner's standing rules)

**Claims and credit.**
- Toy models at a professional standard. Never overreach. Frame each link as a parallel or a toy model, with its
  small proved part, and give full credit to others. Name which of our links reached a classical result;
  where no classical link is found, record what was searched.
- Conjectures are stated as conjectures.
- Grade every claim: Lean, exact script, numerics, source, or memory.
- Floats are never asserted as theorems. Scripts assert exact arithmetic (ℚ, 𝔽_p, integer counts); floats are
  printed only.
  - Run numerics with `~/Math/.venv/bin/python`.
  - Install packages with `uv pip install` into `~/Math/.venv`.

**Public text.**
- Formal paper register, slightly curious.
- No disclaimers and no "what it's not" sections.
- The owner's words are private: paraphrase concepts, and never put his name or email anywhere public.
- Correct terminology plainly, including the owner's when a term is off. He asked for this.

**Lean.**
- The formal results live in `~/Math/formal-workshop/tau-track` (private, Lean plus Mathlib plus Tau Ceti; build
  commands in its docs).
- Cite them by theorem name. Results can be promoted to the public `morley-smith-formal` only with the owner's
  word.
- New Lean goes in `formal-workshop`. Commit and push as you go there, from `~/Math/formal-workshop` only.
- Never push from `~/Math` itself: that remote is the public `fugue` repo.
- Before claiming anything is "not in the libraries", search:
  1. our own corpus;
  2. octo;
  3. grep Mathlib and Tau Ceti (and AxiomMath's CFSG, Stacks and Weil).

  Then record what you listed and the date.

**Git and process.**
- Commit to the public repo only with the owner's go-ahead for that batch, and never with secrets. Building the
  PDFs in CI is fine.
- Ask before declaring a wall.
- Record pivotal ideas in `formal-workshop/docs/STRUCTURES.md`, and physics parallels in
  `formal-workshop/docs/PHYSICS-LINKS.md`.

## Where we stand (links already made, with formal backing)

Main sources for these: `formal-workshop/docs/STRUCTURES.md`, `PHYSICS-LINKS.md`, `CS-FRAMES.md`,
`REVIEW-2026-12-04.md`, `TAU-BOSONS-FERMIONS.md` (untracked, the owner's), `ETA-MONOID.md` and
`TAMAGAWA-DICTIONARY.md`.

**Tau bosons / zeta fermions: the entry point.**
- `Δ = η²⁴` is the bosonic string's partition function: 24 transverse oscillators.
- Lean has Ramanujan's `τ`, `τ(p)` from class numbers (`Hub/TauFromCurves`), and the 691 thread.
- Check the convention against the primon gas (Julia; Spector), where `ζ(s)` is the *bosonic* partition function
  and `ζ(s)/ζ(2s)` the fermionic one. Do this before writing anything public.

**Theta series as a partition function.**
- A theta series is a heat kernel summed over a lattice.
- Lean has:
  - `Θ_{E₈} = E₄`;
  - `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²` (Tau Ceti);
  - the monoidal law `Θ_{A⊕B} = Θ_A Θ_B` in every degree (`Siegel/Theta.lean`, `siegelTheta_orthSum`);
  - Poisson for theta constants in every genus (`Hub/ThetaPoisson`).
- `E₈⊕E₈` and `D₁₆⁺` have the same partition function up to genus 3 and differ at genus 4 (Schottky's `J`,
  `S46/Schottky`, `S47/SchottkyCusp`). These are the two heterotic lattices: a ready-made physics story.

**Mass gap, volume and counting.** The dictionary agreed in chat on 4 Dec 2026, to develop:
- **Volume** counts states. This takes in the Siegel mass and Tamagawa volume (the mass is a volume, not a
  physical mass), the Gauss circle problem, and Weyl's law.
- **The gap** is the minimal norm, or the first eigenvalue.
  - E₈ has minimal norm 2; Leech has 4, with no roots.
  - Selberg's `λ₁ ≥ 3/16` on `Γ\ℍ`, with `1/4` conjectured, is the honest spectral-gap statement.
- **The theta series** contains both. Its leading growth is the volume, and its first nonzero term is the gap.

**Black holes.**
- Dijkgraaf–Verlinde–Verlinde (1997): `1/Φ₁₀` counts dyonic black-hole microstates, with `Φ₁₀ = χ₁₀`.
- Lean has `χ₁₀` as a Maass lift and a Hecke eigenform at every prime (`Siegel/KohnenTen`, `Siegel/MaassLift`).

**Mixing of fields.**
- Rankin–Selberg `L(f ⊗ g)` is the L-function of the product.
- S69 (`S69/PsiLSeries`) is a complete worked case in Lean: the functional equation, sign `−1` and central zero
  for `L(ψ)` over `ℤ[ζ₁₂]`.

**Other threads.**
- Eta quotients form a graded monoid (`S69/EtaCharMul`).
- Dirichlet derivations: `D_log = −d/ds`.
- The toric shadow of geometric Langlands (`formal-workshop/docs/CS-S70-TORUS-LANGLANDS.md`). This note is where
  the name "Langlands" earns its place.

## Suggested first batch (confirm with the owner before starting)

1. **Note 20: theta as partition function.** Heat kernel ↔ `θ`, volume ↔ counting (Weyl), minimal norm ↔ gap.
   Worked on `E₈`, `E₈⊕E₈` against `D₁₆⁺` (Schottky in genus 4) and Leech. Asserting scripts for the exact counts.
2. **Note 21: tau bosons, zeta fermions.** Starts from familiar string and primon-gas formulas, with the
   convention checked, then leads into "mixing of fields" via Rankin–Selberg (S69).
3. **Note 22: the mass formula as averaging over vacua.** Siegel–Weil, with the meaning of "mass" stated
   correctly up front.
4. **Later:** the spectral gap (Selberg), black-hole entropy via `χ₁₀`, and the toric Langlands note.

For each note:
- name the Lean theorems it rests on;
- keep a grade on every claim;
- add new Lean in `formal-workshop` when a statement can be proved.

Ask the owner which note to start with, and whether to rename first.
