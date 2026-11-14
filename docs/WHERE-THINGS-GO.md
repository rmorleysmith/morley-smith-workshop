# Where formal results go

Researched 27 October 2026 from each venue's own guidance (TauCeti and Lean Pool added the same day). Re-check before contributing; the
policies change.

| Venue | What belongs there | AI-assisted work | Fit for this work |
|---|---|---|---|
| **Your public results repository** | Every finished result, each with Challenge, Solution, comparator config and `formalization.yaml`; tagged releases with Zenodo DOIs | Your own policy: disclose in the README and each `formalization.yaml` | **Yes, always.** The home of record and the thing people cite. |
| **[Palomar registry](https://palomar-registry.org/how-to-submit)** | A verified record of a research-level result at a fixed commit | Must be described in the editorial narrative ("the role of AI and human review") | **Yes, for research-level results.** Requires a public repo, full 40-character commit SHA, module system, Challenge ≤ 1,000 lines importing only Lean core and Mathlib, comparator config, `formalization.yaml`, licence at repo root. |
| **[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md)** | *Statements* of open conjectures; proofs over 25–50 lines are hosted elsewhere and linked with `formal_proof`, preferably to a Palomar entry | No specific rule found; Google CLA required | **Yes, for statements.** The quasi-Riemann statement in `fugue-formal/contributions/` fits. |
| **[Mathlib](https://leanprover-community.github.io/contribute/index.html)** | General, reusable mathematics at Mathlib's standard of generality and style, usually as small PRs after discussion on Zulip | Must be disclosed in the PR and labelled `LLM-generated`; comments must be in your own words; "code written by an AI without the supervision of a Lean subject expert fails to meet that bar by a large margin" | **Later, with a co-author.** Good candidates exist (Jacobi's two-square theorem, `L(1, χ₋₄) = π/4`, vanishing at elliptic points), but Mathlib expects contributors to understand and defend every line. The usual route is to find a Lean-experienced collaborator on Zulip. |
| **[Physlib](https://github.com/leanprover-community/physlib)** | Mainstream physics, with physics-based documentation; `PhyslibAlpha` has a lighter "one-look" review | Welcomed under [AI-POLICY.md](https://github.com/leanprover-community/physlib/blob/master/AI-POLICY.md): a human vouches for every statement, verifies every reference personally, and all communication with reviewers is by humans | **Possibly, for mainstream physics only.** Recent research (such as gravity from entropy) is outside "mainstream"; the matrix and Klein–Gordon lemmas might fit `PhyslibAlpha`. |
| **[TauCeti](https://github.com/TauCetiProject/TauCeti)** | A large library downstream of Mathlib (Lean FRO and Mathlib Initiative): code written by AIs, roadmaps written and reviewed by humans in [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap) | Required: the code is AI-written by design; humans direct through roadmaps and raise issues | **Yes, as a dependency and as a place to direct work.** Already has Hecke operators at every level, Mordell's theorem for Δ, Sturm bounds at every level, newforms (see `ROADMAP.md`). **Checked 14 Nov 2026:** `TauCetiRoadmap/CONTRIBUTING.md` says a roadmap for work already formalized is welcome (own repository as a cited source, written so it can be implemented fresh; state which AI models helped; discussion on the Lean Zulip, which the owner writes). Siegel modular forms are not on a roadmap: `ThetaSeries` lists Siegel and Jacobi theta series as out of scope; no hits for Eichler–Shimura (five phrases searched, not every roadmap read). Candidate roadmap from this workshop: Siegel modular forms, once the Fourier expansion (S4) is done. |
| **[Lean Pool](https://github.com/Vilin97/lean-pool)** | An arXiv-like archive of independent formalisation projects, human- or AI-written | Accepted | **Possibly**, as an extra listing for the public results repository. Not yet researched in detail. |
| **[Reservoir](https://reservoir.lean-lang.org/inclusion-criteria)** | The Lean package index | n/a | **Automatic** once a repo is public, has `lake-manifest.json` at the root, an OSI licence detected by GitHub, and at least 2 stars. |

## Rules that apply everywhere

- Never let an AI write your comments on GitHub or Zulip, or talk to reviewers for you. Mathlib
  and Physlib both prohibit it.
- Say plainly how AI was used, in the PR description or `formalization.yaml`.
- Check every bibliographic reference yourself.
- Only submit what you can explain. A clean Lean build proves what was written; you vouch that
  it is what was meant.

## Models for the public repository

- [FrenzyMath/FormalPantheon](https://github.com/frenzymath/FormalPantheon): a long-term archive
  of results, one folder per result, each with its own `Comparator/` (Challenge, Solution,
  config) and README.
- [pitmonticone/LeanProject](https://github.com/pitmonticone/LeanProject): the standard
  template for a single larger project, with a blueprint website, API docs and release workflows.
