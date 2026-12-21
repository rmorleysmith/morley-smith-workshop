# Central values and a Birch–Swinnerton-Dyer criterion for four families of quadratic twists

This repository holds one formalization in Lean 4 together with everything it imports: twelve
theorems about the quadratic twists of the elliptic curves 17a1, 73a1, 89b1 and 113a1 by $-q$,
for the primes $q \equiv 3 \pmod 4$ modulo which the conductor of the curve is not a square.

It is laid out as an entry for the [Palomar registry](https://palomar-registry.org): a statement
file, a proof file, a comparator configuration and a metadata file, all in
[`tau-track/TauTrack/BSDFamilies`](tau-track/TauTrack/BSDFamilies).

## The theorems

Let $E$ be one of the four curves and $N$ its conductor, which is prime. Let $q \equiv 3 \pmod 4$
be a prime with $N$ a nonsquare modulo $q$, and let $W$ be the twist of $E$ by $-q$. Let $B$ be
half the absolute value of a signed sum of the numbers of representations of $q$ by the integral
ternary quadratic forms listed in [`Challenge.lean`](tau-track/TauTrack/BSDFamilies/Challenge.lean).
The link between $B$ and the central value is Gross's formula for definite quaternion algebras
(B. H. Gross, *Heights and the special values of L-series*, CMS Conference Proceedings 7 (1987),
Propositions 6.4 and 11.2), specialised here to the four curves.

**Without hypotheses from the literature** (`unconditional17`, `unconditional73`,
`unconditional89`, `unconditional113`):

- $W$ has exactly two rational points, counting the point at infinity, and Mordell–Weil rank
  zero, and weak BSD holds for $W$;
- the Hasse–Weil series of $W$ has an entire continuation, and for every such continuation $F$
  the real part of $F(1)$ divided by the real period of a minimal equation is $B^2$;
- $B$ is odd, and the Tate–Shafarevich group of $W$ is finite of odd order;
- strong BSD for $W$ is equivalent to $\#\text{Ш}(W) = B^2$.

**Under four propositions from the literature** (`cited73`, `cited89`, `cited113` for $q \ge 5$;
`cited17` for $q \equiv 7 \pmod 8$; `cited17_of_ordinary` for $q \ge 5$ with 17a1 ordinary at
$q$): $\#\text{Ш}(W)$ divides $B^2$, and $B^2 = \#\text{Ш}(W) \cdot N^{\delta}$ for some
integer $\delta \ge 0$; strong BSD for $W$ holds exactly when $v_N(\#\text{Ш}(W)) = 2\,v_N(B)$;
and when $N$ does not divide $B$, $\#\text{Ш}(W) = B^2$ and strong BSD holds. The exponent
$\delta$ is not determined when $N$ divides $B$.

**Three single twists**, each under a subset of the four propositions: the twist of 17a1 by $-7$
has $\#\text{Ш} = 1$ (`member17_7`), the twist of 89b1 by $-23$ has $\#\text{Ш} = 9$
(`member89_23`), the twist of 17a1 by $-139$ has $\#\text{Ш} = 9$ (`member17_139`), and strong
BSD holds for each.

The four propositions are hypotheses of the theorems that use them, written out in full in the
statement file. They are not axioms.

| Proposition | Source |
|---|---|
| `KatoBound` | the bound of Kato, Perrin-Riou and Schneider, as Theorem 8.1 of Stein and Wuthrich, *Algorithms for the arithmetic of elliptic curves using Iwasawa theory*, Math. Comp. 82 (2013) |
| `OrdinaryFormula` | Skinner and Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014), Theorem 2(a) of the introduction |
| `SupersingularFormula` | Burungale, Skinner, Tian and Wan, *Zeta elements for elliptic curves and applications*, arXiv:2409.01350v2, Corollary 10.2 (preprint) |
| `AdditiveTwistFormula` | Banwait and Huang, *On the identification of elliptic curves that admit infinitely many twists satisfying the Birch–Swinnerton-Dyer conjecture*, arXiv:2601.16044v3, Proposition 2.9 (preprint) |

The statements of weak and strong BSD, of the Hasse–Weil series and of the Tate–Shafarevich
group follow the definitions of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), restated in the
statement file on Mathlib alone. The full account, with the forms, the signs and the reading of
each source, is in
[`tau-track/TauTrack/BSDFamilies/README.md`](tau-track/TauTrack/BSDFamilies/README.md).

## Layout

| Path | Content |
|---|---|
| [`tau-track/TauTrack/BSDFamilies`](tau-track/TauTrack/BSDFamilies) | `Challenge.lean` (the twelve statements, on Mathlib alone), `Solution.lean` (their proofs), `comparator.json`, `formalization.yaml`, and the notes on the bridges between the two vocabularies |
| [`tau-track/TauTrack/External`](tau-track/TauTrack/External) | the twelve theorems in the vocabulary of the library, with the record of their verification |
| `tau-track/TauTrack/…` | the modules the proof file imports |
| [`tau-track/TauTrack/BuildOrder`](tau-track/TauTrack/BuildOrder) | modules without declarations that fix a build order (see below) |
| [`tau-track/replay-check`](tau-track/replay-check) | why the Tau Ceti dependency is a fork: one proof, its cost in a kernel replay, and the change |
| [`scripts`](scripts) | `build_lanes.py` (the build order) and `entry_repo.py` (how this repository is written) |

## Checking

```bash
cd tau-track
```

```bash
lake exe cache get
```

```bash
lake comparator --config=TauTrack/BSDFamilies/comparator.json
```

The comparator builds the two files, checks that the twelve theorems of the proof file have the
statements of the statement file, checks that they depend on no axiom beyond `propext`,
`Quot.sound` and `Classical.choice`, and replays the proof file's export in Lean's kernel. It ends
with "Your solution is okay!".

## Dependencies

- Lean `4.37.0-rc1` (`tau-track/lean-toolchain`).
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti), at one commit on top of its tag
  `main-2026-12-01`, held in the fork
  [rmorleysmith/TauCeti](https://github.com/rmorleysmith/TauCeti/tree/fix/maximal-unramified-replay).
  The commit changes one proof and no statement, and is not in Tau Ceti itself;
  [`tau-track/replay-check/README.md`](tau-track/replay-check/README.md) gives the measurements.
- Mathlib, at the revision named in Tau Ceti's manifest.

## Build order

About a hundred modules hold between one and nine gigabytes each while Lean's kernel evaluates
their certificates, and most do not import one another, so a build with sixteen jobs would start
many of them at once. [`scripts/build_lanes.py`](scripts/build_lanes.py) arranges them in four
lanes, each compiled one module at a time: a module of a lane imports a gate module under
`TauTrack/BuildOrder/After`, which declares nothing and imports the preceding module of the lane
without re-exporting it. The gates change no declaration.

## Origin

The files are the import closure of the statement file and the proof file in the module-system
port of the [workshop](https://github.com/rmorleysmith/morley-smith-workshop), written here by
[`scripts/entry_repo.py`](scripts/entry_repo.py) with their paths and contents unchanged;
`tau-track/lakefile.toml` differs from the workshop's by one setting. The workshop holds the
development history, the notes and the other formalizations.

One document here, `tau-track/TauTrack/External/docs/verification.md`, is the record of
20 December 2026, made before the port and against Tau Ceti at its tag. It refers to the workshop
folder `tau-track/upstream-check`, which is not copied, because its Lean file is checked against
another project and is not a module.

## Authors and assistance

Richard Morley-Smith directed the project, chose its scope and specified the comparison targets.
The Lean code was written with AI assistants under that direction. ChatGPT (Codex) drafted the
statements and the metadata of this entry and wrote its bridges and proofs. Claude and Gemini
were used in the development of the library the entry rests on, and Claude carried out the port
to the module system, the build order and the change to the Tau Ceti proof.
[`formalization.yaml`](tau-track/TauTrack/BSDFamilies/formalization.yaml) records the same.

## Licence

Apache-2.0; see [`LICENSE`](LICENSE).
