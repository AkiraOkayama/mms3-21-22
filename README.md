# A readable proof of the 21/22 maximin share guarantee for three agents, formalised end to end in Lean 4

Repository: <https://github.com/AkiraOkayama/mms3-21-22>

Lean 4 + Mathlib formalisation, with a short note, of a readable proof that every instance
with three agents and non-negative additive valuations over a finite set of indivisible
goods has an allocation giving every agent at least 21/22 of her maximin share (MMS).
This is a sequel to the hand-verifiable proof of the Feige–Norkin 11/12 bound
([mms3-11-12](https://github.com/AkiraOkayama/mms3-11-12),
doi:10.5281/zenodo.25362726), whose definitions and reduction lemmas it reuses unchanged.

**No new bound is claimed.** The value 21/22 is due to LoopGT (C. Zhao, "LoopGT: A
Discovery Loop for Game Theory Research", arXiv:2612.20956, §3.2): its first solution
reduced the shortfall to 1/22 and a later one to 1/25, and its Lean development proves
21/22 (`MmsThreeAgentsGoodsUpper1Over22`) with a case tree found by computer search.

The proof in the note (`paper/mms3-21-22.tex`) consists of a cut rule, a gap lemma, an
inclusion–exclusion step that selects a pair of agents (a "G pair"), and an exchange of the
two owners of that pair. Every step, including one finite numerical lemma (Lemma 3), has a
written proof in the note that can be checked by hand, and the Lean development follows these
proofs: Lemma 3 is
formalised by the same case analysis (`lemma3_core`), every leaf closed by `linarith`. As
far as we know, this is the first proof of a three-agent MMS guarantee above 11/12 without
computer-found case analysis. The note also shows that the argument stops exactly at 21/22
(Proposition 4, formalised in `Tight.lean`).

## Main statements

Each row maps a Lean declaration to the mathematical statement it formalises. The Lean
statement (the type of the theorem) is the claim; proofs are checked by the Lean kernel.
All declarations are in the namespace `FairDivision.Alpha3.R2122`.

| # | Statement | Lean declaration | Module |
|---|---|---|---|
| 1 | Theorem 1 of the note: three agents, non-negative additive valuations `v i` on a finite type `G` of goods; some allocation gives every agent `i` at least `21/22 · mms (v i)` | `mms_three_21_22` | `FairDivision.Alpha3.R2122.End` |
| 2 | Theorem 2: if every agent `k` has a partition into three bundles each worth `q + 1` to her, and every allocation leaves some agent below `q`, then `q > 21` | `stuck_gt21` | `FairDivision.Alpha3.R2122.Core` |
| 3 | Theorem 3: owners `r` (rows) and `c` (columns) with bundles worth `q + 1`, a third agent `t` known through her total `3q + 3`, the rejections of F2, the cut rule and the G condition (`t` rejects `C₀ \ R₀`) force `q > 21` | `Pair.gt21` | `FairDivision.Alpha3.R2122.Core` |
| 4 | Lemma 2(c): some pair of agents is a G pair | `gpair` | `FairDivision.Alpha3.R2122.Core` |
| 5 | Lemma 3 (numerical lemma; hand proof, formalised as `lemma3_core`): if the numbers satisfy the grid facts (1)–(5) and row 0 is middle, then `q > 21` (`lemma3a` for `p₁ < p₂`, `lemma3b` for `p₂ < p₁`) | `lemma3a`, `lemma3b` | `FairDivision.Alpha3.R2122.Lemma3` |
| 6 | Lemma 4: for `q ≤ 21` one cell of row 0 lies below both `p₁` and `p₂` | `rowSmall` | `FairDivision.Alpha3.R2122.Lemma3` |
| 7 | Proposition 4(b): for every `q > 21` the nine-cell example satisfies all hypotheses of row 3, so the constant 21 there is best possible | `Tight.tight_pair` | `FairDivision.Alpha3.R2122.Tight` |
| 8 | Proposition 4(a): in every allocation of the nine cells, `r` or `c` gets at most `21`, or `t` gets weight at most `4` (kernel computation over all 3⁹ allocations) | `Tight.stuck_nat` | `FairDivision.Alpha3.R2122.Tight` |
| 9 | Proposition 4(a), scaled: for every `q > 21` the example is stuck at `q` | `Tight.tight_stuck` | `FairDivision.Alpha3.R2122.Tight` |
| 10 | Proposition 4(c): at `q = 21` some allocation gives every agent at least `21` | `Tight.tight_at_21` | `FairDivision.Alpha3.R2122.Tight` |
| 11 | Proposition 4(d): for `q > 12` every partition has a bundle worth less than `q` to `t` (so `t`'s MMS is below `q`) | `Tight.tight_t_rej` | `FairDivision.Alpha3.R2122.Tight` |

Definitions used by the statements (in `FairDivision/Alpha3/Basic.lean`,
`FairDivision/Alpha3/MMS.lean` and `FairDivision/Alpha3/R2122/Core.lean`):

| Concept | Lean declaration | Meaning |
|---|---|---|
| Agents | `Fin 3` | |
| Allocation | `Allocation G` | a map `G → Fin 3` (owner of each good); bundles may be empty |
| Valuations | `Values G` | `Fin 3 → G → ℝ`, one valuation per agent |
| Bundle of an agent | `items q a` | goods `g` with `q g = a` |
| Value | `value f B` | `∑ g ∈ B, f g` (additive) |
| Maximin share | `mms f` | maximum over all `q : Allocation G` of the least of the three bundle values `value f (items q r)` |
| Cut rule | `CutRule w q` | for distinct agents `a, b, c` and disjoint `S, T`: `a` gets `< q` on `S`, or `b` on `T`, or `c` on the rest |
| Pair | `Pair w q r c t pR pC` | rows `items pR i` worth `q + 1` to `r`, columns `items pC j` worth `q + 1` to `c`, `t`'s total `3q + 3`; `c, t` value rows `1, 2` below `q`; `r, t` value columns `1, 2` below `q` |

### What is and is not formalised

- Formalised: Theorems 1–3, all lemmas of the note, the reduction from arbitrary instances
  (zero shares, per-bundle rescaling, reused from the 11/12 release), and Proposition 4
  (the nine-cell example; part (a) by a kernel computation over all 3⁹ allocations).
- Not formalised: Remark 1 of the note (that Feige and Norkin's Proposition 13 instance,
  scaled, satisfies hypotheses (i)–(iii) of Theorem 3 for every `q > 11`, so the G
  condition is needed to pass 11/12), and the exact values in Proposition 4(c), (d)
  (Lean proves that the values in (c) are at least 21 and the upper bound in (d)).
- Lemma 3 is formalised by its hand proof (`lemma3_core`, Cases I, II.1, II.2.a, II.2.b and
  their mirrors). An earlier draft used computer-found case trees (59 and 64 leaves); they
  are not in this release.

### Status

**Proofs machine-checked in Lean; AI cross-reviewed (two independent reviews); neither the written proof nor the Lean statements have yet been checked by a human.**

- The proofs are machine-checked in Lean 4 (see Axioms below).
- The note was reviewed by two independent AI systems; their points were applied. The hand
  proof of Lemma 3 grew out of one of these reviews and was checked step by step in exact
  arithmetic before it was formalised.
- **Neither the written proof in the note nor the Lean statements have yet been checked by
  a human.** Until they are, they should be read as AI-written.
- AI assistance was used in the discovery of the proof, in writing it, in the
  formalisation and in drafting the note.

## How to build

Requirements: [elan](https://github.com/leanprover/elan) (installs the Lean version
pinned in `lean-toolchain`) and git.

```sh
lake exe cache get      # download prebuilt Mathlib (pinned in lake-manifest.json)
lake build              # checks every module of this repository
lake env lean Audit.lean
```

`Audit.lean` prints the statement (`#check`) and the axioms (`#print axioms`) of each
listed theorem.

- Lean: see `lean-toolchain` (`leanprover/lean4:v4.36.0`)
- Mathlib: see `lake-manifest.json` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

After the Mathlib cache is in place, building the nine modules from a clean clone takes
about 5 minutes on a desktop machine with `LEAN_NUM_THREADS=2` (peak memory about
2.2 GB); most of it is the kernel computation over the 3⁹ allocations in `Tight.lean`.
Linter warnings (style, deprecations, the module system) are expected and harmless.

## Axioms

Every theorem in `Audit.lean` depends only on the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide` in this
repository (`Tight.lean` uses `decide +kernel`, which is checked by the kernel).

## Files

| Path | Content |
|---|---|
| `FairDivision/Alpha3/Basic.lean`, `MMS.lean`, `Merge.lean`, `FNShort.lean`, `FNEnd.lean` | unchanged from mms3-11-12 v1.0.0: definitions, the maximin share, and the reduction lemmas (`bundleScale`, `cut_choose_exact`, ...) |
| `FairDivision/Alpha3/R2122/Lemma3.lean` | Lemma 3 (hand proof, `lemma3_core`) and Lemma 4 |
| `FairDivision/Alpha3/R2122/Core.lean` | F1, F2, Lemmas 1, 2, 5, the grid facts, Theorems 2 and 3 |
| `FairDivision/Alpha3/R2122/End.lean` | Theorem 1 (reduction from arbitrary instances) |
| `FairDivision/Alpha3/R2122/Tight.lean` | Proposition 4 (the nine-cell example) |
| `FairDivision.lean` | root module |
| `Audit.lean` | `#check` and `#print axioms` for the main theorems |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | pinned build configuration |
| `MANIFEST.json` | SHA-256 of every other file of the release |
| `paper/mms3-21-22.tex` | the note (LaTeX; build with `pdflatex` twice) |
| `LICENSE`, `CITATION.cff`, `.zenodo.json` | license and citation metadata |

The Lean files were extracted from a larger private development; `MANIFEST.json`
records the source commit.

## Changelog

- v1.0.1: wording of abstract and status; mathematics and Lean unchanged. ("Every step is
  proved by hand" became "every step has a written proof that can be checked by hand"; the
  status now says that neither the written proof nor the Lean statements have yet been
  checked by a human.)
- v1.0.0 (2026-12-19): first release.

## Citation

If you use this code, please cite LoopGT (arXiv:2612.20956) for the 21/22 value and this
software release:

- Akira Okayama, *A readable proof of the 21/22 maximin share guarantee for three agents,
  formalised end to end in Lean 4*, version 1.0.1, 2026. Software.
  https://github.com/AkiraOkayama/mms3-21-22. doi:10.5281/zenodo.25403145 (all versions;
  each version also has its own DOI, v1.0.0: doi:10.5281/zenodo.25403146).

See `CITATION.cff` for machine-readable metadata.

## License

Copyright 2026 Akira Okayama.
Code and the note in `paper/`: Apache License 2.0. See `LICENSE`.
