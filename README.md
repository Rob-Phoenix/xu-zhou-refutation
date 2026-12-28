# Xu–Zhou Refutation Track — Lean Project

Lean formalization for the Xu–Zhou refutation track (Phoenix LLC —
Research Team): Statement S and Theorem 3.2 of K. Xu & G. Zhou, "SAT
Requires Exhaustive Search" (arXiv:2302.09512v9), over a faithful
transcription of the paper's Model RB definitions, with the bridge to
the pinned stack's CSP substrate. Controlling documents, one folder up:
`SCOPING-MEMO.md` (the pinned target), `FIDELITY.md` in `../lean/`
(the line-by-line statement-fidelity record, including the OPEN
cost-model fork F8), and `LIBRARY-AUDIT.md` (Workstream B).

## Files

| File | Contents |
|---|---|
| `XuZhouDefs.lean` | Model RB definitions (§2 of the paper), general `k` and the pinned `k = 2` layer. Definitions only. |
| `Substrate.lean` | Bridge to Complexitylib's `Cslib.Logic.PL.CSP`: `toCSP`, proved satisfiability correspondence, solution count, KCSP form. |
| `Target.lean` | Statement S in both candidate formalizations — (i) step-count level (`StatementS_stepCount`), (ii) Turing-machine level (`StatementS_TM`) — each with its Theorem 3.2 form and a proved correspondence. Fork F8 (which candidate discharges S) is OPEN. |
| `PrintAxioms.lean` | Project-only check file (not a track file): `#print axioms` for the bridge and correspondence theorems and for the sanctioned-sorry placeholder. Its compile output is the axiom report. |

The three track files are byte-identical copies of `../lean/` (the
Workstream A originals); any fix discovered at build time is made here
and reported, never silently back-ported.

## Pins

Toolchain: **leanprover/lean4:v4.34.1** (`lean-toolchain`).

| Library | Pin | Repository |
|---|---|---|
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` | leanprover-community/mathlib4 |
| CSLib | `254e30e6d4299c51323aaeaf5f51a4763b375d4a` | leanprover/cslib |
| Complexitylib | `242879e6913ca3b29005f7c48536896983d2ad2f` | cslib-community/complexitylib |

The `require` lines in `lakefile.lean` are copied verbatim from the
host project `openai/math` at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`, whose lake-manifest resolves
exactly this stack (team reproduction record:
`track-b-work/reproduction-pin-2026-12-25.md`; the full manifest is
reproducible from
`https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lake-manifest.json`).
`lake-manifest.json` here records the three load-bearing pins above in
manifest form; the authoritative full transitive resolution is the host
project's manifest, which is what CI builds against (below).
Complexitylib's own lakefile requires CSLib at exactly `254e30e…`, so
the three pins are one consistent stack.

## Build route

CI is the build route (the pinned stack is not built on the team's VM).
`.github/workflows/build.yml`, modeled step-for-step on paper #2's
`build-paper2.yml`, clones `openai/math` at the pinned commit, restores
the build cache, installs the pinned toolchain, fetches the Mathlib
prebuilt cache, builds the two dependency modules the track files
import (`Complexity.Logics.Propositional.CSP`,
`Cslib.Computability.Machines.Turing.MultiTape.Deterministic`), then
compiles the three track files and `PrintAxioms.lean` in dependency
order and runs `leanchecker --fresh` on all four. Trigger:
`workflow_dispatch`.

## Acceptance bar

- Zero compile errors in all three track files (and `PrintAxioms.lean`)
  at the pins above.
- Exactly **one** sanctioned `sorry`: `statementS_stepCount_proof` in
  `Target.lean` — the placeholder for Statement S at the step-count
  level, with TODOs naming its suppliers (Workstream B: Williams'
  decider and its correctness, via the `Substrate.lean` bridge;
  Workstream C: the verified step-count bound). It stays sanctioned
  until B/C supply the proof; any *additional* sorry is a defect.
- `#print axioms` output (from `PrintAxioms.lean`, uploaded with every
  CI run) is reported for every listed declaration: the bridge and
  correspondence theorems must show no axioms beyond `propext`,
  `Classical.choice`, `Quot.sound` — in particular no `sorryAx`;
  `statementS_stepCount_proof` is expected to list `sorryAx` for
  exactly as long as the sanctioned sorry remains.
- `leanchecker --fresh` passes on all four modules.

This is a code-verification artifact only: it establishes what the Lean
kernel accepts about the formalized statements, and (per FIDELITY.md)
the formalization's fidelity to the paper's text is a separate,
documented question.
