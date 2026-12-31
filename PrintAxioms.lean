/-
PrintAxioms.lean — Xu–Zhou refutation track, project-only check file
(not one of the three track files; it adds no theorems).

Compiled last in CI, after XuZhouDefs, Substrate, Williams, and
Target. Its
`#print axioms` output is the track's axiom report: every declaration
below must rest on no axioms beyond `propext`, `Classical.choice`, and
`Quot.sound`, with exactly one sanctioned exception —
`XuZhou.statementS_stepCount_proof`, which carries the track's single
sanctioned `sorry` (hence `sorryAx`) until Workstreams B/C supply its
proof. See README.md, "Acceptance bar".
-/

import XuZhouDefs
import Substrate
import Williams
import Target

-- Substrate.lean bridge theorems (proved; no sorryAx expected)
#print axioms XuZhou.satisfiable2_iff_csp
#print axioms XuZhou.solutionCount_pos_iff
#print axioms XuZhou.toCSP_mem_KCSP

-- Williams.lean Layer 0 theorems (proved; no sorryAx expected)
#print axioms XuZhou.fullCount_pos_iff
#print axioms XuZhou.fullCount_eq_factorization
#print axioms XuZhou.ind_join_eq
#print axioms XuZhou.checks_cover

-- Target.lean correspondence theorems (proved; no sorryAx expected)
#print axioms XuZhou.theorem32_stepCount_iff
#print axioms XuZhou.theorem32_TM_iff

-- The one sanctioned sorry (sorryAx expected until B/C land the proof)
#print axioms XuZhou.statementS_stepCount_proof
