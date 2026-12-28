/-
Target.lean — Xu–Zhou refutation track, Workstream A (instance layer).

Statement S (SCOPING-MEMO.md §4) and Theorem 3.2 of Xu & Zhou,
"SAT Requires Exhaustive Search" (arXiv:2302.09512v9), over the
definitions of XuZhouDefs.lean.

## The cost-model fork — READ FIRST (FIDELITY.md, fork F8: OPEN)

The memo pins S as a statement about an "algorithm (Turing machine)".
Workstream B's library audit (LIBRARY-AUDIT.md §2c) established that the
pinned stack's proved-cost algorithmics live at the WordRAM instruction
level, and that the stack's WordRAM → Turing-machine bridge
(`Program.ComputesInTime.computableInO_of_width`) has overhead polynomial
*in the number of WordRAM steps* — so composing it naively turns a
WordRAM bound of d^{0.94n} into a TM bound with exponent ≥ 1 and does NOT
discharge a TM-level statement with c < 1.

Accordingly this file presents S in BOTH candidate formalizations, and
does not choose between them:

  (i)  `StatementS_stepCount` — the step-count / WordRAM level: an
       explicit procedure with a Lean-defined step count, the cost model
       the memo's §4 decision 2 describes, and the level at which the
       stack's verified-cost components (the WordRAM Strassen budget,
       LIBRARY-AUDIT.md §1b) are stated.
  (ii) `StatementS_TM` — the Turing-machine level: CSLib's
       `Turing.MultiTapeTM.DecidableInTimeAndSpace`, the natural
       statement form for S as literally pinned (audit §2a).

The choice between (i) and (ii) is a NAMED OPEN DECISION for Phoenix/Rob:
it changes what S claims relative to Theorem 3.2 as published.  Until it
is made, "Statement S" refers to the pinned wording (quoted above each
candidate), and each candidate carries its own form of Theorem 3.2 and a
proved correspondence (each correspondence is pure logic; the
mathematical content is the proof of S, which remains the track's
obligation and is marked as a placeholder where it belongs).

The paper's own §3 framing of "algorithm" is:

"In this paper, we view an algorithm as a finite formal system which is
defined by a finite set of symbols and inference rules. It is well known
that finite formal systems are stronger than algorithms (Turing machines)
because algorithms must be finite formal systems but finite formal
systems are not necessarily algorithms. Here we use finite formal systems
to solve CSP, i.e. determining if a CSP instance is satisfiable. We only
need to assume that this task is finished by dividing the original problem
into subproblems. Under this assumption, we have the following lemma."

The memo (§1.4 observation, §4) records why S is nevertheless stated for
algorithms in the standard sense: the paper's Corollary 3.3 ("SAT with N
Boolean variables cannot be solved in O(2cN) time for any constant
0 < c < 1") and its conclusion "It is well-known that SAT is NP-complete
[26], and so it follows that P ≠ NP" require Theorem 3.2 to be read as a
statement about algorithms (Turing machines).  See FIDELITY.md, fork F7.
-/

import XuZhouDefs
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

namespace XuZhou

/-! ## Candidate (i): the step-count / WordRAM level

Statement S (SCOPING-MEMO §4, quoted verbatim):

"There exists a constant c with 0 < c < 1 and an algorithm (Turing
machine) that, given any Model RB instance with k = 2 — n variables, each
with domain size d = n^α (α > 0 constant), m = rn ln d binary constraints
with permitted sets as defined in §2 of the paper — decides whether the
instance is satisfiable in time O(d^{cn})."

Formalized here with "algorithm" as an explicit procedure with a
Lean-defined step count and "time O(d^{cn})" as the bound of the memo's
§4, decision 2: steps ≤ d^{cn} · q(size of instance) for some fixed
polynomial q and all sufficiently large n.  This is the level of the
stack's step-count forms (CSLib's `TimeM`, Complexitylib's WordRAM
`Program.ComputesInTime`; LIBRARY-AUDIT.md §2b, §2d) and of its one
verified-cost matrix multiplication (the WordRAM Strassen program,
audit §1b). -/

/-- The size of an instance, in the cost model of SCOPING-MEMO §4: a
concrete table count — for each of the `m` constraints, its permitted set
as a `d × d` table, plus the `n` domain tables.  Any two reasonable
encodings of an instance are polynomially related, and the existential
polynomial factor `q` in `SolvesWithin` makes the statement invariant
across such choices (FIDELITY.md, fork F6). -/
def instanceSize (P : RBParams2) (I : RBInstance2 P) : ℕ :=
  I.m * P.d * P.d + P.n * P.d

/-- `q` is bounded by a polynomial (with natural-number coefficients):
`q s ≤ a · s^e + a` for some fixed `a, e` and all `s`. -/
def IsPolyBound (q : ℕ → ℕ) : Prop :=
  ∃ (a e : ℕ), ∀ s : ℕ, q s ≤ a * s ^ e + a

/-- A decision procedure for Model RB instances with k = 2, with an
explicit step-count function — the cost model of SCOPING-MEMO §4,
decision 2.  `run` decides satisfiability; `steps` is its Lean-defined
step count; `correct` is the requirement that it decides
satisfiability. -/
structure Decider where
  /-- The procedure: given the parameters and an instance, answer
  satisfiable (`true`) or unsatisfiable (`false`). -/
  run : ∀ (P : RBParams2), RBInstance2 P → Bool
  /-- The step count of the procedure on the given instance. -/
  steps : ∀ (P : RBParams2), RBInstance2 P → ℕ
  /-- The procedure decides satisfiability: its answer is `true` exactly
  on the satisfiable instances. -/
  correct : ∀ (P : RBParams2) (I : RBInstance2 P),
    run P I = true ↔ Satisfiable2 P I

/-- `A` solves Model RB (k = 2) in time `O(d^{c n})`, at the step-count
level: for some polynomial bound `q` and all sufficiently large `n`, the
step count on every instance is at most `d^{c n} · q(size of instance)`. -/
def SolvesWithin (A : Decider) (c : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, IsPolyBound q ∧
    ∃ N₀ : ℕ, ∀ (P : RBParams2) (I : RBInstance2 P), N₀ ≤ P.n →
      (A.steps P I : ℝ) ≤ (P.d : ℝ) ^ (c * (P.n : ℝ)) * q (instanceSize P I)

/-- **Statement S — candidate formalization (i), step-count level.**
The pinned wording is quoted in the section header above.  The instance
class is `RBInstance2`: the §2 definitions at k = 2, including the
symmetry requirement, with no space restriction and no restriction to
subdividing algorithms (SCOPING-MEMO §4, decision 1). -/
def StatementS_stepCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ A : Decider, SolvesWithin A c

/-- **Theorem 3.2 as published** (arXiv:2302.09512v9, §3, p. 9, quoted
verbatim):

"Theorem 3.2. Model RB cannot be solved in O(dcn ) time for any constant
0 < c < 1."

(exponents flattened in the paper's text layer: O(d^{cn}).)  Stated, at
the step-count level, as the negation claim it makes: for every constant
`0 < c < 1` and every decider, the `O(d^{cn})` bound of `SolvesWithin`
fails.  The theorem's statement carries no space restriction and no
restriction to subdividing algorithms; both enter the paper only through
the §3 framing and Lemma 3.1 (SCOPING-MEMO §1.2–§1.4). -/
def Theorem32_stepCount : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ A : Decider, ¬ SolvesWithin A c

/-- The correspondence, as the memo asserts ("Theorem 3.2 as published
asserts ¬S"): at the step-count level, Theorem 3.2 is exactly the
negation of Statement S.  Pure logic — no mathematical content — proved
here so that the correspondence is checked, not asserted. -/
theorem theorem32_stepCount_iff :
    Theorem32_stepCount ↔ ¬ StatementS_stepCount := by
  constructor
  · intro h hS
    obtain ⟨c, hc0, hc1, A, hA⟩ := hS
    exact h c hc0 hc1 A hA
  · intro h c hc0 hc1 A hA
    exact h ⟨c, hc0, hc1, A, hA⟩

/-- **The track's main obligation at the step-count level.**  A proof of
`StatementS_stepCount` is Outcome A of SCOPING-MEMO §4: Theorem 3.2 as
published is then false (in this candidate's reading), and the
Allender–Williams counterexample is machine-verified.  (If the proof work
instead shows that the counterexample fails against the instances and
bound exactly as published, that is Outcome B; the failing step is then
isolated in place of this proof.)

TODO (Workstream B — Williams' algorithm): supply the `Decider`.
Williams (2005), "A new algorithm for optimal 2-constraint satisfaction
and its implications", Theorem 2: the split-and-list algorithm that
counts the solutions of a general 2-CSP — an instance is satisfiable iff
its solution count is positive.  The substrate bridge is Substrate.lean:
`CSP.modelCount_pos_iff` is the decide-by-counting step, and
`satisfiable2_iff_csp` / `solutionCount_pos_iff` transport it to Model
RB.  (Caution, FIDELITY.md note S2: the counting must be of full
assignments; the substrate's `modelCount` counts occurring-variable
assignments.)

TODO (Workstream C — verified cost, step-count level): supply
`SolvesWithin A c` for the `Decider` of Workstream B, for an explicit
constant `c < 1`: the matrix-multiplication subroutine is the stack's
WordRAM Strassen program, whose proved budget is
`≤ (42p² + 240p + 178) · 7^k + 4k + 32` instructions
(`Cslib.Algorithms.WordRAM.Strassen.exec_budget_le`; LIBRARY-AUDIT.md
§1b), giving `c = (log₂ 7)/3 + ε < 1` at matrix dimension `≈ d^{n/3}`
(SCOPING-MEMO §4, decision 2).  The audit's open ends — input
preparation / output extraction for that program, and non-power-of-two
dimensions — are part of this TODO. -/
theorem statementS_stepCount_proof : StatementS_stepCount := by
  sorry

-- === TM SECTION BELOW (scratch checks may truncate here) ===

/-! ## Candidate (ii): the Turing-machine level

Statement S (SCOPING-MEMO §4, quoted verbatim):

"There exists a constant c with 0 < c < 1 and an algorithm (Turing
machine) that, given any Model RB instance with k = 2 — n variables, each
with domain size d = n^α (α > 0 constant), m = rn ln d binary constraints
with permitted sets as defined in §2 of the paper — decides whether the
instance is satisfiable in time O(d^{cn})."

Formalized here with "algorithm (Turing machine)" taken literally, via
CSLib's `Turing.MultiTapeTM.DecidableInTimeAndSpace` (LIBRARY-AUDIT.md
§2a): a set `L` decided by its Boolean indicator within input-indexed
bounds `t s`.  Two presentational facts are forced by the form and are
recorded in FIDELITY.md (fork F8):

* The machine's input is a string, so the language is over the
  *combinatorial data* of an instance (`RBData2`): the real parameters
  `α, r, p` of `RBParams2` describe the distribution an instance is drawn
  from, not the instance, and admit no encoding into `List Bool`.  The
  §2 parameter relations become existential conditions on the data
  (`IsModelRB`).
* The statement is relative to a fixed encoding `enc : RBData2 ↪
  List Bool`, an explicit parameter of `StatementS_TM`.  It is NOT
  existentially quantified: an embedding of the data could smuggle the
  answer into the string, so the track must fix one concrete standard
  encoding before this candidate can be discharged.  (The bounds below
  are input-indexed, as `DecidableInTimeAndSpace` requires, so they are
  stated per instance datum, not per string length.) -/

/-- The data of one binary constraint: two distinct variables and a
permitted set.  (The combinatorial content of `BinaryConstraint`,
without the ambient real parameters.) -/
structure BinaryConstraintData (n d : ℕ) where
  var₁ : Fin n
  var₂ : Fin n
  distinct : var₁ ≠ var₂
  permitted : Finset (Fin d × Fin d)

/-- The combinatorial data of a k = 2 Model RB instance: what a machine
receives as input. -/
structure RBData2 where
  /-- The number of variables. -/
  n : ℕ
  /-- The domain size. -/
  d : ℕ
  /-- The number of constraints. -/
  m : ℕ
  constraints : Fin m → BinaryConstraintData n d

/-- Satisfiability of instance data: some assignment meets every
constraint.  (The paper's definition, §2, at the level of data.) -/
def SatisfiableData (x : RBData2) : Prop :=
  ∃ σ : Fin x.n → Fin x.d, ∀ i,
    (σ (x.constraints i).var₁, σ (x.constraints i).var₂) ∈
      (x.constraints i).permitted

/-- The §2 Model RB conditions, as conditions on instance data: there are
constants `α > 0`, `r > 0`, `0 < p < 1` with `d = n^α`, `m = rn ln d`,
every permitted set of size `(1 − p)d²`, and the symmetry requirement —
each permitted set obtained from one common set `R` by a permutation of
one coordinate (the k = 2 form of §2's generation clause; fork F3). -/
def IsModelRB (x : RBData2) : Prop :=
  ∃ α r p : ℝ, 0 < α ∧ 0 < r ∧ 0 < p ∧ p < 1 ∧
    (x.d : ℝ) = (x.n : ℝ) ^ α ∧
    (x.m : ℝ) = r * (x.n : ℝ) * Real.log (x.d : ℝ) ∧
    (∀ i, ((x.constraints i).permitted.card : ℝ) = (1 - p) * (x.d : ℝ) ^ 2) ∧
    ∃ R : Finset (Fin x.d × Fin x.d),
      (R.card : ℝ) = (1 - p) * (x.d : ℝ) ^ 2 ∧
      ∀ i, ∃ π : Fin x.d ≃ Fin x.d,
        (x.constraints i).permitted = R.image (fun t => (π t.1, t.2)) ∨
        (x.constraints i).permitted = R.image (fun t => (t.1, π t.2))

/-- The language of the TM formalization: encodings of satisfiable
Model RB (k = 2) instance data. -/
def ModelRBLanguage : Set RBData2 :=
  {x | IsModelRB x ∧ SatisfiableData x}

/-- The data of a Model RB instance (XuZhouDefs.lean). -/
def RBInstance2.toData (P : RBParams2) (I : RBInstance2 P) : RBData2 where
  n := P.n
  d := P.d
  m := I.m
  constraints := fun i => ⟨(I.constraints i).var₁, (I.constraints i).var₂,
    (I.constraints i).distinct, (I.constraints i).permitted⟩

/-- The data of a Model RB instance satisfies the §2 conditions: the
parameters and fields of `RBParams2`/`RBInstance2` are the witnesses. -/
theorem RBInstance2.toData_isModelRB (P : RBParams2) (I : RBInstance2 P) :
    IsModelRB (RBInstance2.toData P I) := by
  refine ⟨P.α, P.r, P.p, P.hα, P.hr, P.hp0, P.hp1, P.hd, ?_, ?_, I.symmetry⟩
  · exact I.hm
  · intro i
    exact (I.constraints i).permitted_card

/-- Satisfiability of the data is the paper's satisfiability of the
instance (the two unfold to the same condition). -/
theorem RBInstance2.toData_satisfiable (P : RBParams2) (I : RBInstance2 P) :
    SatisfiableData (RBInstance2.toData P I) ↔ Satisfiable2 P I := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ⟩

/-- The size of instance data, by the same table count as
`instanceSize`. -/
def dataSize (x : RBData2) : ℕ :=
  x.m * x.d * x.d + x.n * x.d

/-- The time bound of the TM candidate: `⌈d^{c n} · q(size)⌉`, as an
input-indexed bound (a function of the instance datum), as
`DecidableInTimeAndSpace` requires. -/
noncomputable def tmTimeBound (c : ℝ) (q : ℕ → ℕ) (x : RBData2) : ℕ :=
  ⌈(x.d : ℝ) ^ (c * (x.n : ℝ)) * q (dataSize x)⌉₊

/-- The space bound of the TM candidate: the time bound plus the
instance size.  It is deliberately generous — i.e. it expresses no space
restriction beyond the time bound — because Theorem 3.2 as published has
no space condition (SCOPING-MEMO §4, decision 1).  The narrowed claim of
Xu & Zhou's reply, with its polynomial-space condition, is the different
statement S′ and is not formalized here. -/
noncomputable def tmSpaceBound (c : ℝ) (q : ℕ → ℕ) (x : RBData2) : ℕ :=
  tmTimeBound c q x + dataSize x

/-- **Statement S — candidate formalization (ii), Turing-machine level**,
relative to a fixed encoding `enc` of the instance data.  The pinned
wording is quoted in the section header above. -/
def StatementS_TM (enc : RBData2 ↪ List Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ q : ℕ → ℕ, IsPolyBound q ∧
    Turing.MultiTapeTM.DecidableInTimeAndSpace ModelRBLanguage enc
      (tmTimeBound c q) (tmSpaceBound c q)

/-- **Theorem 3.2 as published** (quoted verbatim above candidate (i)),
at the Turing-machine level: for every constant `0 < c < 1` and every
polynomial bound `q`, no machine decides the Model RB language within
the bounds of `StatementS_TM`. -/
def Theorem32_TM (enc : RBData2 ↪ List Bool) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ q : ℕ → ℕ, IsPolyBound q →
    ¬ Turing.MultiTapeTM.DecidableInTimeAndSpace ModelRBLanguage enc
      (tmTimeBound c q) (tmSpaceBound c q)

/-- The correspondence at the TM level: Theorem 3.2 is exactly the
negation of Statement S, in this candidate's reading.  Pure logic, as
with `theorem32_stepCount_iff`. -/
theorem theorem32_TM_iff (enc : RBData2 ↪ List Bool) :
    Theorem32_TM enc ↔ ¬ StatementS_TM enc := by
  constructor
  · intro h hS
    obtain ⟨c, hc0, hc1, q, hq, hA⟩ := hS
    exact h c hc0 hc1 q hq hA
  · intro h c hc0 hc1 q hq hA
    exact h ⟨c, hc0, hc1, q, hq, hA⟩

/- **The track's obligation at the TM level** is NOT stated as a
placeholder theorem, deliberately: `StatementS_TM` is relative to an
encoding, and for a wild embedding the statement can fail (an embedding
can make inputs unreadable within the bound, or smuggle structure into
the string), so a blanket `∀ enc` placeholder would assert something
false.  The obligations, in order, are:

TODO (Decision F8 — Phoenix/Rob): choose the cost model.  If (ii) is
chosen:
TODO (Encoding): fix ONE concrete standard encoding
`enc : RBData2 ↪ List Bool` (a serialization of the finite data; one
exists because `RBData2` is countable data), and restate the obligation
for that `enc`.
TODO (TM cost closure — LARGE, LIBRARY-AUDIT.md §2c): the stack's
WordRAM → TM bridge has overhead polynomial in the WordRAM step count,
which breaks the exponent `c < 1`; discharging this candidate needs a
direct TM accounting of Williams' algorithm, or a simulation tighter
than the stack's bridge. -/

end XuZhou
