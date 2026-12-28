/-
Substrate.lean — Xu–Zhou refutation track, Workstream A (instance layer).

The bridge between the Model RB instance layer (XuZhouDefs.lean) and the
CSP substrate of the pinned Complexitylib stack:
`Cslib.Logic.PL.CSP` (Complexity/Logics/Propositional/CSP.lean, pin
242879e…, see LIBRARY-AUDIT.md §3a).  The substrate provides, over an
arbitrary domain `D`: `CSP.Satisfiable`, `CSP.modelCount`, and
`CSP.modelCount_pos_iff` — satisfiability iff the model count is positive,
which is exactly Williams' "decide by counting" step.

This file: the map `toCSP` from Model RB instances (k = 2) to substrate
instances, the proved correspondence of satisfiability, the solution count
defined through the substrate, and the decision-problem (KCSP) form.

Fidelity flags for this bridge are recorded in FIDELITY.md (substrate
notes S1–S4).  The sharpest: `CSP.modelCount` counts assignments on the
*occurring* variables only, while the paper's number of solutions counts
assignments on all n variables — see `solutionCount`.

Verification status: written against the pinned sources read directly
(Complexitylib checkout, December 28, 2026); not compile-checked on this
VM, where the pinned stack is not built (LIBRARY-AUDIT.md, method note).
-/

import XuZhouDefs
import Complexity.Logics.Propositional.CSP

namespace XuZhou

/-- Relation symbols for the substrate bridge: a binary relation on the
domain, given by its Bool-valued characteristic function.  The substrate
leaves relation symbols uninterpreted (a semantics `sem` is supplied
separately); here the symbol *is* the relation, and `binarySem` below is
its evaluation. -/
abbrev BinaryRel (d : ℕ) := Fin d → Fin d → Bool

/-- The semantics for binary relation symbols: evaluate the relation on a
two-element list of values.  Scopes in the image of `toCSP` always have
length 2, so the fallback case never arises for Model RB instances. -/
def binarySem {d : ℕ} (R : BinaryRel d) : List (Fin d) → Bool
  | [a, b] => R a b
  | _ => false

/-- A binary constraint of Model RB, as a substrate constraint: the
permitted set's characteristic function as the relation symbol, over the
scope list `[var₁, var₂]` (the paper's `Xi = (xi1, xi2)`). -/
def toCSPConstraint (P : RBParams2) (C : BinaryConstraint P) :
    Cslib.Logic.PL.Constraint (BinaryRel P.d) (Fin P.n) :=
  (fun a b => decide ((a, b) ∈ C.permitted), [C.var₁, C.var₂])

/-- A Model RB instance (k = 2), as a substrate CSP instance over
variables `Fin n` and domain `Fin d`: the list of its constraints, each
mapped by `toCSPConstraint`. -/
def toCSP (P : RBParams2) (I : RBInstance2 P) :
    Cslib.Logic.PL.CSP (BinaryRel P.d) (Fin P.n) :=
  List.ofFn (fun i => toCSPConstraint P (I.constraints i))

/-- The correspondence of satisfiability: the substrate's satisfiability
of the mapped instance is exactly the paper's satisfiability
(`Satisfiable2`, XuZhouDefs.lean).  The mapping is faithful for
satisfiability with no side conditions (FIDELITY.md, note S1). -/
theorem satisfiable2_iff_csp (P : RBParams2) (I : RBInstance2 P) :
    (toCSP P I).Satisfiable binarySem ↔ Satisfiable2 P I := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun i => ?_⟩
    have hmem : toCSPConstraint P (I.constraints i) ∈ toCSP P I :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have hσ' : ∀ c ∈ toCSP P I,
        Cslib.Logic.PL.Constraint.eval binarySem σ c = true := by
      have h := hσ
      simp only [Cslib.Logic.PL.CSP.eval, List.all_eq_true] at h
      exact h
    have hi := hσ' _ hmem
    simpa only [toCSPConstraint, Cslib.Logic.PL.Constraint.eval, binarySem,
      List.map_cons, List.map_nil, Satisfies2, decide_eq_true_eq] using hi
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    simp only [Cslib.Logic.PL.CSP.eval, List.all_eq_true]
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    have hi := hσ i
    show (decide ((σ (I.constraints i).var₁, σ (I.constraints i).var₂)
        ∈ (I.constraints i).permitted)) = true
    exact decide_eq_true_eq.mpr hi

/-- The number of solutions of a Model RB instance (k = 2), defined
through the substrate's model count of `toCSP`.

FIDELITY FLAG (FIDELITY.md, note S2): `CSP.modelCount` counts assignments
on the *occurring* variables of the instance only (each extended by
`default` outside them), whereas the paper's "number of solutions" — the
random variable `X` of Lemma 2.2, `X` = "the number of solutions of I" —
counts assignments `σ ∈ D1 × ⋯ × Dn` on all n variables.  The two counts
differ by the factor `d ^ (n − (toCSP P I).numVars)` (free choices for the
non-occurring variables); they agree iff every variable occurs in some
constraint.  For satisfiability the correspondence is exact, by
`solutionCount_pos_iff` — and satisfiability is all that Statement S
quantifies over.  Workstreams B/C, which count solutions, must use the
full-assignment count, not this one, wherever the actual number (rather
than its positivity) enters. -/
def solutionCount (P : RBParams2) (I : RBInstance2 P) : ℕ :=
  letI : Inhabited (Fin P.d) := ⟨⟨0, P.hd_pos⟩⟩
  (toCSP P I).modelCount binarySem

/-- Williams' decide-by-counting step, at the level of Model RB: the
solution count is positive iff the instance is satisfiable.  This is the
substrate's `CSP.modelCount_pos_iff` transported across
`satisfiable2_iff_csp`. -/
theorem solutionCount_pos_iff (P : RBParams2) (I : RBInstance2 P) :
    0 < solutionCount P I ↔ Satisfiable2 P I := by
  letI : Inhabited (Fin P.d) := ⟨⟨0, P.hd_pos⟩⟩
  have h : solutionCount P I = (toCSP P I).modelCount binarySem := rfl
  rw [h]
  exact Cslib.Logic.PL.CSP.modelCount_pos_iff.trans (satisfiable2_iff_csp P I)

/-- The decision-problem form: a mapped Model RB instance lies in the
substrate's bounded-arity CSP problem `KCSP 2` (all scopes of length
≤ 2, and satisfiable) iff it is satisfiable in the paper's sense. -/
theorem toCSP_mem_KCSP (P : RBParams2) (I : RBInstance2 P) :
    toCSP P I ∈ Cslib.Logic.PL.CSP.KCSP 2 binarySem ↔ Satisfiable2 P I := by
  constructor
  · intro h
    exact (satisfiable2_iff_csp P I).mp h.2
  · intro h
    refine ⟨?_, (satisfiable2_iff_csp P I).mpr h⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    simp [toCSPConstraint]

end XuZhou
