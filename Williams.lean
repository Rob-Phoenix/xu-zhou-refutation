/-
Williams.lean — Xu–Zhou refutation track, Workstream B, Layer 0:
the Williams combinatorial core (pure counting; no cost).

F8 build, pass 2 (Dec 31, 2026), on Rob's decision for the
step-count / WordRAM route (status file, Dec 31, 2026): this file is
piece #1 of the build toward `statementS_stepCount_proof`
(Target.lean).  It supplies Layer 0 of the pass-1 layer map:

* L0.1 — the three-way split of the variable set `Fin n` into parts
  X, Y, Z of sizes `⌊n/3⌋` or `⌈n/3⌉`, with `D = d^{⌈n/3⌉}` bounding
  the number of partial assignments to any one part;
* L0.2 — the three pairwise-compatibility matrices `M`, `N`, `P`
  over ℤ, indexed by partial assignments;
* L0.3 — `fullCount`, the number of *full* assignments satisfying
  all constraints, and its positivity correspondence with
  `Satisfiable2`;
* L0.4 — the factorization
  `fullCount = Σ_{x,z} (M * N)[x,z] * P[x,z]`.

FIDELITY (note S2, the sharp one): `fullCount` counts assignments
`σ : Fin n → Fin d` on *all* n variables.  It is deliberately NOT
`Substrate.solutionCount`, whose substrate `modelCount` counts
assignments on the occurring variables only.  The matrix
factorization computes the full count, so the full count is what is
defined here.

Design note on L0.2 (the factor definitions).  Pass 1's map folds
each intra-part constraint into "any one incident factor" and asks
for the bookkeeping that every constraint is checked by exactly one
factor.  For 0/1-valued factors that bookkeeping is unnecessary, and
this file uses the equivalent covering form: `compatXY x y` is the
indicator that the joined assignment satisfies every constraint
whose two variables both lie in parts X ∪ Y, and similarly for the
other two factors.  Every binary constraint's scope lies in at most
two parts, so every constraint is checked by at least one factor
(`checks_cover`); a constraint checked by several factors evaluates
to the same condition in each, because the joined assignment's
values at its two variables do not depend on the remaining part
(the `satisfies2_joinAssign_checks*` agreement lemmas).  Hence the
product of the three indicators is the indicator of "σ is a
solution", which is all L0.4 uses.

Nothing in this file is a cost statement: `Decider` assembly
(Layer 2) and the cost closure (Layer 3) come later.  This file
contains no `sorry`.
-/

import XuZhouDefs

namespace XuZhou

/-! ## L0.1 — the three-way split -/

/-- The size of part X in the split of `Fin n`: `⌈n/3⌉`. -/
abbrev splitA (n : ℕ) : ℕ := (n + 2) / 3

/-- The size of part Y in the split of `Fin n`. -/
abbrev splitB (n : ℕ) : ℕ := (n + 1) / 3

/-- The size of part Z in the split of `Fin n`: `⌊n/3⌋`. -/
abbrev splitC (n : ℕ) : ℕ := n / 3

/-- The three parts exhaust the variable set. -/
theorem split_sum (n : ℕ) : splitA n + splitB n + splitC n = n := by
  show (n + 2) / 3 + (n + 1) / 3 + n / 3 = n
  omega

/-- Part Y is no larger than part X. -/
theorem splitB_le_splitA (n : ℕ) : splitB n ≤ splitA n := by
  show (n + 1) / 3 ≤ (n + 2) / 3
  omega

/-- Part Z is no larger than part X. -/
theorem splitC_le_splitA (n : ℕ) : splitC n ≤ splitA n := by
  show n / 3 ≤ (n + 2) / 3
  omega

/-- `D = d^{⌈n/3⌉}`: the bound on the number of partial assignments
to any one part (a part of size `a` has `d^a` partial assignments,
and every part has size at most `splitA n = ⌈n/3⌉`). -/
def splitBound (d n : ℕ) : ℕ := d ^ splitA n

/-- The number of partial assignments to part Y is at most `D`. -/
theorem splitBound_bound_B {d n : ℕ} (hd : 1 ≤ d) :
    d ^ splitB n ≤ splitBound d n :=
  Nat.pow_le_pow_right hd (splitB_le_splitA n)

/-- The number of partial assignments to part Z is at most `D`. -/
theorem splitBound_bound_C {d n : ℕ} (hd : 1 ≤ d) :
    d ^ splitC n ≤ splitBound d n :=
  Nat.pow_le_pow_right hd (splitC_le_splitA n)

/-- The split of the variable set, as an equiv between `Fin n` and
the sum of the three parts (X-parts first, then Y, then Z). -/
def splitEquiv (n : ℕ) :
    Fin n ≃ (Fin (splitA n) ⊕ Fin (splitB n)) ⊕ Fin (splitC n) :=
  (finCongr (split_sum n)).symm.trans
    (finSumFinEquiv.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (splitC n)))))

/-- Joining three partial assignments into one full assignment
along the split: a variable in part X takes its value from `x`, in
part Y from `y`, in part Z from `z`. -/
def joinAssign (P : RBParams2) (x : Fin (splitA P.n) → Fin P.d)
    (y : Fin (splitB P.n) → Fin P.d) (z : Fin (splitC P.n) → Fin P.d) :
    Assignment2 P :=
  fun v => Sum.elim (Sum.elim x y) z (splitEquiv P.n v)

/-- The restriction of a full assignment to part X. -/
def restrictA (P : RBParams2) (σ : Assignment2 P) :
    Fin (splitA P.n) → Fin P.d :=
  fun i => σ ((splitEquiv P.n).symm (Sum.inl (Sum.inl i)))

/-- The restriction of a full assignment to part Y. -/
def restrictB (P : RBParams2) (σ : Assignment2 P) :
    Fin (splitB P.n) → Fin P.d :=
  fun j => σ ((splitEquiv P.n).symm (Sum.inl (Sum.inr j)))

/-- The restriction of a full assignment to part Z. -/
def restrictC (P : RBParams2) (σ : Assignment2 P) :
    Fin (splitC P.n) → Fin P.d :=
  fun k => σ ((splitEquiv P.n).symm (Sum.inr k))

theorem joinAssign_inl_inl (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) (i : Fin (splitA P.n)) :
    joinAssign P x y z ((splitEquiv P.n).symm (Sum.inl (Sum.inl i))) = x i := by
  simp [joinAssign]

theorem joinAssign_inl_inr (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) (j : Fin (splitB P.n)) :
    joinAssign P x y z ((splitEquiv P.n).symm (Sum.inl (Sum.inr j))) = y j := by
  simp [joinAssign]

theorem joinAssign_inr (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) (k : Fin (splitC P.n)) :
    joinAssign P x y z ((splitEquiv P.n).symm (Sum.inr k)) = z k := by
  simp [joinAssign]

theorem restrictA_joinAssign (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) :
    restrictA P (joinAssign P x y z) = x := by
  funext i
  exact joinAssign_inl_inl P x y z i

theorem restrictB_joinAssign (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) :
    restrictB P (joinAssign P x y z) = y := by
  funext j
  exact joinAssign_inl_inr P x y z j

theorem restrictC_joinAssign (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) :
    restrictC P (joinAssign P x y z) = z := by
  funext k
  exact joinAssign_inr P x y z k

/-- Joining the three restrictions of a full assignment recovers
the assignment. -/
theorem joinAssign_restrict (P : RBParams2) (σ : Assignment2 P) :
    joinAssign P (restrictA P σ) (restrictB P σ) (restrictC P σ) = σ := by
  funext v
  rcases h : splitEquiv P.n v with (i | j) | k
  · have hv : (splitEquiv P.n).symm (Sum.inl (Sum.inl i)) = v := by
      rw [← h]
      exact Equiv.symm_apply_apply _ _
    simp [joinAssign, restrictA, h, hv]
  · have hv : (splitEquiv P.n).symm (Sum.inl (Sum.inr j)) = v := by
      rw [← h]
      exact Equiv.symm_apply_apply _ _
    simp [joinAssign, restrictB, h, hv]
  · have hv : (splitEquiv P.n).symm (Sum.inr k) = v := by
      rw [← h]
      exact Equiv.symm_apply_apply _ _
    simp [joinAssign, restrictC, h, hv]

/-- Full assignments are the same data as triples of partial
assignments, along the split. -/
def assignEquiv (P : RBParams2) : Assignment2 P ≃
    (Fin (splitA P.n) → Fin P.d) × (Fin (splitB P.n) → Fin P.d) ×
      (Fin (splitC P.n) → Fin P.d) where
  toFun σ := (restrictA P σ, restrictB P σ, restrictC P σ)
  invFun t := joinAssign P t.1 t.2.1 t.2.2
  left_inv σ := joinAssign_restrict P σ
  right_inv := by
    rintro ⟨x, y, z⟩
    exact Prod.ext (restrictA_joinAssign P x y z)
      (Prod.ext (restrictB_joinAssign P x y z) (restrictC_joinAssign P x y z))

/-! ## L0.2 — which factor checks a constraint -/

/-- A variable lies in parts X ∪ Y (i.e. not in part Z). -/
abbrev inXY (P : RBParams2) (v : Fin P.n) : Prop :=
  ∃ w : Fin (splitA P.n) ⊕ Fin (splitB P.n), splitEquiv P.n v = Sum.inl w

/-- A variable lies in parts X ∪ Z (i.e. not in part Y). -/
abbrev inXZ (P : RBParams2) (v : Fin P.n) : Prop :=
  (∃ i : Fin (splitA P.n), splitEquiv P.n v = Sum.inl (Sum.inl i)) ∨
    (∃ k : Fin (splitC P.n), splitEquiv P.n v = Sum.inr k)

/-- A variable lies in parts Y ∪ Z (i.e. not in part X). -/
abbrev inYZ (P : RBParams2) (v : Fin P.n) : Prop :=
  (∃ j : Fin (splitB P.n), splitEquiv P.n v = Sum.inl (Sum.inr j)) ∨
    (∃ k : Fin (splitC P.n), splitEquiv P.n v = Sum.inr k)

/-- The XY factor checks constraint `C`: both of its variables lie
in parts X ∪ Y. -/
abbrev checksXY (P : RBParams2) (C : BinaryConstraint P) : Prop :=
  inXY P C.var₁ ∧ inXY P C.var₂

/-- The XZ factor checks constraint `C`: both of its variables lie
in parts X ∪ Z. -/
abbrev checksXZ (P : RBParams2) (C : BinaryConstraint P) : Prop :=
  inXZ P C.var₁ ∧ inXZ P C.var₂

/-- The YZ factor checks constraint `C`: both of its variables lie
in parts Y ∪ Z. -/
abbrev checksYZ (P : RBParams2) (C : BinaryConstraint P) : Prop :=
  inYZ P C.var₁ ∧ inYZ P C.var₂

/-- Every constraint is checked by at least one factor: its two
variables occupy two of the three parts, and some pair of parts
covers both. -/
theorem checks_cover (P : RBParams2) (C : BinaryConstraint P) :
    checksXY P C ∨ checksXZ P C ∨ checksYZ P C := by
  rcases h1 : splitEquiv P.n C.var₁ with (i | j) | k <;>
    rcases h2 : splitEquiv P.n C.var₂ with (i' | j') | k'
  · exact Or.inl ⟨⟨Sum.inl i, h1⟩, ⟨Sum.inl i', h2⟩⟩
  · exact Or.inl ⟨⟨Sum.inl i, h1⟩, ⟨Sum.inr j', h2⟩⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨i, h1⟩, Or.inr ⟨k', h2⟩⟩)
  · exact Or.inl ⟨⟨Sum.inr j, h1⟩, ⟨Sum.inl i', h2⟩⟩
  · exact Or.inl ⟨⟨Sum.inr j, h1⟩, ⟨Sum.inr j', h2⟩⟩
  · exact Or.inr (Or.inr ⟨Or.inl ⟨j, h1⟩, Or.inr ⟨k', h2⟩⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ⟨k, h1⟩, Or.inl ⟨i', h2⟩⟩)
  · exact Or.inr (Or.inr ⟨Or.inr ⟨k, h1⟩, Or.inl ⟨j', h2⟩⟩)
  · exact Or.inr (Or.inr ⟨Or.inr ⟨k, h1⟩, Or.inr ⟨k', h2⟩⟩)

/-! ## Agreement: a checked constraint does not see the third part -/

/-- Satisfaction of a constraint depends only on the values at its
two variables. -/
theorem satisfies2_congr {P : RBParams2} {σ τ : Assignment2 P}
    {C : BinaryConstraint P} (h₁ : σ C.var₁ = τ C.var₁)
    (h₂ : σ C.var₂ = τ C.var₂) :
    Satisfies2 P σ C ↔ Satisfies2 P τ C := by
  simp only [Satisfies2, h₁, h₂]

/-- On a variable in X ∪ Y, the joined assignment does not depend
on the part-Z component. -/
theorem joinAssign_eq_of_inXY (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z z' : Fin (splitC P.n) → Fin P.d) {w : Fin P.n} (hw : inXY P w) :
    joinAssign P x y z w = joinAssign P x y z' w := by
  obtain ⟨⟨i | j⟩, hw'⟩ := hw
  · simp [joinAssign, hw']
  · simp [joinAssign, hw']

/-- On a variable in X ∪ Z, the joined assignment does not depend
on the part-Y component. -/
theorem joinAssign_eq_of_inXZ (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y y' : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) {w : Fin P.n} (hw : inXZ P w) :
    joinAssign P x y z w = joinAssign P x y' z w := by
  obtain (⟨i, hw'⟩ | ⟨k, hw'⟩) := hw
  · simp [joinAssign, hw']
  · simp [joinAssign, hw']

/-- On a variable in Y ∪ Z, the joined assignment does not depend
on the part-X component. -/
theorem joinAssign_eq_of_inYZ (P : RBParams2)
    (x x' : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) {w : Fin P.n} (hw : inYZ P w) :
    joinAssign P x y z w = joinAssign P x' y z w := by
  obtain (⟨j, hw'⟩ | ⟨k, hw'⟩) := hw
  · simp [joinAssign, hw']
  · simp [joinAssign, hw']

/-- A constraint checked by the XY factor has the same
satisfaction for every part-Z component of the joined
assignment. -/
theorem satisfies2_joinAssign_checksXY (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z z' : Fin (splitC P.n) → Fin P.d) (C : BinaryConstraint P)
    (hC : checksXY P C) :
    Satisfies2 P (joinAssign P x y z) C ↔
      Satisfies2 P (joinAssign P x y z') C :=
  satisfies2_congr (joinAssign_eq_of_inXY P x y z z' hC.1)
    (joinAssign_eq_of_inXY P x y z z' hC.2)

/-- A constraint checked by the XZ factor has the same
satisfaction for every part-Y component of the joined
assignment. -/
theorem satisfies2_joinAssign_checksXZ (P : RBParams2)
    (x : Fin (splitA P.n) → Fin P.d) (y y' : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) (C : BinaryConstraint P)
    (hC : checksXZ P C) :
    Satisfies2 P (joinAssign P x y z) C ↔
      Satisfies2 P (joinAssign P x y' z) C :=
  satisfies2_congr (joinAssign_eq_of_inXZ P x y y' z hC.1)
    (joinAssign_eq_of_inXZ P x y y' z hC.2)

/-- A constraint checked by the YZ factor has the same
satisfaction for every part-X component of the joined
assignment. -/
theorem satisfies2_joinAssign_checksYZ (P : RBParams2)
    (x x' : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) (C : BinaryConstraint P)
    (hC : checksYZ P C) :
    Satisfies2 P (joinAssign P x y z) C ↔
      Satisfies2 P (joinAssign P x' y z) C :=
  satisfies2_congr (joinAssign_eq_of_inYZ P x x' y z hC.1)
    (joinAssign_eq_of_inYZ P x x' y z hC.2)

/-! ## L0.2 — the compatibility factors -/

/-- A default partial assignment (constant `0`), used for the part
a factor does not see.  The factor's value does not depend on this
choice, by the agreement lemmas above. -/
def defaultPart (P : RBParams2) (a : ℕ) : Fin a → Fin P.d :=
  fun _ => ⟨0, P.hd_pos⟩

/-- The XY compatibility factor: `1` if the joined assignment
satisfies every constraint the XY factor checks, else `0`.  (The
part-Z component is the default; the value is independent of it,
by `satisfies2_joinAssign_checksXY`.) -/
open Classical in
def compatXY (P : RBParams2) (I : RBInstance2 P)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d) : ℤ :=
  if ∀ i : Fin I.m, checksXY P (I.constraints i) →
      Satisfies2 P (joinAssign P x y (defaultPart P (splitC P.n)))
        (I.constraints i)
    then 1 else 0

/-- The XZ compatibility factor. -/
open Classical in
def compatXZ (P : RBParams2) (I : RBInstance2 P)
    (x : Fin (splitA P.n) → Fin P.d) (z : Fin (splitC P.n) → Fin P.d) : ℤ :=
  if ∀ i : Fin I.m, checksXZ P (I.constraints i) →
      Satisfies2 P (joinAssign P x (defaultPart P (splitB P.n)) z)
        (I.constraints i)
    then 1 else 0

/-- The YZ compatibility factor. -/
open Classical in
def compatYZ (P : RBParams2) (I : RBInstance2 P)
    (y : Fin (splitB P.n) → Fin P.d) (z : Fin (splitC P.n) → Fin P.d) : ℤ :=
  if ∀ i : Fin I.m, checksYZ P (I.constraints i) →
      Satisfies2 P (joinAssign P (defaultPart P (splitA P.n)) y z)
        (I.constraints i)
    then 1 else 0

theorem compatXY_eq_one_iff {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {y : Fin (splitB P.n) → Fin P.d} :
    compatXY P I x y = 1 ↔ ∀ i : Fin I.m, checksXY P (I.constraints i) →
      Satisfies2 P (joinAssign P x y (defaultPart P (splitC P.n)))
        (I.constraints i) := by
  unfold compatXY
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

theorem compatXZ_eq_one_iff {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d} :
    compatXZ P I x z = 1 ↔ ∀ i : Fin I.m, checksXZ P (I.constraints i) →
      Satisfies2 P (joinAssign P x (defaultPart P (splitB P.n)) z)
        (I.constraints i) := by
  unfold compatXZ
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

theorem compatYZ_eq_one_iff {P : RBParams2} {I : RBInstance2 P}
    {y : Fin (splitB P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d} :
    compatYZ P I y z = 1 ↔ ∀ i : Fin I.m, checksYZ P (I.constraints i) →
      Satisfies2 P (joinAssign P (defaultPart P (splitA P.n)) y z)
        (I.constraints i) := by
  unfold compatYZ
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- The XY factor is `1` iff every constraint it checks is
satisfied by the joined assignment — with *any* part-Z component,
not just the default. -/
theorem compatXY_eq_one_iff_of_any_z {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {y : Fin (splitB P.n) → Fin P.d}
    (z : Fin (splitC P.n) → Fin P.d) :
    compatXY P I x y = 1 ↔ ∀ i : Fin I.m, checksXY P (I.constraints i) →
      Satisfies2 P (joinAssign P x y z) (I.constraints i) := by
  rw [compatXY_eq_one_iff]
  constructor
  · intro h i hi
    exact (satisfies2_joinAssign_checksXY P x y
      (defaultPart P (splitC P.n)) z (I.constraints i) hi).mp (h i hi)
  · intro h i hi
    exact (satisfies2_joinAssign_checksXY P x y z
      (defaultPart P (splitC P.n)) (I.constraints i) hi).mp (h i hi)

/-- The XZ factor is `1` iff every constraint it checks is
satisfied by the joined assignment — with *any* part-Y
component. -/
theorem compatXZ_eq_one_iff_of_any_y {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d}
    (y : Fin (splitB P.n) → Fin P.d) :
    compatXZ P I x z = 1 ↔ ∀ i : Fin I.m, checksXZ P (I.constraints i) →
      Satisfies2 P (joinAssign P x y z) (I.constraints i) := by
  rw [compatXZ_eq_one_iff]
  constructor
  · intro h i hi
    exact (satisfies2_joinAssign_checksXZ P x
      (defaultPart P (splitB P.n)) y z (I.constraints i) hi).mp (h i hi)
  · intro h i hi
    exact (satisfies2_joinAssign_checksXZ P x y
      (defaultPart P (splitB P.n)) z (I.constraints i) hi).mp (h i hi)

/-- The YZ factor is `1` iff every constraint it checks is
satisfied by the joined assignment — with *any* part-X
component. -/
theorem compatYZ_eq_one_iff_of_any_x {P : RBParams2} {I : RBInstance2 P}
    {y : Fin (splitB P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d}
    (x : Fin (splitA P.n) → Fin P.d) :
    compatYZ P I y z = 1 ↔ ∀ i : Fin I.m, checksYZ P (I.constraints i) →
      Satisfies2 P (joinAssign P x y z) (I.constraints i) := by
  rw [compatYZ_eq_one_iff]
  constructor
  · intro h i hi
    exact (satisfies2_joinAssign_checksYZ P
      (defaultPart P (splitA P.n)) x y z (I.constraints i) hi).mp (h i hi)
  · intro h i hi
    exact (satisfies2_joinAssign_checksYZ P x
      (defaultPart P (splitA P.n)) y z (I.constraints i) hi).mp (h i hi)

theorem compatXY_eq_zero_of {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {y : Fin (splitB P.n) → Fin P.d}
    (i : Fin I.m) (hi : checksXY P (I.constraints i))
    (h : ¬ Satisfies2 P (joinAssign P x y (defaultPart P (splitC P.n)))
      (I.constraints i)) :
    compatXY P I x y = 0 := by
  unfold compatXY
  split_ifs with hcon
  · exact absurd (hcon i hi) h
  · rfl

theorem compatXZ_eq_zero_of {P : RBParams2} {I : RBInstance2 P}
    {x : Fin (splitA P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d}
    (i : Fin I.m) (hi : checksXZ P (I.constraints i))
    (h : ¬ Satisfies2 P (joinAssign P x (defaultPart P (splitB P.n)) z)
      (I.constraints i)) :
    compatXZ P I x z = 0 := by
  unfold compatXZ
  split_ifs with hcon
  · exact absurd (hcon i hi) h
  · rfl

theorem compatYZ_eq_zero_of {P : RBParams2} {I : RBInstance2 P}
    {y : Fin (splitB P.n) → Fin P.d} {z : Fin (splitC P.n) → Fin P.d}
    (i : Fin I.m) (hi : checksYZ P (I.constraints i))
    (h : ¬ Satisfies2 P (joinAssign P (defaultPart P (splitA P.n)) y z)
      (I.constraints i)) :
    compatYZ P I y z = 0 := by
  unfold compatYZ
  split_ifs with hcon
  · exact absurd (hcon i hi) h
  · rfl

/-! ## L0.3 — the full count and its positivity -/

/-- The number of *full* assignments satisfying all constraints:
the cardinality of the set of solutions `σ : Fin n → Fin d`.

FIDELITY (note S2): this is the paper's number of solutions.  It is
NOT `Substrate.solutionCount`, which counts occurring-variable
assignments only. -/
open Classical in
noncomputable def fullCount (P : RBParams2) (I : RBInstance2 P) : ℕ :=
  (Finset.univ.filter (fun σ : Assignment2 P => IsSolution2 P I σ)).card

/-- The solution indicator of a full assignment, over ℤ. -/
open Classical in
noncomputable def solInd (P : RBParams2) (I : RBInstance2 P)
    (σ : Assignment2 P) : ℤ :=
  if IsSolution2 P I σ then 1 else 0

/-- **L0.3.**  The full count is positive iff the instance is
satisfiable. -/
theorem fullCount_pos_iff (P : RBParams2) (I : RBInstance2 P) :
    0 < fullCount P I ↔ Satisfiable2 P I := by
  unfold fullCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩

/-! ## L0.4 — the factorization -/

/-- The XY matrix `M` over ℤ, indexed by partial assignments. -/
def matM (P : RBParams2) (I : RBInstance2 P) :
    Matrix (Fin (splitA P.n) → Fin P.d) (Fin (splitB P.n) → Fin P.d) ℤ :=
  fun x y => compatXY P I x y

/-- The YZ matrix `N` over ℤ, indexed by partial assignments. -/
def matN (P : RBParams2) (I : RBInstance2 P) :
    Matrix (Fin (splitB P.n) → Fin P.d) (Fin (splitC P.n) → Fin P.d) ℤ :=
  fun y z => compatYZ P I y z

/-- The XZ matrix `P` over ℤ, indexed by partial assignments. -/
def matP (P : RBParams2) (I : RBInstance2 P) :
    Matrix (Fin (splitA P.n) → Fin P.d) (Fin (splitC P.n) → Fin P.d) ℤ :=
  fun x z => compatXZ P I x z

/-- The pointwise heart of L0.4: the solution indicator of a
joined assignment is the product of the three compatibility
indicators. -/
theorem ind_join_eq (P : RBParams2) (I : RBInstance2 P)
    (x : Fin (splitA P.n) → Fin P.d) (y : Fin (splitB P.n) → Fin P.d)
    (z : Fin (splitC P.n) → Fin P.d) :
    solInd P I (joinAssign P x y z) =
      compatXY P I x y * compatXZ P I x z * compatYZ P I y z := by
  by_cases hsol : IsSolution2 P I (joinAssign P x y z)
  · have h1 : solInd P I (joinAssign P x y z) = 1 := by
      unfold solInd
      exact if_pos hsol
    have hXY : compatXY P I x y = 1 := by
      rw [compatXY_eq_one_iff_of_any_z z]
      exact fun i _ => hsol i
    have hXZ : compatXZ P I x z = 1 := by
      rw [compatXZ_eq_one_iff_of_any_y y]
      exact fun i _ => hsol i
    have hYZ : compatYZ P I y z = 1 := by
      rw [compatYZ_eq_one_iff_of_any_x x]
      exact fun i _ => hsol i
    rw [h1, hXY, hXZ, hYZ, mul_one, mul_one]
  · have h0 : solInd P I (joinAssign P x y z) = 0 := by
      unfold solInd
      exact if_neg hsol
    obtain ⟨i, hi⟩ : ∃ i : Fin I.m,
        ¬ Satisfies2 P (joinAssign P x y z) (I.constraints i) := by
      by_contra hcon
      push_neg at hcon
      exact hsol hcon
    rcases checks_cover P (I.constraints i) with hc | hc | hc
    · have hz : compatXY P I x y = 0 := by
        refine compatXY_eq_zero_of i hc ?_
        intro hd
        exact hi ((satisfies2_joinAssign_checksXY P x y z
          (defaultPart P (splitC P.n)) (I.constraints i) hc).mpr hd)
      rw [h0, hz, zero_mul, zero_mul]
    · have hz : compatXZ P I x z = 0 := by
        refine compatXZ_eq_zero_of i hc ?_
        intro hd
        exact hi ((satisfies2_joinAssign_checksXZ P x
          (defaultPart P (splitB P.n)) y z (I.constraints i) hc).mp hd)
      rw [h0, hz, mul_zero, zero_mul]
    · have hz : compatYZ P I y z = 0 := by
        refine compatYZ_eq_zero_of i hc ?_
        intro hd
        exact hi ((satisfies2_joinAssign_checksYZ P x
          (defaultPart P (splitA P.n)) y z (I.constraints i) hc).mpr hd)
      rw [h0, hz, mul_zero]

/-- **L0.4.**  The full count factors through one matrix product:
`fullCount = Σ_{x,z} (M * N)[x,z] * P[x,z]`, over ℤ. -/
theorem fullCount_eq_factorization (P : RBParams2) (I : RBInstance2 P) :
    (fullCount P I : ℤ) =
      ∑ x, ∑ z, (matM P I * matN P I) x z * matP P I x z := by
  have step1 : (fullCount P I : ℤ) = ∑ σ : Assignment2 P, solInd P I σ := by
    unfold fullCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : IsSolution2 P I σ <;> simp [hσ, solInd]
  have step2 : (∑ σ : Assignment2 P, solInd P I σ) =
      ∑ x, ∑ y, ∑ z, solInd P I (joinAssign P x y z) := by
    rw [← (assignEquiv P).symm.sum_comp (fun σ : Assignment2 P => solInd P I σ)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
      (fun y _ => Finset.sum_congr rfl (fun z _ => ?_)))
    rfl
  have step3 : (∑ x, ∑ y, ∑ z, solInd P I (joinAssign P x y z)) =
      ∑ x, ∑ z, (matM P I * matN P I) x z * matP P I x z := by
    simp_rw [ind_join_eq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Matrix.mul_apply]
    show (∑ y, compatXY P I x y * compatXZ P I x z * compatYZ P I y z) =
      (∑ y, compatXY P I x y * compatYZ P I y z) * compatXZ P I x z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  exact step1.trans (step2.trans step3)

end XuZhou
