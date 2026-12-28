/-
XuZhouDefs.lean — Xu–Zhou refutation track, Workstream A (instance layer).

Faithful Lean transcription of the Model RB definitions in §2 of
K. Xu & G. Zhou, "SAT Requires Exhaustive Search", arXiv:2302.09512v9
(journal version: Frontiers of Computer Science 19(12): 1912405 (2025)).

Controlling spec: ../SCOPING-MEMO.md.  Line-by-line fidelity record,
including every interpretation choice and fork: FIDELITY.md (same folder).

This file is transcription, not proof: it contains definitions only.
Quotations in comments are verbatim from arXiv:2302.09512v9, in plain-text
rendering (superscripts flattened, e.g. the paper's d^{cn} appears as dcn
in the paper's own HTML text layer).  Page numbers are the arXiv v9
pagination, as in the memo.
-/

import Mathlib

namespace XuZhou

/-! ## Parameters (§2, p. 2)

"A random instance I of Model RB consists of the following:
• A set of variables X = {x1 , ..., xn }: Each variable xi takes values from
its domain Di , and the domain size is |Di | = d, where d = n^α for
i = 1, ..., n, and α > 0 is a constant.
• A set of constraints C = {C1 , ..., Cm } (m = rn ln d, where r > 0 is a
constant): for each i = 1, ..., m, constraint Ci = (Xi , Ri ). Xi = (xi1 ,
xi2 , ..., xik ) (k ≥ 2 is a constant) is a sequence of k distinct variables
chosen uniformly at random without repetition from X . Ri is the permitted
set of tuples of values which are selected uniformly without repetition
from the subsets of Di1 × Di2 × · · · × Dik , and |Ri | = (1 − p)dk where
0 < p < 1 is a constant."

Reading notes (see FIDELITY.md): "rn ln d" is r · n · ln d (juxtaposition),
confirmed by the paper's own arithmetic in Lemma 2.2 (fork F2 note);
d = n^α and m = rn ln d are carried as real equalities, since d and m must
be natural numbers while n^α and rn ln d are real (forks F1, F2).
The generative clauses ("chosen uniformly at random ...") describe how
instances are drawn, not a property of an instance; the memo (§5) fixes
that Statement S quantifies over instances, so generation is recorded in
comments only and is not part of any type below.
-/

/-- The parameters of Model RB, as fixed by the two bullets of §2 quoted
above.  Each domain `Di` is identified with `Fin d` (FIDELITY.md,
representation note R1). -/
structure RBParams where
  /-- The number of variables: `X = {x1, ..., xn}`. -/
  n : ℕ
  /-- The common domain size: `|Di| = d`. -/
  d : ℕ
  /-- The arity: `k ≥ 2 is a constant`. -/
  k : ℕ
  /-- The domain-growth exponent: `d = n^α`, `α > 0 is a constant`. -/
  α : ℝ
  /-- The constraint-density constant: `m = rn ln d`, `r > 0 is a constant`. -/
  r : ℝ
  /-- The permitted-set constant: `|Ri| = (1 − p)d^k`, `0 < p < 1`. -/
  p : ℝ
  hn : 0 < n
  /-- `d = n^α`, as a real equality (fork F1). -/
  hd : (d : ℝ) = (n : ℝ) ^ α
  hα : 0 < α
  hk : 2 ≤ k
  hr : 0 < r
  hp0 : 0 < p
  hp1 : p < 1

/-- The number of constraints, `m = rn ln d`, as a real number. -/
noncomputable def constraintCount (P : RBParams) : ℝ :=
  P.r * P.n * Real.log P.d

/-- An assignment: `σ ∈ D1 × D2 × ⋯ × Dn` (§2), with each `Di` identified
with `Fin d`. -/
def Assignment (P : RBParams) := Fin P.n → Fin P.d

/-! ## Constraints and instances, general k (§2, p. 2) -/

/-- A single constraint `Ci = (Xi, Ri)`: `Xi` is "a sequence of k distinct
variables" (an injective scope) and `Ri` is "the permitted set of tuples of
values", with `|Ri| = (1 − p)d^k`. -/
structure RBConstraint (P : RBParams) where
  /-- `Xi = (xi1, xi2, ..., xik)`. -/
  scope : Fin P.k → Fin P.n
  /-- The variables of `Xi` are distinct. -/
  scope_injective : Function.Injective scope
  /-- `Ri`, a set of tuples over `Di1 × Di2 × ⋯ × Dik`. -/
  permitted : Finset (Fin P.k → Fin P.d)
  /-- `|Ri| = (1 − p)d^k`, as a real equality (the right side is real). -/
  permitted_card : (permitted.card : ℝ) = (1 - P.p) * (P.d : ℝ) ^ P.k

/-- A Model RB instance: "A set of constraints C = {C1, ..., Cm}", together
with the symmetry requirement of §2:

"In this paper, we have a symmetry requirement of the permitted set of each
constraint, and the m permitted sets will be generated in the following way.
Initially, we generate a symmetry set R which contains (1−p)d^k tuples of
values, then generate each permitted set Ri of the constraint Ci
(i=1,2,...,m) by running random permutations of domains of k−1 variables in
Xi based on R. [...] Through this method all Ri (i=1,...,m) are isomorphic
and every domain value of the variables share the same properties."

The `symmetry` field states the generation form: one common set `R`, and
for each constraint a set of `k − 1` scope positions whose domains are
permuted.  Which `k − 1` positions are permuted is not specified in the
paper (its example, for k = 2, permutes the first variable's domain); the
existential over the position set `T` records exactly what the text says
(fork F3). -/
structure RBInstance (P : RBParams) where
  /-- The number of constraints, `m`. -/
  m : ℕ
  /-- `m = rn ln d`, as a real equality (fork F2). -/
  hm : (m : ℝ) = constraintCount P
  /-- `C = {C1, ..., Cm}`, as an indexed family (note R2). -/
  constraints : Fin m → RBConstraint P
  /-- The symmetry requirement, as quoted above. -/
  symmetry : ∃ R : Finset (Fin P.k → Fin P.d),
    (R.card : ℝ) = (1 - P.p) * (P.d : ℝ) ^ P.k ∧
    ∀ i : Fin m, ∃ (T : Finset (Fin P.k)) (π : Fin P.k → (Fin P.d ≃ Fin P.d)),
      T.card = P.k - 1 ∧
      (constraints i).permitted =
        R.image (fun t j => if j ∈ T then π j (t j) else t j)

/-! ## Satisfaction, solutions, satisfiability (§2, p. 2)

"A constraint Ci=(Xi,Ri) is said to be satisfied by an assignment
σ∈D1×D2×⋯×Dn if the values assigned to Xi are in the set Ri. An assignment
σ is called a solution if it satisfies all the constraints. I is called
satisfiable if there exists a solution, and called unsatisfiable if there
is no solution."
-/

/-- `Ci` "is said to be satisfied by an assignment σ if the values assigned
to Xi are in the set Ri". -/
def Satisfies (P : RBParams) (σ : Assignment P) (C : RBConstraint P) : Prop :=
  (fun j => σ (C.scope j)) ∈ C.permitted

/-- "An assignment σ is called a solution if it satisfies all the
constraints." -/
def IsSolution (P : RBParams) (I : RBInstance P) (σ : Assignment P) : Prop :=
  ∀ i, Satisfies P σ (I.constraints i)

/-- "I is called satisfiable if there exists a solution". -/
def Satisfiable (P : RBParams) (I : RBInstance P) : Prop :=
  ∃ σ, IsSolution P I σ

/-! ## The k = 2 layer (§2, with k fixed to 2)

Theorem 3.2's proof and Statement S both concern the case k = 2 (memo §4:
"we will prove that Theorem 3.2 holds for Model RB with k = 2").  The
definitions above specialize: a scope is an ordered pair of distinct
variables, and a permitted set is a set of pairs. -/

/-- The parameters of Model RB with the arity fixed at `k = 2`; the fields
and conditions are those of `RBParams` with `k := 2`. -/
structure RBParams2 where
  n : ℕ
  d : ℕ
  α : ℝ
  r : ℝ
  p : ℝ
  hn : 0 < n
  hd : (d : ℝ) = (n : ℝ) ^ α
  hα : 0 < α
  hr : 0 < r
  hp0 : 0 < p
  hp1 : p < 1

/-- The domain size is positive: `d = n^α` with `n ≥ 1` and `α > 0`.
(Used wherever a default domain value is needed, e.g. the substrate's
model count in Substrate.lean.) -/
theorem RBParams2.hd_pos (P : RBParams2) : 0 < P.d := by
  have h : (0 : ℝ) < (P.d : ℝ) := by
    rw [P.hd]
    exact Real.rpow_pos_of_pos (by exact_mod_cast P.hn) P.α
  exact_mod_cast h

/-- `RBParams2` is `RBParams` at `k = 2`. -/
def RBParams2.toParams (P : RBParams2) : RBParams where
  n := P.n
  d := P.d
  k := 2
  α := P.α
  r := P.r
  p := P.p
  hn := P.hn
  hd := P.hd
  hα := P.hα
  hk := le_refl 2
  hr := P.hr
  hp0 := P.hp0
  hp1 := P.hp1

/-- The number of constraints at k = 2, `m = rn ln d`, as a real number. -/
noncomputable def constraintCount2 (P : RBParams2) : ℝ :=
  P.r * P.n * Real.log P.d

/-- An assignment at k = 2. -/
def Assignment2 (P : RBParams2) := Fin P.n → Fin P.d

/-- A binary constraint `Ci = (Xi, Ri)` with `Xi = (xi1, xi2)`, two distinct
variables, and `|Ri| = (1 − p)d^2`. -/
structure BinaryConstraint (P : RBParams2) where
  /-- The first variable of `Xi`. -/
  var₁ : Fin P.n
  /-- The second variable of `Xi`. -/
  var₂ : Fin P.n
  /-- The two variables are distinct ("a sequence of k distinct variables"). -/
  distinct : var₁ ≠ var₂
  /-- `Ri ⊆ Di1 × Di2`. -/
  permitted : Finset (Fin P.d × Fin P.d)
  /-- `|Ri| = (1 − p)d^2`. -/
  permitted_card : (permitted.card : ℝ) = (1 - P.p) * (P.d : ℝ) ^ 2

/-- A Model RB instance with k = 2: `m = rn ln d` binary constraints whose
permitted sets meet the symmetry requirement of §2.  At k = 2 the
generation clause reads: each `Ri` is obtained from one common symmetry
set `R` by "running random permutations of domains of k−1 variables" —
here, of one of the two variables.  The paper does not say which of the
two; its example permutes the first ("If we run a random permutation of
D1, e.g., f(1)=3,f(2)=1,f(3)=4,f(4)=2, then we get a permitted set
{(3,1),(3,2),(1,1),(1,2),(4,3),(4,4),(2,3),(2,4)}").  The `symmetry`
field therefore allows a permutation of either coordinate (fork F3). -/
structure RBInstance2 (P : RBParams2) where
  /-- The number of constraints, `m`. -/
  m : ℕ
  /-- `m = rn ln d`, as a real equality (fork F2). -/
  hm : (m : ℝ) = constraintCount2 P
  /-- `C = {C1, ..., Cm}`, as an indexed family (note R2). -/
  constraints : Fin m → BinaryConstraint P
  /-- The symmetry requirement, as quoted above, at k = 2. -/
  symmetry : ∃ R : Finset (Fin P.d × Fin P.d),
    (R.card : ℝ) = (1 - P.p) * (P.d : ℝ) ^ 2 ∧
    ∀ i : Fin m, ∃ π : Fin P.d ≃ Fin P.d,
      (constraints i).permitted = R.image (fun t => (π t.1, t.2)) ∨
      (constraints i).permitted = R.image (fun t => (t.1, π t.2))

/-- The uniform-degree property the paper attributes to the symmetry
requirement.  This is NOT stated in §2's generation text; it is asserted in
the proof of Theorem 2.5 (§2): "by the symmetry requirement, the degree of
each domain value of each variable is (1−p)d".  It is recorded here as a
separate, named property so that later workstreams may impose it
explicitly where the paper's argument uses it, without baking an unstated
condition into the definition of an instance (fork F4). -/
def SymmetrySetDegrees (P : RBParams2) (R : Finset (Fin P.d × Fin P.d)) : Prop :=
  (∀ a : Fin P.d, ((R.filter (fun t => t.1 = a)).card : ℝ) = (1 - P.p) * P.d) ∧
  (∀ b : Fin P.d, ((R.filter (fun t => t.2 = b)).card : ℝ) = (1 - P.p) * P.d)

/-- A binary constraint "is said to be satisfied by an assignment σ if the
values assigned to Xi are in the set Ri". -/
def Satisfies2 (P : RBParams2) (σ : Assignment2 P) (C : BinaryConstraint P) : Prop :=
  (σ C.var₁, σ C.var₂) ∈ C.permitted

/-- "An assignment σ is called a solution if it satisfies all the
constraints." -/
def IsSolution2 (P : RBParams2) (I : RBInstance2 P) (σ : Assignment2 P) : Prop :=
  ∀ i, Satisfies2 P σ (I.constraints i)

/-- "I is called satisfiable if there exists a solution". -/
def Satisfiable2 (P : RBParams2) (I : RBInstance2 P) : Prop :=
  ∃ σ, IsSolution2 P I σ

/-! ## The paper's parameter regime (§2) — recorded, not imposed

Theorem 2.1 (§2) defines the threshold `r_cr`:

"Theorem 2.1 ([1]). Let rcr = 1/(−ln(1−p)). If α > 1/k, 0 < p < 1 are two
constants and k, p satisfy the inequality k ≥ 1/(1−p)), then
lim_{n→∞} Pr[I is SAT] = 1 if r < r_cr, and = 0 if r > r_cr."

For its main construction the paper then fixes the parameters (§2):

"In the following we will present some properties of Model RB which are
important to prove our main theorems in the next section. From here on we
tacitly take r = rcr + δ/(n ln d), where δ = (ln 2)/(−ln(1−p)), and take
α > max{1, inf{α : ω < 0}, −2(100/99)^2 · ln(1−p)/k,
100 ln(1−p)/(k ln(1−p/3))}  (2.1)
where ω = 1 + α(1 − rcr·p·k)."

Neither Theorem 3.2's statement nor Statement S restricts the parameters
to this regime, so it is transcribed here as a standalone predicate and is
NOT a field of `RBInstance`/`RBInstance2` (fork F5). -/

/-- `rcr = 1/(−ln(1−p))` (Theorem 2.1). -/
noncomputable def criticalR (p : ℝ) : ℝ :=
  1 / (- Real.log (1 - p))

/-- The quantity `ω = 1 + α(1 − rcr·p·k)` of (2.1), as a function of the
candidate exponent `α`. -/
noncomputable def omegaOf (P : RBParams) (α : ℝ) : ℝ :=
  1 + α * (1 - criticalR P.p * P.p * P.k)

/-- The paper's tacit parameter regime: `r = rcr + δ/(n ln d)` with
`δ = (ln 2)/(−ln(1−p))`, and `α` exceeding each of the four terms of the
maximum in (2.1).  (`α > max{a,b,c,d}` is transcribed as the four strict
inequalities.) -/
def PaperRegime (P : RBParams) : Prop :=
  P.r = criticalR P.p
      + (Real.log 2 / (- Real.log (1 - P.p))) / ((P.n : ℝ) * Real.log P.d) ∧
  (1 : ℝ) < P.α ∧
  sInf {α' : ℝ | omegaOf P α' < 0} < P.α ∧
  -2 * ((100 : ℝ) / 99) ^ 2 * Real.log (1 - P.p) / P.k < P.α ∧
  100 * Real.log (1 - P.p) / ((P.k : ℝ) * Real.log (1 - P.p / 3)) < P.α

/-! ## Definition 2.1 (§2): self-unsatisfiable constraints

"Definition 2.1. Let I be a CSP instance. A constraint C is called a
self-unsatisfiable constraint if there exists an assignment under which C
is the only unsatisfied constraint in I. If variable x is contained in C,
then x is called a self-unsatisfiable variable. If I is unsatisfiable and
every variable is a self-unsatisfiable variable, then I is called a
self-unsatisfiable formula."

Transcribed for the k = 2 layer.  These are definitions of the paper's
proof machinery (used in Lemma 2.4), not of the instance class; they are
included so that the §2 definitions are complete. -/

/-- Definition 2.1: `C` "is called a self-unsatisfiable constraint if there
exists an assignment under which C is the only unsatisfied constraint
in I". -/
def SelfUnsatisfiableConstraint (P : RBParams2) (I : RBInstance2 P)
    (i : Fin I.m) : Prop :=
  ∃ σ : Assignment2 P,
    ¬ Satisfies2 P σ (I.constraints i) ∧
    ∀ j : Fin I.m, j ≠ i → Satisfies2 P σ (I.constraints j)

/-- Definition 2.1: "If variable x is contained in C, then x is called a
self-unsatisfiable variable." -/
def SelfUnsatisfiableVariable (P : RBParams2) (I : RBInstance2 P)
    (x : Fin P.n) : Prop :=
  ∃ i : Fin I.m, SelfUnsatisfiableConstraint P I i ∧
    (x = (I.constraints i).var₁ ∨ x = (I.constraints i).var₂)

/-- Definition 2.1: "If I is unsatisfiable and every variable is a
self-unsatisfiable variable, then I is called a self-unsatisfiable
formula." -/
def SelfUnsatisfiableFormula (P : RBParams2) (I : RBInstance2 P) : Prop :=
  ¬ Satisfiable2 P I ∧ ∀ x : Fin P.n, SelfUnsatisfiableVariable P I x

/-! ## Definition 2.2 (§2): symmetry mapping

"Definition 2.2. Consider a random instance I of Model RB with k=2. Assume
that C=(X,R) is a constraint of I and X=(x1,x2), then a symmetry mapping of
C is to change R by choosing u1,u2∈D1 (u1≠u2), v1,v2∈D2 (v1≠v2), where
(u1,v1),(u2,v2)∈R and (u1,v2),(u2,v1)∉R, and then exchanging u1 with u2."

Figure 1 of the paper confirms that the exchange acts on the first domain:
with R = {(1,1),(1,2),(2,1),(2,2),(3,3),(3,4),(4,3),(4,4)}, exchanging the
values 2 and 3 in D1 gives R = {(1,1),(1,2),(2,3),(2,4),(3,1),(3,2),(4,3),
(4,4)}. -/

/-- The permitted set after "exchanging u1 with u2" in the first domain:
`R` with `u₁` and `u₂` swapped in the first coordinate of every tuple. -/
def symmetryMapping (P : RBParams2) (u₁ u₂ : Fin P.d)
    (R : Finset (Fin P.d × Fin P.d)) : Finset (Fin P.d × Fin P.d) :=
  R.image (fun t => (Equiv.swap u₁ u₂ t.1, t.2))

/-- Definition 2.2: `R'` is obtained from the permitted set of `C` by a
symmetry mapping — there are `u1 ≠ u2` in the first domain and `v1 ≠ v2` in
the second with `(u1,v1), (u2,v2)` permitted, `(u1,v2), (u2,v1)` not
permitted, and `R'` is the result of exchanging `u1` with `u2`. -/
def IsSymmetryMapping (P : RBParams2) (C : BinaryConstraint P)
    (R' : Finset (Fin P.d × Fin P.d)) : Prop :=
  ∃ (u₁ u₂ v₁ v₂ : Fin P.d), u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
    (u₁, v₁) ∈ C.permitted ∧ (u₂, v₂) ∈ C.permitted ∧
    (u₁, v₂) ∉ C.permitted ∧ (u₂, v₁) ∉ C.permitted ∧
    R' = symmetryMapping P u₁ u₂ C.permitted

end XuZhou
