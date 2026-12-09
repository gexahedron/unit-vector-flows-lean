module

public import JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.DiscPotential

/-!
# The complete original minimal-area stage evaluation fibre

The original one-marked round-disc evaluation fibre, summed over all full
relative classes of total native degree one, is parametrized by an actual
inactive dart and one of its two hemispheres. The physical area theorem
identifies this condition with area `2π` on every actual representative.

The finite parametrization uses the original quotient in each full class,
the actual support theorem and the classwise evaluation homeomorphisms.
It does not replace the original classes by their degree vectors and does
not identify native determinant Maslov with twice the total degree.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The complete original conformal evaluation fibre over every full
integral stage-disc class with total native degree one. -/
@[expose] def GraphStageDegreeOneEvaluationFiber (s : Finset E) (p : edgeStage s) :=
  Σ B : {B : DiscClass (edgeStage s) // ∑ a : E, stageDegrees s B a = 1},
    DiscEvaluationFiber (potentialProductStructure (Dart E)) B.val p

/-- The actual marked hemisphere section in its full integral class,
indexed by the unreplaced physical dart and hemisphere. -/
def graphStageDegreeOneFibreSection (s : Finset E) (p : edgeStage s)
    (a : StageEquatorDart s × Bool) : GraphStageDegreeOneEvaluationFiber s p :=
  ⟨⟨graphStageDiscClass s a.1.val.1 a.1.property a.1.val.2 a.2 p,
      graphStageDiscClass_sum_stageDegrees s a.1.val.1 a.1.property a.1.val.2 a.2 p⟩,
    (graphStageClassFibreUnique s a.1.val.1 a.1.property a.1.val.2 a.2 p p).default⟩

/-- Distinct actual darts or hemispheres give distinct members of the
original full-class evaluation fibre. -/
theorem graphStageDegreeOneFibreSection_injective (s : Finset E) (p : edgeStage s) :
    Function.Injective (graphStageDegreeOneFibreSection s p) := by
  intro a c h
  have hc := congrArg (fun u : GraphStageDegreeOneEvaluationFiber s p ↦ u.1.val) h
  change graphStageDiscClass s a.1.val.1 a.1.property a.1.val.2 a.2 p =
    graphStageDiscClass s c.1.val.1 c.1.property c.1.val.2 c.2 p at hc
  obtain ⟨he, hb, hk⟩ := (graphStageDiscClass_eq_iff s a.1.val.1 c.1.val.1
    a.1.property c.1.property a.1.val.2 a.2 c.1.val.2 c.2 p).1 hc
  exact Prod.ext (Subtype.ext (Prod.ext he hb)) hk

/-- Actual round support and classwise quotient uniqueness exhaust the
entire original degree-one evaluation fibre. -/
theorem graphStageDegreeOneFibreSection_surjective (s : Finset E) (p : edgeStage s) :
    Function.Surjective (graphStageDegreeOneFibreSection s p) := by
  rintro ⟨⟨B, hB⟩, q⟩
  obtain ⟨r, _⟩ := Quotient.exists_rep q.val
  have hs : ∑ a : E, stageDegrees s r.map.val.relClass a = 1 := by
    rw [r.class_eq]
    exact hB
  obtain ⟨e, he, b, k, hclass⟩ := graphStageDisc_degreeOne_support s r.map hs p
  have hBclass : B = graphStageDiscClass s e he b k p := r.class_eq.symm.trans hclass
  subst B
  let a : StageEquatorDart s × Bool := (⟨(e, b), he⟩, k)
  refine ⟨a, ?_⟩
  let := graphStageClassFibreUnique s e he b k p p
  have hq : (graphStageClassFibreUnique s e he b k p p).default = q :=
    Subsingleton.elim _ _
  cases hq
  rfl

/-- The complete original minimal-area evaluation fibre has exactly
one member for each inactive physical dart and hemisphere. -/
def graphStageDegreeOneFibreEquiv (s : Finset E) (p : edgeStage s) :
    GraphStageDegreeOneEvaluationFiber s p ≃ (StageEquatorDart s × Bool) :=
  (Equiv.ofBijective (graphStageDegreeOneFibreSection s p)
    ⟨graphStageDegreeOneFibreSection_injective s p,
      graphStageDegreeOneFibreSection_surjective s p⟩).symm

/-- Enumeration retains the entire original inserted integral class. -/
theorem graphStageDegreeOneFibreEquiv_class (s : Finset E) (p : edgeStage s)
    (u : GraphStageDegreeOneEvaluationFiber s p) :
    u.1.val = graphStageDiscClass s
      (graphStageDegreeOneFibreEquiv s p u).1.val.1
      (graphStageDegreeOneFibreEquiv s p u).1.property
      (graphStageDegreeOneFibreEquiv s p u).1.val.2
      (graphStageDegreeOneFibreEquiv s p u).2 p := by
  have h := (graphStageDegreeOneFibreEquiv s p).symm_apply_apply u
  change graphStageDegreeOneFibreSection s p (graphStageDegreeOneFibreEquiv s p u) = u at h
  exact (congrArg (fun v : GraphStageDegreeOneEvaluationFiber s p ↦ v.1.val) h).symm

/-- The actual finite fibre contains two conformal orbits per inactive
dart, hence four per unreplaced edge. -/
theorem graphStageDegreeOneFibre_card (s : Finset E) (p : edgeStage s) :
    Nat.card (GraphStageDegreeOneEvaluationFiber s p) =
      Fintype.card (StageEquatorDart s) * 2 := by
  rw [Nat.card_congr (graphStageDegreeOneFibreEquiv s p), Nat.card_eq_fintype_card]
  simp

/-- A separately supplied calibration of an actual Maslov function
transports its original Maslov-two fibre to the same full-class degree-one
fibre. No Maslov function is defined or replaced by this comparison. -/
def graphStageMaslovTwoFibreEquiv_of_calibration (s : Finset E)
    (μ : DiscClass (edgeStage s) → ℤ)
    (hμ : ∀ B, μ B = 2 ↔ ∑ a : E, stageDegrees s B a = 1) (p : edgeStage s) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) μ p ≃
      GraphStageDegreeOneEvaluationFiber s p where
  toFun u := ⟨⟨u.1.val, (hμ u.1.val).1 u.1.property⟩, u.2⟩
  invFun u := ⟨⟨u.1.val, (hμ u.1.val).2 u.1.property⟩, u.2⟩
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl

end JainFirst.Floer.V4
