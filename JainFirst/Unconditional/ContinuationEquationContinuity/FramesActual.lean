module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical
public import JainFirst.Unconditional.ContinuationEquationContinuity.Preglue

/-!
# Continuity of the actual canonical compact breaking frames

The physical preglue is now known to vary continuously on its original neck
ray. Combining that theorem with the explicit formula certificate proves
compactified-map continuity of the genuine canonical matrices and both
exterior alignments. These are consequences of the geometric formula, not
additional fields imposed on an arbitrary admissible frame.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Straightening acts continuously on compactified centre families. -/
theorem continuous_straightC_of_continuous {A : Type} [TopologicalSpace A]
    {γ : C(ChordInterval, D → UnitSphere)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : A → C(Square, D → UnitSphere)) (hm : Continuous m) :
    Continuous (fun a ↦ C.straightC (m a)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact C.back_smooth.continuous.comp
    ((continuous_subtype_val.comp continuous_snd.snd).prodMk
      (continuous_eval.comp ((hm.comp continuous_fst).prodMk continuous_snd)))

section Negative

variable {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  {F : ChordRotationFlow C} {T : NegativeSplicedFrames C w u F}

/-- The literal matrix of a negative canonical splice is continuous on the
entire retained neck ray with its original compactified-map topology. -/
theorem NegativeSplicedFormula.continuous_matrix (hT : NegativeSplicedFormula T) (d : D) :
    Continuous (fun R : Ici T.start ↦ (T.field R R.property).matrix d) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ negativeBreakingPreglue C w u R)
    (continuous_negativeBreakingPreglue C w u T.start_at)
  have h := continuous_splicedMatrix
    (fun R : Ici T.start ↦ C.straightC (negativeBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ -((R : ℝ) / 2))
    hY continuous_subtype_val (continuous_subtype_val.div_const 2).neg
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.matrix_eq R R.property d).symm

/-- All sphere factors are continuous as the one literal product matrix map. -/
theorem NegativeSplicedFormula.continuous_matrixMap (hT : NegativeSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ (T.field R R.property).matrixMap) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro d
  exact continuous_eval.comp
    (((hT.continuous_matrix d).comp continuous_fst).prodMk continuous_snd)

theorem NegativeSplicedFormula.continuous_leftAlign (hT : NegativeSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ T.leftAlign R R.property) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ negativeBreakingPreglue C w u R)
    (continuous_negativeBreakingPreglue C w u T.start_at)
  apply continuous_pi
  intro d
  have h := continuous_splicedLeftAlign
    (fun R : Ici T.start ↦ C.straightC (negativeBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ -((R : ℝ) / 2))
    hY continuous_subtype_val (continuous_subtype_val.div_const 2).neg
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.left_eq R R.property d).symm

theorem NegativeSplicedFormula.continuous_rightAlign (hT : NegativeSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ T.rightAlign R R.property) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ negativeBreakingPreglue C w u R)
    (continuous_negativeBreakingPreglue C w u T.start_at)
  apply continuous_pi
  intro d
  have h := continuous_splicedRightAlign
    (fun R : Ici T.start ↦ C.straightC (negativeBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ -((R : ℝ) / 2))
    hY continuous_subtype_val (continuous_subtype_val.div_const 2).neg
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.right_eq R R.property d).symm

end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  {F : ChordRotationFlow C} {T : PositiveSplicedFrames C w u F}

/-- The positive-side canonical matrix has the same exact continuity statement. -/
theorem PositiveSplicedFormula.continuous_matrix (hT : PositiveSplicedFormula T) (d : D) :
    Continuous (fun R : Ici T.start ↦ (T.field R R.property).matrix d) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ positiveBreakingPreglue C w u R)
    (continuous_positiveBreakingPreglue C w u T.start_at)
  have h := continuous_splicedMatrix
    (fun R : Ici T.start ↦ C.straightC (positiveBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ (R : ℝ) / 2)
    hY continuous_subtype_val (continuous_subtype_val.div_const 2)
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.matrix_eq R R.property d).symm

theorem PositiveSplicedFormula.continuous_matrixMap (hT : PositiveSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ (T.field R R.property).matrixMap) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro d
  exact continuous_eval.comp
    (((hT.continuous_matrix d).comp continuous_fst).prodMk continuous_snd)

theorem PositiveSplicedFormula.continuous_leftAlign (hT : PositiveSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ T.leftAlign R R.property) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ positiveBreakingPreglue C w u R)
    (continuous_positiveBreakingPreglue C w u T.start_at)
  apply continuous_pi
  intro d
  have h := continuous_splicedLeftAlign
    (fun R : Ici T.start ↦ C.straightC (positiveBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ (R : ℝ) / 2)
    hY continuous_subtype_val (continuous_subtype_val.div_const 2)
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.left_eq R R.property d).symm

theorem PositiveSplicedFormula.continuous_rightAlign (hT : PositiveSplicedFormula T) :
    Continuous (fun R : Ici T.start ↦ T.rightAlign R R.property) := by
  have hY := continuous_straightC_of_continuous C
    (fun R : Ici T.start ↦ positiveBreakingPreglue C w u R)
    (continuous_positiveBreakingPreglue C w u T.start_at)
  apply continuous_pi
  intro d
  have h := continuous_splicedRightAlign
    (fun R : Ici T.start ↦ C.straightC (positiveBreakingPreglue C w u R))
    (fun R : Ici T.start ↦ (R : ℝ)) (fun R : Ici T.start ↦ (R : ℝ) / 2)
    hY continuous_subtype_val (continuous_subtype_val.div_const 2)
    (fun R ↦ hT.neck R R.property) hT.fixed (fun R ↦ hT.good R R.property)
    F.toRotationFamily d
  exact h.congr fun R ↦ (hT.right_eq R R.property d).symm

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
