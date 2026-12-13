module

public import JainFirst.Unconditional.MovingCompositionCoverage.Value
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton

/-! For any original composition equation with small centre value, construct its zero and identify every zero having small coordinate values in the same tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingCompositionCoverage

open ContinuationBreakingValueUniqueness ContinuationBreakingNonlinear

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}


open ContinuationCoherentCorrections

def SmallCorrection {A : FixedCoefficients incl F}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {L H' : ChordInterval → BraneData I M} {i o : C(ChordInterval,M)}
    {centre : C(ChordInterval × ChordInterval,M)}
    (S : FramedSectionAt K δ lower upper L H' i o A centre) (B r ν : ℝ)
    (x : StripW1p δ S.planes 4) : Prop :=
  x ∈ S.tube.region ∧ S.sectionMap x = 0 ∧
  ‖x‖ ≤ 2 * B * ‖S.sectionMap 0‖ ∧ ‖x‖ ≤ r ∧
  ∀ y : StripW1p δ S.planes 4, y ∈ S.tube.region → S.sectionMap y = 0 →
    (‖y‖ ≤ r ∨ ‖S.tube.fullBoundedValue y‖ ≤ ν) → y = x

theorem uniform_correction (A : FixedCoefficients incl F) (hδ : 0 ≤ δ)
    {B : ℝ} (hB : 0 < B) :
    ∃ r > (0 : ℝ), ∃ ν > (0 : ℝ), ∀
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {L H' : ChordInterval → BraneData I M} {i o : C(ChordInterval,M)}
    {centre : C(ChordInterval × ChordInterval,M)}
    (S : FramedSectionAt K δ lower upper L H' i o A centre)
    (e : StripW1p δ S.planes 4 ≃L[ℝ] StripLp (E := X) 4),
    e.toContinuousLinearMap = fderiv ℝ S.sectionMap 0 →
    ‖e.symm.toContinuousLinearMap‖ ≤ B → 2 * B * ‖S.sectionMap 0‖ ≤ r →
    ∃ x, SmallCorrection S B r ν x := by
  obtain ⟨r,hr,hrρ,hsmall⟩ := exists_newton_radius (fixedRemainderRadius_pos A hδ)
    hB.le (fixedRemainderConstant_nonneg A hδ)
  obtain ⟨ν,hν,habs⟩ := moving_value_tolerance (form := form) (δ := δ) A hB
  refine ⟨r,hr,ν,hν,?_⟩
  intro K l u L₀ L₁ i o p S e he hQ h0
  let Q := e.symm.toContinuousLinearMap
  have hD : (fderiv ℝ S.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [← he]
    exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  let _ : CompleteSpace (StripW1p δ S.planes 4) := Submodule.topologicalClosure.completeSpace _
  have hball : closedBall (0 : StripW1p δ S.planes 4) r ⊆ closedBall 0 (fixedRemainderRadius A hδ) :=
    closedBall_subset_closedBall hrρ.le
  obtain ⟨x,hx,_,hz,hx0,huniq,_⟩ :=
    exists_unique_zero_in_slice S.sectionMap (fderiv ℝ S.sectionMap 0) Q
      hB.le (fixedRemainderConstant_nonneg A hδ) hr.le hD hQ
      (fun z hz y hy ↦ framedSection_remainder_quadratic S hδ z (hball hz) y (hball hy))
      hsmall (by linarith)
  refine ⟨x,framedSection_ball_subset_region S hδ (hball hx),hz,hx0,hx0.trans h0,?_⟩
  intro y hy hy0 hy'
  refine huniq y (mem_closedBall_zero_iff.mpr ?_) ⟨e y,e.symm_apply_apply _⟩ hy0
  exact hy'.elim id fun h ↦ (habs S e he hQ y hy hy0 h).trans h0

end JainFirst.Unconditional.MovingCompositionCoverage
