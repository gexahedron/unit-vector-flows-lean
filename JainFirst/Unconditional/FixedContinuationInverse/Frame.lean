module
public import JainFirst.Unconditional.MovingEndInverse.Changes
public import JainFirst.Unconditional.CompactCompositionInverse.Boundary
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
public import JainFirst.Floer.V4.PairExistence.SpatialStripShiftFrameCovariance
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition

/-! Differentiate the equality of the two physical tubes only along the tested fibre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixFrameFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixFrameJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixFrameJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationPhysicalPhase

theorem fixed_centre_value (S : SpatialStripTube I (M := M) δ Q) (z : Point) : stripMap (S.map 0) z = S.tube (z,0) :=
  (S.map_zero _).trans (S.compactTube_pullback _ _)

theorem fixed_centre_frame (S : SpatialStripTube I (M := M) δ Q) {z : Point} (hz : z ∈ Floer.closedStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  rw [S.frame_eq_tubeFrame S.zero_mem_region hz]
  have hv : S.value 0 ⟨z,hz⟩ = 0 := by rw [map_zero]; rfl
  let F (v : E) : E ≃L[ℝ] E := if h : v ∈ ball 0 S.radius then S.tube_frame z v h
    else ContinuousLinearEquiv.refl ℝ E
  have hf (v : E) (hv : v ∈ ball 0 S.radius) : F v = S.tube_frame z v hv := by
    simp only [F,dite_eq_left hv]
  rw [← hf _ (S.value_ball S.zero_mem_region _),hv,hf _ (mem_ball_self S.radius_pos)]

theorem fixed_fibre_alignment
    (T₁ : SpatialStripTube I (M := M) δ P) (T₂ : SpatialStripTube I (M := M) δ Q)
    (e : E ≃L[ℝ] E) {z w : Point} (hz : z ∈ Floer.openStrip) (hw : w ∈ Floer.openStrip)
    (h : ∀ a ∈ ball (0 : E) T₁.radius, T₂.tube (w,e a) = T₁.tube (z,a)) :
    stripMap (T₁.map 0) z = stripMap (T₂.map 0) w ∧
    ∀ a : E, e (T₁.frame 0 z a) = T₂.frame 0 w a := by
  constructor
  · rw [fixed_centre_value,fixed_centre_value,← h _ (mem_ball_self T₁.radius_pos),map_zero]
  let f (v : E) := T₂.tube (w,v)
  have he : e 0 ∈ ball (0 : E) T₂.radius := by rw [map_zero]; exact mem_ball_self T₂.radius_pos
  have hF : MDifferentiableAt 𝓘(ℝ,E) I f (e 0) :=
    ((T₂.tube_contMDiffAt_of_interior hw he).comp (e 0)
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
  have hG : (fun v ↦ T₁.tube (z,v)) =ᶠ[𝓝 (0 : E)] f ∘ e := by
    filter_upwards [ball_mem_nhds _ T₁.radius_pos] with v hv
    exact (h v hv).symm
  have hE : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e 0 :=
    e.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
  have hD : fderiv ℝ (⇑e : E → E) 0 = e.toContinuousLinearMap :=
    e.toContinuousLinearMap.hasFDerivAt.fderiv
  have hsym (v : E) :
      (T₁.frame 0 z : E ≃L[ℝ] E).symm v = (T₂.frame 0 w : E ≃L[ℝ] E).symm (e v) := by
    rw [fixed_centre_frame T₁ (Ioo_subset_Icc_self hz),
      fixed_centre_frame T₂ (Ioo_subset_Icc_self hw)]
    refine Eq.trans (T₁.tube_frame_symm z 0 (mem_ball_self T₁.radius_pos) v) (Eq.trans ?_
      (T₂.tube_frame_symm w 0 (mem_ball_self T₂.radius_pos) (e v)).symm)
    have h₀ : (mfderiv 𝓘(ℝ,E) I (fun q ↦ T₁.tube (z,q)) 0 v : E) =
        mfderiv 𝓘(ℝ,E) I (f ∘ e) 0 v :=
      DFunLike.congr_fun (hG.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)) v
    have h₁ := mfderiv_comp_apply 0 hF hE v
    rw [mfderiv_eq_fderiv,hD,map_zero] at h₁
    exact h₀.trans h₁
  intro a
  apply (T₂.frame 0 w).symm.injective
  rw [← hsym,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
