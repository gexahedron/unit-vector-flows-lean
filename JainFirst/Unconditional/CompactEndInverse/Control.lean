module
public import JainFirst.Unconditional.CompactEndInverse.Small
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Uniform bounds on the coordinate changes in the original translated tube. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndControlFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndControlDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndControlDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndControlJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)

theorem control_on_neck :
    ∃ B ≥ (0 : ℝ), ∀ᶠ T in atTop, Controlled (coordinatesAt W T) (Ω T) B := by
  let A := W.coefficients
  let q := A.readout
  let τ (f : Feature) := f.2.1
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ :=
    (J).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Y (b : Feature × Fibre) := chordFlow R.base (τ b.1) 0 (ρ (q b))
  let C := (chartAt m e).chart ∘ Y
  have ha (f : Feature) (hf : f ∈ A.featureSet) :
      ∃ x : Target, q (f,0) = J x ∧ ∃ e : Fibre ≃L[ℝ] TangentSpace Iₛ x,
        ∀ v, chartFibreFDeriv q f 0 v = mfderiv Iₛ 𝓘(ℝ,Amb) J x (e v) := by
    obtain ⟨x,hx,e,he⟩ := A.featureSet_actual f hf
    rw [W.frameFeature_eq] at hx he
    refine ⟨x,(W.readout_centre f hf).1.trans hx.symm,e,?_⟩
    rw [chartFibreFDeriv_eq_comp_inr (A.readout_smooth.differentiable (by simp) _),
      (W.readout_centre f hf).2]
    exact he
  obtain ⟨r,hr,L,hL,hNear,hC⟩ := (chartAt m e).compact_readout hND q A.readout_smooth τ
    contDiff_snd.fst hOa hρ (fun y _ ↦ hiO (mem_range_self y)) hleft A.featureSet_compact ha
  obtain ⟨B,hB,h⟩ := control_from_compact hL C hC A.jetBound
  refine ⟨B,hB,?_⟩
  filter_upwards [small_on_neck W r hr] with T ht
  let χ := stripMap (memberAt W T).features
  have he (z) (hz : z ∈ S₀) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      Y (χ z,x) = chordFlow R.base z.2 0 ((memberAt W T).tube.tube (z,x)) := by
    have hc : τ (χ z) = z.2 := time_coordinate W T z hz
    change chordFlow R.base (τ (χ z)) 0 (ρ (A.readout (χ z,x))) = _
    rw [hc,(memberAt W T).readout_tube z hz x hx,hleft _]
  have hc (z) (hz : z ∈ S₀) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      coordinatesAt W T (z,x) = C (χ z,x) := by
    change (chartAt m e).coordinates hND (memberAt W T).tube (z,x) = (chartAt m e).chart (Y (χ z,x))
    rw [he z hz x hx,MiddleChart.undone _ _ _ hz]
  refine h _ (domain_open _ T) χ (memberAt W T).features_smooth ?_ ?_ _ ?_
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
    exact (memberAt W T).features_deriv_le (Ioo_subset_Icc_self hz.2)
  · intro z hz
    apply hNear _ ((memberAt W T).features_mem _)
    · change Y (χ z,0) ∈ (chartAt m e).chart.source
      rw [he z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).1
    · change ‖C (χ z,0)‖ ≤ r
      rw [← hc z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).2.1
  · intro z hz
    filter_upwards [ball_mem_nhds (0 : Fibre) A.radius_pos] with x hx
    exact hc z hz.2 x hx

end JainFirst.Unconditional.CompactEndInverse
