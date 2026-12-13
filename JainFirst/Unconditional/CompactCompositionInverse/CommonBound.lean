module

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Uniform matrix estimates from the actual frame features of the retained preglue. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactControlledFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactControlledDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactControlledDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactControlledJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

theorem control_middle :
    ∃ B ≥ (0 : ℝ), ∀ᶠ T in atTop, Controlled (localTube W T) (Ω T) B := by
  let A := W.coefficients
  let q := A.readout
  let τ (f : Feature) := f.2.1
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ :=
    (J).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Y (b : Feature × Fibre) := chordFlow R.middle (τ b.1) 0 (ρ (q b))
  let C := (atChord p).chart ∘ Y
  have ha (f : Feature) (hf : f ∈ A.featureSet) :
      ∃ x : Target, q (f,0) = J x ∧ ∃ e : Fibre ≃L[ℝ] TangentSpace Iₛ x,
        ∀ v, chartFibreFDeriv q f 0 v = mfderiv Iₛ 𝓘(ℝ,Amb) J x (e v) := by
    obtain ⟨x,hx,e,he⟩ := A.featureSet_actual f hf
    rw [W.frameFeature_eq] at hx he
    refine ⟨x,(W.readout_centre f hf).1.trans hx.symm,e,?_⟩
    rw [chartFibreFDeriv_eq_comp_inr (A.readout_smooth.differentiable (by simp) _),
      (W.readout_centre f hf).2]
    exact he
  obtain ⟨r,hr,L,hL,hNear,hC⟩ := (atChord p).compact_readout hND q A.readout_smooth τ
    contDiff_snd.fst hOa hρ (fun y _ ↦ hiO (mem_range_self y)) hleft A.featureSet_compact ha
  obtain ⟨B,hB,h⟩ := control_from_compact hL C hC A.jetBound
  refine ⟨B,hB,?_⟩
  filter_upwards [centre_small W r hr] with T ht
  let χ := stripMap (restored W T).features
  have he (z) (hz : z ∈ S₀) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      Y (χ z,x) = chordFlow R.middle z.2 0 ((restored W T).tube.tube (z,x)) := by
    have hc : τ (χ z) = z.2 := congrArg Prod.snd (feature_time W T z hz)
    change chordFlow R.middle (τ (χ z)) 0 (ρ (A.readout (χ z,x))) = _
    rw [hc,(restored W T).readout_tube z hz x hx,hleft _]
  have hc (z) (hz : z ∈ S₀) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      localTube W T (z,x) = C (χ z,x) := by
    change (atChord p).coordinates hND (restored W T).tube (z,x) = (atChord p).chart (Y (χ z,x))
    rw [he z hz x hx,MiddleChart.undone _ _ _ hz]
  refine h _ (isOpen_spatialSpliceFramePatch T 1) χ (restored W T).features_smooth ?_ ?_ _ ?_
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
    exact (restored W T).features_deriv_le (Ioo_subset_Icc_self hz.2)
  · intro z hz
    apply hNear _ ((restored W T).features_mem _)
    · change Y (χ z,0) ∈ (atChord p).chart.source
      rw [he z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).1
    · change ‖C (χ z,0)‖ ≤ r
      rw [← hc z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).2.1
  · intro z hz
    filter_upwards [ball_mem_nhds (0 : Fibre) A.radius_pos] with x hx
    exact hc z hz.2 x hx

end JainFirst.Unconditional.CompactCompositionInverse
