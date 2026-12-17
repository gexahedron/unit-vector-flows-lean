module

public import JainFirst.Unconditional.CompactCompositionInverse.Middle
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Invert the original state derivative with one bound along the entire tail of a fixed rigid pair. -/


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

local instance compactFixedFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactFixedDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactFixedDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactFixedJetProper : ProperSpace Jet := by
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

/-- The state and target are exactly those of the selected equation before any change of weight. -/
def InverseAt (B T : ℝ) (hT : W.start ≤ T) : Prop :=
  let S := W.equation T hT
  ∃ e : StripW1p δ S.planes 4 ≃L[ℝ] StripLp (E := Fibre) 4,
    e.toContinuousLinearMap = fderiv ℝ S.sectionMap 0 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B

theorem inverse_mono {B C T : ℝ} (hT : W.start ≤ T) (hBC : B ≤ C)
    (h : InverseAt W B T hT) : InverseAt W C T hT := by
  obtain ⟨e,he,hb⟩ := h
  exact ⟨e,he,hb.trans hBC⟩

theorem pair_inverse {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization R.middle R.transverse.low R.transverse.high
      (chordFlow R.middle 0) p.chord gap)
    (L : First p δ) (U : Last p δ) :
    ∃ B > (0 : ℝ), ∀ᶠ T in atTop, ∃ hT : W.start ≤ T, InverseAt W B T hT := by
  have hm : ∀ i, Nonempty (Model W i) := by
    intro i
    fin_cases i
    · exact first_model W hδ L
    · exact central_model W hδ hg hSpec
    · exact last_model W hδ U
  obtain ⟨B,hB,h⟩ := inverse_of_spliceModels δ (fun T ↦ (restored W T).planes)
    (fun T ↦ (restored W T).stateSymbol) (fun T ↦ (restored W T).stateSymbol_ds)
    (fun i ↦ Classical.choice (hm i))
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop W.start] with T ht hT
  refine ⟨hT,?_⟩
  have hi : InverseAt W B (neck W T) (le_max_left _ _) := by
    obtain ⟨Q,hR,hL,hQ⟩ := ht
    let S := restored W T
    let D₀ := stripJetOperator δ S.planes 4 S.stateSymbol
    let e := ContinuousLinearEquiv.equivOfInverse D₀ Q
      (fun x ↦ DFunLike.congr_fun hL x) (fun y ↦ DFunLike.congr_fun hR y)
    exact ⟨e,S.derivative.symm,hQ⟩
  exact (show ∀ t (ht : W.start ≤ t), t = T → InverseAt W B t ht → InverseAt W B T hT from
    fun t ht hEq ↦ by subst t; exact id) _ _ (neck_eq W hT) hi

end JainFirst.Unconditional.CompactCompositionInverse
