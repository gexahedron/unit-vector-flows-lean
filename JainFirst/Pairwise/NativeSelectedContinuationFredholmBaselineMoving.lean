module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingSpectra
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBaseline
import all JainFirst.Unconditional.ContinuationWeight.Interfaces

/-! Baseline moving comparisons in both directions. The original common
weight already covers both edge-first endpoint profiles. Forgetting the
stronger baseline split hypothesis does not choose another family. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open NativeCylindricalEdgeFirst GraphTrace NativeSelectedContinuationFredholm
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (axes : Dart E → Vec3) {forward : Bool}
  (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s axes forward)

local notation "Datum" => actualSharedData edge hRef upper hUpper s axes (R * horizontalTraceRotation.im)
local notation "Lower" => movingLowerTrack G edge hRef upper hUpper W axes forward
local notation "RD" => RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fredholmBaselineMovingRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmBaselineMovingRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmBaselineMovingRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmBaselineMovingRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmBaselineMovingRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmBaselineMovingContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The baseline original section is Fredholm at the retained weight,
without new end choices or any change to the actual solution. -/
theorem exists_baseline_nativeContinuation_fredholm
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hw : ContinuationCommonWeightAt G φ ordinaryAxes F aL edge hRef upper hUpper hR W axes δ)
    (he : edge ∉ s) (a₀ : HilbertParameters)
    {input : HamiltonianChord Datum (Lower chordFinish) (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (Lower chordStart) (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data a₀) Lower (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧ Ψ (0,a₀) = 0 ∧ HasFDerivAt (fun x ↦ Ψ (x,a₀)) L 0 ∧
      HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S K.family a₀ Ψ L) ∧
      (fderiv ℝ (fun x ↦ Ψ (x,a₀)) 0).IsFredholm := by
  have hEdge := hw.2.2.2.2
  have hEnd := cylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W axes hEdge s he forward K a₀ u
  obtain ⟨_,hOut,hIn⟩ := hEdge
  exact selected_nativeContinuation_fredholm_of_actualSpectra hRef upper hUpper W s
    (actualSharedData_hamiltonian edge hRef upper hUpper s axes (R * horizontalTraceRotation.im))
    (hOut s).2.1 (hIn s he).2.1 (baselineAsSelectedFamily G φ edge hRef upper hUpper hR W s axes K) a₀ u hEnd

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_baseline_nativeContinuation_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_baseline_nativeContinuation_fredholm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
