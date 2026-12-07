module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelected
public import JainFirst.Unconditional.ContinuationEndJets.CylindricalContinuation

/-! Read the baseline continuation-data families without constructing a new
admissible family. In the proof the original `K.family`, chart parameter,
end paths, selected common weight and both physical boundary tracks stay fixed. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Analysis Floer Floer.V4 NativeInterface.V2 GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (axes : Dart E → Vec3) {forward : Bool}
  (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s axes forward)

local notation "A" => actualSharedData edge hRef upper hUpper s axes (R * horizontalTraceRotation.im)
local notation "Lower" => movingLowerTrack G edge hRef upper hUpper W axes forward

/-- The selected interface forgets the baseline stronger everywhere split
condition, without choosing any new underlying continuation member. -/
def baselineAsSelectedFamily : Family G φ edge hRef upper hUpper hR W s axes A forward where
  family := K.family
  lower_negative_collar := K.lower_negative_collar
  lower_positive_collar := K.lower_positive_collar
  lower_slice_smooth := K.lower_slice_smooth
  lower_slice_support := K.lower_slice_support
  upper_support := K.upper_support
  planar_split_J b z x v _ := K.planar_split_J b z x v
  exterior_zero_X := K.exterior_zero_X
  uniform_confinement := K.uniform_confinement
  free_region_visit := K.free_region_visit

/-- The original baseline member has a full native section on the original
weighted completion, using the common end-jet theorem for that exact member. -/
theorem exists_baseline_nativeContinuationSection
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hw : ContinuationCommonWeightAt G φ ordinaryAxes F aL edge hRef upper hUpper hR W axes δ)
    (he : edge ∉ s) (a₀ : HilbertParameters)
    {input : HamiltonianChord A (Lower chordFinish) (upperBrane edge hR s).support}
    {output : HamiltonianChord A (Lower chordStart) (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data a₀) Lower (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    SelectedNativeSectionAt G φ edge hRef upper hUpper hR W s axes
      (baselineAsSelectedFamily G φ edge hRef upper hUpper hR W s axes K) a₀ u δ := by
  have hEnd := cylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W axes hw.2.2.2.2
  exact exists_selected_nativeContinuationSection G φ edge hRef upper hUpper hR W s axes
    (baselineAsSelectedFamily G φ edge hRef upper hUpper hR W s axes K) a₀ u hw.1.le
    (hEnd s he forward K a₀ u)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
