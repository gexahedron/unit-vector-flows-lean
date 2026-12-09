module

public import JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Every original selected moving breaking has regional class addition

The property below refers to the supplied retained moving frame family.
It keeps all chosen coordinate maps and readouts, including arbitrary
admissible per-neck choices. Its actual selected-family theorem constructs
the class comparison for every matched breaking and every regional state,
in both signs and every moving direction, before the coherent zeros are
specialized. No inverse, smallness estimate or second family is selected.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 190000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "CI" => ChordInterval

section Retained

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MFibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => Point × (ℝ × MBase)
local notation "MJet" => MFeature × (Point →L[ℝ] MFeature)

local instance movingBaseNormedGroup : NormedAddCommGroup MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingBaseNormedSpace : NormedSpace ℝ MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance movingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace
local instance movingJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm IM Target} {K : ContinuationData form}
  {lower : CI → Set Target} {High Low Lm Lp : Set Target}
  {lowerBrane upperBrane : CI → BraneData IM Target}
  {δ : ℝ} {Pm Pp : StripData form}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord Pm Lm High, ChordFlowCoordinates Pm Lm High x.val Xm}
  {Cp : ∀ x : HamiltonianChord Pp Lp High, ChordFlowCoordinates Pp Lp High x.val Xp}

/-- The original supplied retained moving family has class addition for
every matched pair, in both signs, with the original coefficient labels. -/
def MovingClassAddition
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  (∀ (input : C(CI,Target)) (x y : HamiltonianChord Pm Lm High)
    (w : ContinuationStrip K lower (fun _ ↦ High) input x.val) (u : Strip Pm x y),
    NegativeMovingClassAddition (T.negative input x y w u).toNegativeBreakingFrames hLm hLo) ∧
  (∀ (output : C(CI,Target)) (x y : HamiltonianChord Pp Lp High)
    (w : ContinuationStrip K lower (fun _ ↦ High) x.val output) (u : Strip Pp y x),
    PositiveMovingClassAddition (T.positive output x y w u).toPositiveBreakingFrames hLp hLo)

end Retained

section Selected

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "D" => RemainingDart edge
local notation "Target" => CylindricalTarget edge
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm D
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => (CylindricalGraphBraneAttachment.upperBrane edge hr s).support
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward
local notation "hLow" => selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MFibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => Point × (ℝ × MBase)
local notation "MJet" => MFeature × (Point →L[ℝ] MFeature)

local instance selectedMovingBaseNormedGroup : NormedAddCommGroup MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance selectedMovingBaseNormedSpace : NormedSpace ℝ MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance selectedMovingFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance selectedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance selectedMovingJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace
local instance selectedMovingJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

variable {A : StripData Form}
  (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {δ : ℝ} {lowerBrane upperBrane : CI → BraneData IM Target}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm] [ProperSpace Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp] [ProperSpace Xp]
  {Cm : ∀ x : HamiltonianChord A (Track chordStart) High,
    ChordFlowCoordinates A (Track chordStart) High x.val Xm}
  {Cp : ∀ x : HamiltonianChord A (Track chordFinish) High,
    ChordFlowCoordinates A (Track chordFinish) High x.val Xp}

/-- Every originally selected moving comparison has class addition on
the full regions of exactly the supplied retained frames. The original
member, lower track, upper support, weight, coordinates and all full
chords are unchanged; both breaking signs and every direction are covered. -/
theorem selectedMovingClassAddition
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp) :
    MovingClassAddition T (hLow chordStart) (hLow chordFinish) hLow := by
  constructor
  · intro input x y w u
    filter_upwards [eventually_selectedMoving_negativePreglue_class_add G φ edge hRef upper hUpper
      hr W a s forward Kf c (Cm x) w u] with R hClass
    intro hR b hb
    exact (negative_regional_signedClass_eq_preglue
      (T.negative input x y w u).toNegativeBreakingFrames R hR hLow
      (fun _ ↦ Subset.rfl) hb).trans
      (hClass ((T.negative input x y w u).preglue_at.at_length R hR))
  · intro output x y w u
    filter_upwards [eventually_selectedMoving_positivePreglue_class_add G φ edge hRef upper hUpper
      hr W a s forward Kf c (Cp x) w u] with R hClass
    intro hR b hb
    exact (positive_regional_signedClass_eq_preglue
      (T.positive output x y w u).toPositiveBreakingFrames R hR hLow
      (fun _ ↦ Subset.rfl) hb).trans
      (hClass ((T.positive output x y w u).preglue_at.at_length R hR))

end Selected

end JainFirst.Unconditional.ContinuationCoherentClass
