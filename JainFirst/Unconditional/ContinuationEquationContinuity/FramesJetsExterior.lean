module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsBound
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain

/-!
# Actual exterior first jets of compact continuation breakings

These are identities for the original compact frames, using their stored
physical preglue and frame formulas. The translated ordinary-strip exterior
uses the genuine nondegenerate endpoint jet theorem. The unshifted continuation
exterior uses only its already-established ambient first-jet bound. Both
explicit exterior first-jet readouts vary uniformly on the full closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "M" => D → UnitSphere
local notation "σ" => sphereProductForm D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.assemblyJetProper

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (Dart E → UnitSphere))}
  {w : ContinuationStrip K lower upper input x.val}
  {u : Strip P x y} (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- The literal base feature of the retained negative family, before adjoining
its fixed bounded longitudinal clock. -/
def negativeCompactBaseFeatures (R : Ici T.start) : C(Square, Base) :=
  cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D)
    (negativeBreakingPreglue C w u R)
    (T.spliced.field R (T.spliced_le R R.property)).ambientFrame.matrix

def negativeBeyondJet (R : Ici T.start) (z : Point) : Base × (Point →L[ℝ] Base) :=
  readoutFirstJet (exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.leftAlign R (T.spliced_le R R.property), z.2,
      featureJet (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩) (z.1 + R, z.2))

def negativeCentralJet (R : Ici T.start) (z : Point) : Base × (Point →L[ℝ] Base) :=
  readoutFirstJet (exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.rightAlign R (T.spliced_le R R.property), z.2,
      featureJet (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩) z)

theorem negativeBaseFeatures_beyond (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : z.1 ≤ -((R : ℝ) / 2) - 1) :
    stripMap (negativeCompactBaseFeatures T R) z =
      exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid))
        (T.spliced.leftAlign R (T.spliced_le R R.property), z.2,
          stripMap (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩) (z.1 + R, z.2)) := by
  apply baseFeatures_eq_exteriorReadout C T.flow (w.map (mid, mid)) u.map
    ⟨T.spliced.Tu⟩ _ _ _ (R : ℝ) hz
  · have hshift : z + ((R : ℝ), 0) = (z.1 + (R : ℝ), z.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add]
      · simp only [Prod.snd_add, add_zero]
    simpa only [hshift] using
      (T.preglue_at.at_length R R.property).beyond z hz hfar
  · have h := T.features_frame_beyond R R.property z hz hfar
    rw [T.features_eq R R.property] at h
    simpa only [stripMap, StripProductTransport.matrixMap, ContinuousMap.prod_eval, ContinuousMap.coe_mk,
      cobordismFixedBoundaryFeature] using h

theorem negativeBaseFeatures_central (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : -((R : ℝ) / 2) + 1 ≤ z.1) :
    stripMap (negativeCompactBaseFeatures T R) z =
      exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid))
        (T.spliced.rightAlign R (T.spliced_le R R.property), z.2,
          stripMap (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩) z) := by
  have h := baseFeatures_eq_exteriorReadout C T.flow (w.map (mid, mid)) w.map
    (⟨T.spliced.Tw⟩ : StripProductTransport (C.straightC w.map))
    (negativeBreakingPreglue C w u R)
    (T.spliced.field R (T.spliced_le R R.property)).ambientFrame.matrix
    (T.spliced.rightAlign R (T.spliced_le R R.property)) 0 hz
  apply (by simpa only [add_zero, Prod.mk.eta] using h)
  · exact (T.preglue_at.at_length R R.property).central z hz hfar
  · have h := T.features_frame_central R R.property z hz hfar
    rw [T.features_eq R R.property] at h
    simpa only [stripMap, StripProductTransport.matrixMap, ContinuousMap.prod_eval, ContinuousMap.coe_mk,
      cobordismFixedBoundaryFeature] using h

/-- The actual full jet agrees with the beyond formula on the open exterior. -/
theorem negativeFeatureJet_beyond (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : z.1 < -((R : ℝ) / 2) - 1) :
    featureJet (negativeCompactBaseFeatures T R) z = negativeBeyondJet T R z := by
  exact featureJet_eq_readoutFirstJet_of_eqOn
    (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩)
    (contDiffOn_straightTransportFeatures C u.map u.smooth ⟨T.spliced.Tu⟩)
    (negativeCompactBaseFeatures T R) _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.leftAlign R (T.spliced_le R R.property)) (R : ℝ)
    (isOpen_lt continuous_fst continuous_const)
    (fun z hz hfar ↦ negativeBaseFeatures_beyond T R hz hfar.le) hz hfar

/-- The actual full jet agrees with the unshifted continuation formula. -/
theorem negativeFeatureJet_central (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : -((R : ℝ) / 2) + 1 < z.1) :
    featureJet (negativeCompactBaseFeatures T R) z = negativeCentralJet T R z := by
  have h := featureJet_eq_readoutFirstJet_of_eqOn
    (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩)
    (contDiffOn_straightTransportFeatures C w.map w.smooth ⟨T.spliced.Tw⟩)
    (negativeCompactBaseFeatures T R) _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.rightAlign R (T.spliced_le R R.property)) 0
    (isOpen_lt continuous_const continuous_fst)
    (fun z hz hfar ↦ by simpa only [add_zero, Prod.mk.eta] using
      negativeBaseFeatures_central T R hz hfar.le) hz hfar
  simpa only [negativeCentralJet, add_zero, Prod.mk.eta] using h

/-- No neck-continuity premise is imposed on the left alignment: it follows
from the retained canonical formula and actual preglue continuity. -/
theorem continuous_negativeLeftAlignment (hT : NegativeSplicedFormula T.spliced) :
    Continuous (fun R : Ici T.start ↦ T.spliced.leftAlign R (T.spliced_le R R.property)) := by
  have hι : Continuous (fun R : Ici T.start ↦
      (⟨(R : ℝ), T.spliced_le R R.property⟩ : Ici T.spliced.start)) :=
    continuous_subtype_val.subtype_mk _
  exact hT.continuous_leftAlign.comp hι

theorem continuous_negativeRightAlignment (hT : NegativeSplicedFormula T.spliced) :
    Continuous (fun R : Ici T.start ↦ T.spliced.rightAlign R (T.spliced_le R R.property)) := by
  have hι : Continuous (fun R : Ici T.start ↦
      (⟨(R : ℝ), T.spliced_le R R.property⟩ : Ici T.spliced.start)) :=
    continuous_subtype_val.subtype_mk _
  exact hT.continuous_rightAlign.comp hι

/-- The actual translated ordinary exterior jet converges uniformly, using
only existing endpoint nondegeneracy and the same certified transports. -/
theorem tendstoUniformlyOn_negativeBeyondJet
    (hT : NegativeSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (a : Ici T.start) :
    TendstoUniformlyOn (negativeBeyondJet T) (negativeBeyondJet T a) (𝓝 a) Floer.closedStrip := by
  obtain ⟨B, hB⟩ := fixedStraightFeatures_jet_bound C endD u
    (⟨T.spliced.Tu⟩ : StripProductTransport (C.straightC u.map)) T.spliced.Tu_certified
  exact tendstoUniformlyOn_readoutFirstJet_translated _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    _ (continuous_negativeLeftAlignment T hT) (fun R : Ici T.start ↦ (R : ℝ)) continuous_subtype_val
    _ hB (fixedStraightFeatures_jet_translation C endD u
      (⟨T.spliced.Tu⟩ : StripProductTransport (C.straightC u.map)) T.spliced.Tu_certified) a

/-- The original continuation strip is unshifted; its known first-jet bound
therefore suffices for uniform convergence of the other exterior. -/
theorem tendstoUniformlyOn_negativeCentralJet
    (hT : NegativeSplicedFormula T.spliced)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (negativeCentralJet T) (negativeCentralJet T a) (𝓝 a) Floer.closedStrip := by
  obtain ⟨B, hB⟩ := exists_straightTransportFeatures_jet_bound C T.flow w.map w.smooth hBw
    (⟨T.spliced.Tw⟩ : StripProductTransport (C.straightC w.map)) T.spliced.Tw_certified
  exact tendstoUniformlyOn_readoutFirstJet_fixed _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    _ (continuous_negativeRightAlignment T hT) _ hB a

end Negative

section Positive

variable {output : C(ChordInterval, (Dart E → UnitSphere))}
  {w : ContinuationStrip K lower upper x.val output}
  {u : Strip P y x} (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

def positiveCompactBaseFeatures (R : Ici T.start) : C(Square, Base) :=
  cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D)
    (positiveBreakingPreglue C w u R)
    (T.spliced.field R (T.spliced_le R R.property)).ambientFrame.matrix

def positiveCentralJet (R : Ici T.start) (z : Point) : Base × (Point →L[ℝ] Base) :=
  readoutFirstJet (exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.leftAlign R (T.spliced_le R R.property), z.2,
      featureJet (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩) z)

def positiveBeyondJet (R : Ici T.start) (z : Point) : Base × (Point →L[ℝ] Base) :=
  readoutFirstJet (exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.rightAlign R (T.spliced_le R R.property), z.2,
      featureJet (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩) (z.1 + -(R : ℝ), z.2))

theorem positiveBaseFeatures_central (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : z.1 ≤ (R : ℝ) / 2 - 1) :
    stripMap (positiveCompactBaseFeatures T R) z =
      exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid))
        (T.spliced.leftAlign R (T.spliced_le R R.property), z.2,
          stripMap (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩) z) := by
  have h := baseFeatures_eq_exteriorReadout C T.flow (w.map (mid, mid)) w.map
    (⟨T.spliced.Tw⟩ : StripProductTransport (C.straightC w.map))
    (positiveBreakingPreglue C w u R)
    (T.spliced.field R (T.spliced_le R R.property)).ambientFrame.matrix
    (T.spliced.leftAlign R (T.spliced_le R R.property)) 0 hz
  apply (by simpa only [add_zero, Prod.mk.eta] using h)
  · exact (T.preglue_at.at_length R R.property).central z hz hfar
  · have h := T.features_frame_central R R.property z hz hfar
    rw [T.features_eq R R.property] at h
    simpa only [stripMap, StripProductTransport.matrixMap, ContinuousMap.prod_eval, ContinuousMap.coe_mk,
      cobordismFixedBoundaryFeature] using h

theorem positiveBaseFeatures_beyond (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : (R : ℝ) / 2 + 1 ≤ z.1) :
    stripMap (positiveCompactBaseFeatures T R) z =
      exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid))
        (T.spliced.rightAlign R (T.spliced_le R R.property), z.2,
          stripMap (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩) (z.1 + -(R : ℝ), z.2)) := by
  apply baseFeatures_eq_exteriorReadout C T.flow (w.map (mid, mid)) u.map
    ⟨T.spliced.Tu⟩ _ _ _ (-(R : ℝ)) hz
  · have hshift : z - ((R : ℝ), 0) = (z.1 + -(R : ℝ), z.2) := by
      apply Prod.ext
      · rw [Prod.fst_sub, sub_eq_add_neg]
      · simp only [Prod.snd_sub, sub_zero]
    simpa only [hshift] using
      (T.preglue_at.at_length R R.property).beyond z hz hfar
  · have h := T.features_frame_beyond R R.property z hz hfar
    rw [T.features_eq R R.property] at h
    simpa only [stripMap, StripProductTransport.matrixMap, ContinuousMap.prod_eval, ContinuousMap.coe_mk,
      cobordismFixedBoundaryFeature, sub_eq_add_neg] using h

theorem positiveFeatureJet_central (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : z.1 < (R : ℝ) / 2 - 1) :
    featureJet (positiveCompactBaseFeatures T R) z = positiveCentralJet T R z := by
  have h := featureJet_eq_readoutFirstJet_of_eqOn
    (straightTransportFeatures C w.map ⟨T.spliced.Tw⟩)
    (contDiffOn_straightTransportFeatures C w.map w.smooth ⟨T.spliced.Tw⟩)
    (positiveCompactBaseFeatures T R) _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.leftAlign R (T.spliced_le R R.property)) 0
    (isOpen_lt continuous_fst continuous_const)
    (fun z hz hfar ↦ by simpa only [add_zero, Prod.mk.eta] using
      positiveBaseFeatures_central T R hz hfar.le) hz hfar
  simpa only [positiveCentralJet, add_zero, Prod.mk.eta] using h

theorem positiveFeatureJet_beyond (R : Ici T.start) {z : Point}
    (hz : z ∈ Floer.closedStrip) (hfar : (R : ℝ) / 2 + 1 < z.1) :
    featureJet (positiveCompactBaseFeatures T R) z = positiveBeyondJet T R z := by
  exact featureJet_eq_readoutFirstJet_of_eqOn
    (straightTransportFeatures C u.map ⟨T.spliced.Tu⟩)
    (contDiffOn_straightTransportFeatures C u.map u.smooth ⟨T.spliced.Tu⟩)
    (positiveCompactBaseFeatures T R) _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    (T.spliced.rightAlign R (T.spliced_le R R.property)) (-(R : ℝ))
    (isOpen_lt continuous_const continuous_fst)
    (fun z hz hfar ↦ positiveBaseFeatures_beyond T R hz hfar.le) hz hfar

theorem continuous_positiveLeftAlignment (hT : PositiveSplicedFormula T.spliced) :
    Continuous (fun R : Ici T.start ↦ T.spliced.leftAlign R (T.spliced_le R R.property)) := by
  have hι : Continuous (fun R : Ici T.start ↦
      (⟨(R : ℝ), T.spliced_le R R.property⟩ : Ici T.spliced.start)) :=
    continuous_subtype_val.subtype_mk _
  exact hT.continuous_leftAlign.comp hι

theorem continuous_positiveRightAlignment (hT : PositiveSplicedFormula T.spliced) :
    Continuous (fun R : Ici T.start ↦ T.spliced.rightAlign R (T.spliced_le R R.property)) := by
  have hι : Continuous (fun R : Ici T.start ↦
      (⟨(R : ℝ), T.spliced_le R R.property⟩ : Ici T.spliced.start)) :=
    continuous_subtype_val.subtype_mk _
  exact hT.continuous_rightAlign.comp hι

theorem tendstoUniformlyOn_positiveCentralJet
    (hT : PositiveSplicedFormula T.spliced)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (positiveCentralJet T) (positiveCentralJet T a) (𝓝 a) Floer.closedStrip := by
  obtain ⟨B, hB⟩ := exists_straightTransportFeatures_jet_bound C T.flow w.map w.smooth hBw
    (⟨T.spliced.Tw⟩ : StripProductTransport (C.straightC w.map)) T.spliced.Tw_certified
  exact tendstoUniformlyOn_readoutFirstJet_fixed _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    _ (continuous_positiveLeftAlignment T hT) _ hB a

theorem tendstoUniformlyOn_positiveBeyondJet
    (hT : PositiveSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (a : Ici T.start) :
    TendstoUniformlyOn (positiveBeyondJet T) (positiveBeyondJet T a) (𝓝 a) Floer.closedStrip := by
  obtain ⟨B, hB⟩ := fixedStraightFeatures_jet_bound C endD u
    (⟨T.spliced.Tu⟩ : StripProductTransport (C.straightC u.map)) T.spliced.Tu_certified
  exact tendstoUniformlyOn_readoutFirstJet_translated _
    (contDiff_exteriorFeatureReadout T.flow.toRotationFamily (w.map (mid, mid)))
    _ (continuous_positiveRightAlignment T hT) (fun R : Ici T.start ↦ -(R : ℝ)) continuous_subtype_val.neg
    _ hB (fixedStraightFeatures_jet_translation C endD u
      (⟨T.spliced.Tu⟩ : StripProductTransport (C.straightC u.map)) T.spliced.Tu_certified) a

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
