module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsReadout
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingContinuity
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsBound
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain

/-!
# Exact exterior first jets of the moving continuation frames

The core feature retains the full original ambient position, including the
planar component, and the same original spliced sphere matrices. On each
exterior its full physical first jet equals the smooth readout of the actual
fixed component and original constant alignment. This is prior to applying
the fixed physical planar gauge; no part of the original centre is dropped.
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
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Rot" => (Bool ⊕ D) → M₃
local notation "Core" => Amb × Rot
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

/-- Exact exterior core readout. The physical width is retained as an
argument for the general full-strip chain rule. -/
def movingExteriorReadout (v : Rot × (ℝ × Core)) : Core :=
  (v.2.2.1, fun i ↦ v.2.2.2 i * v.1 i)

theorem contDiff_movingExteriorReadout :
    ContDiff ℝ ∞ (movingExteriorReadout (D := D)) := by
  apply ContDiff.prodMk (by fun_prop)
  apply contDiff_pi.2
  intro i
  exact (by fun_prop : ContDiff ℝ ∞ (fun v : Rot × (ℝ × Core) ↦ v.2.2.2 i)).mul
    (by fun_prop)

variable {r : ℝ}
  {hr : 0 < r}
  {W : NativeCylindricalTestWindow hr}
  {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val}
  {u : Strip P x y} (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- The literal original moving preglue and its literal sphere matrices. -/
def negativeMovingCoreFeatures (R : Ici T.start) : C(Square, Core) :=
  ⟨fun q ↦ (incl (negativeBreakingPreglue C w u R q), (T.field R R.property).matrixMap q),
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp
      (negativeBreakingPreglue C w u R).continuous).prodMk (T.field R R.property).matrixMap.continuous⟩

def negativeMovingBeyondJet (R : Ici T.start) (z : Point) :=
  readoutFirstJet movingExteriorReadout (T.leftAlign R R.property, z.2,
    featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) (z.1 + R, z.2))

def negativeMovingCentralJet (R : Ici T.start) (z : Point) :=
  readoutFirstJet movingExteriorReadout (T.rightAlign R R.property, z.2,
    featureJet (movingTransportFeatures w.map ⟨T.Tw⟩) z)

theorem negativeMovingCore_beyond (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : z.1 ≤ -((R : ℝ) / 2) - 1) :
    stripMap (negativeMovingCoreFeatures T R) z =
      movingExteriorReadout (T.leftAlign R R.property, z.2,
        stripMap (movingTransportFeatures u.map ⟨T.Tu⟩) (z.1 + R, z.2)) := by
  apply Prod.ext
  · have h := (T.preglue_at.at_length R R.property).beyond z hz hfar
    have hshift : z + ((R : ℝ), 0) = (z.1 + (R : ℝ), z.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add]
      · simp only [Prod.snd_add, add_zero]
    exact congrArg incl (by simpa only [hshift, stripMap] using h)
  · funext i
    change stripMap (T.field R R.property).matrixMap z i =
      stripMap (⟨T.Tu⟩ : StripProductTransport (sphereCoordsC u.map)).matrixMap
        (z.1 + (R : ℝ), z.2) i * T.leftAlign R R.property i
    simpa only [stripMap, RotationField.matrixMap, StripProductTransport.matrixMap,
      ContinuousMap.coe_mk] using T.frame_beyond R R.property i z hz hfar

theorem negativeMovingCore_central (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : -((R : ℝ) / 2) + 1 ≤ z.1) :
    stripMap (negativeMovingCoreFeatures T R) z =
      movingExteriorReadout (T.rightAlign R R.property, z.2,
        stripMap (movingTransportFeatures w.map ⟨T.Tw⟩) z) := by
  apply Prod.ext
  · exact congrArg incl ((T.preglue_at.at_length R R.property).central z hz hfar)
  · funext i
    change stripMap (T.field R R.property).matrixMap z i =
      stripMap (⟨T.Tw⟩ : StripProductTransport (sphereCoordsC w.map)).matrixMap z i *
        T.rightAlign R R.property i
    simpa only [stripMap, RotationField.matrixMap, StripProductTransport.matrixMap,
      ContinuousMap.coe_mk] using T.frame_central R R.property i z hz hfar

/-- Equality of entire first jets on the genuine open left exterior. -/
theorem negativeMovingCoreJet_beyond (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : z.1 < -((R : ℝ) / 2) - 1) :
    featureJet (negativeMovingCoreFeatures T R) z = negativeMovingBeyondJet T R z := by
  exact featureJet_eq_readoutFirstJet_of_eqOn
    (movingTransportFeatures u.map ⟨T.Tu⟩) (contDiffOn_movingTransportFeatures u.map u.smooth ⟨T.Tu⟩)
    (negativeMovingCoreFeatures T R) movingExteriorReadout contDiff_movingExteriorReadout
    (T.leftAlign R R.property) (R : ℝ)
    (isOpen_lt continuous_fst continuous_const)
    (fun z hz hfar ↦ negativeMovingCore_beyond T R hz hfar.le) hz hfar

/-- Equality of entire first jets on the genuine open continuation exterior. -/
theorem negativeMovingCoreJet_central (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : -((R : ℝ) / 2) + 1 < z.1) :
    featureJet (negativeMovingCoreFeatures T R) z = negativeMovingCentralJet T R z := by
  have h := featureJet_eq_readoutFirstJet_of_eqOn
    (movingTransportFeatures w.map ⟨T.Tw⟩) (contDiffOn_movingTransportFeatures w.map w.smooth ⟨T.Tw⟩)
    (negativeMovingCoreFeatures T R) movingExteriorReadout contDiff_movingExteriorReadout
    (T.rightAlign R R.property) 0 (isOpen_lt continuous_const continuous_fst)
    (fun z hz hfar ↦ by simpa only [add_zero, Prod.mk.eta] using
      negativeMovingCore_central T R hz hfar.le) hz hfar
  simpa only [add_zero, Prod.mk.eta, negativeMovingCentralJet] using h

/-- The beyond estimate takes only a fixed-component translation estimate;
the actual endpoint theorem supplies it before the signed moving conclusion. -/
theorem tendstoUniformlyOn_negativeMovingBeyondJet
    (hT : NegativeMovingFormula W forward T)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) z‖ ≤ B)
    (hJu : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) (z + (r, 0)) -
        featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) z‖ ≤ ε)
    (a : Ici T.start) :
    TendstoUniformlyOn (negativeMovingBeyondJet T) (negativeMovingBeyondJet T a)
      (𝓝 a) Floer.closedStrip := by
  obtain ⟨B,hB⟩ := hBu
  exact tendstoUniformlyOn_readoutFirstJet_translated movingExteriorReadout
    contDiff_movingExteriorReadout _ (continuous_negativeMovingAlignments T hT).1
    (fun R : Ici T.start ↦ (R : ℝ)) continuous_subtype_val _ hB hJu a

/-- The fixed continuation component requires only its original ambient
first-jet bound and its same certified transports. -/
theorem tendstoUniformlyOn_negativeMovingCentralJet
    (hT : NegativeMovingFormula W forward T)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (negativeMovingCentralJet T) (negativeMovingCentralJet T a)
      (𝓝 a) Floer.closedStrip := by
  obtain ⟨B,hB⟩ := exists_movingTransportFeatures_jet_bound w.map w.smooth hBw
    ⟨T.Tw⟩ T.Tw_certified
  exact tendstoUniformlyOn_readoutFirstJet_fixed movingExteriorReadout
    contDiff_movingExteriorReadout _ (continuous_negativeMovingAlignments T hT).2 _ hB a

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output}
  {u : Strip P y x} (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

def positiveMovingCoreFeatures (R : Ici T.start) : C(Square, Core) :=
  ⟨fun q ↦ (incl (positiveBreakingPreglue C w u R q), (T.field R R.property).matrixMap q),
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp
      (positiveBreakingPreglue C w u R).continuous).prodMk (T.field R R.property).matrixMap.continuous⟩

def positiveMovingCentralJet (R : Ici T.start) (z : Point) :=
  readoutFirstJet movingExteriorReadout (T.leftAlign R R.property, z.2,
    featureJet (movingTransportFeatures w.map ⟨T.Tw⟩) z)

def positiveMovingBeyondJet (R : Ici T.start) (z : Point) :=
  readoutFirstJet movingExteriorReadout (T.rightAlign R R.property, z.2,
    featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) (z.1 - R, z.2))

theorem positiveMovingCore_central (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : z.1 ≤ (R : ℝ) / 2 - 1) :
    stripMap (positiveMovingCoreFeatures T R) z =
      movingExteriorReadout (T.leftAlign R R.property, z.2,
        stripMap (movingTransportFeatures w.map ⟨T.Tw⟩) z) := by
  apply Prod.ext
  · exact congrArg incl ((T.preglue_at.at_length R R.property).central z hz hfar)
  · funext i
    change stripMap (T.field R R.property).matrixMap z i =
      stripMap (⟨T.Tw⟩ : StripProductTransport (sphereCoordsC w.map)).matrixMap z i *
        T.leftAlign R R.property i
    simpa only [stripMap, RotationField.matrixMap, StripProductTransport.matrixMap,
      ContinuousMap.coe_mk] using T.frame_central R R.property i z hz hfar

theorem positiveMovingCore_beyond (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : (R : ℝ) / 2 + 1 ≤ z.1) :
    stripMap (positiveMovingCoreFeatures T R) z =
      movingExteriorReadout (T.rightAlign R R.property, z.2,
        stripMap (movingTransportFeatures u.map ⟨T.Tu⟩) (z.1 - R, z.2)) := by
  apply Prod.ext
  · have h := (T.preglue_at.at_length R R.property).beyond z hz hfar
    have hshift : z - ((R : ℝ), 0) = (z.1 - (R : ℝ), z.2) := by
      apply Prod.ext
      · simp only [Prod.fst_sub]
      · simp only [Prod.snd_sub, sub_zero]
    exact congrArg incl (by simpa only [hshift, stripMap] using h)
  · funext i
    change stripMap (T.field R R.property).matrixMap z i =
      stripMap (⟨T.Tu⟩ : StripProductTransport (sphereCoordsC u.map)).matrixMap
        (z.1 - (R : ℝ), z.2) i * T.rightAlign R R.property i
    simpa only [stripMap, RotationField.matrixMap, StripProductTransport.matrixMap,
      ContinuousMap.coe_mk] using T.frame_beyond R R.property i z hz hfar

theorem positiveMovingCoreJet_central (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : z.1 < (R : ℝ) / 2 - 1) :
    featureJet (positiveMovingCoreFeatures T R) z = positiveMovingCentralJet T R z := by
  have h := featureJet_eq_readoutFirstJet_of_eqOn
    (movingTransportFeatures w.map ⟨T.Tw⟩) (contDiffOn_movingTransportFeatures w.map w.smooth ⟨T.Tw⟩)
    (positiveMovingCoreFeatures T R) movingExteriorReadout contDiff_movingExteriorReadout
    (T.leftAlign R R.property) 0 (isOpen_lt continuous_fst continuous_const)
    (fun z hz hfar ↦ by simpa only [add_zero, Prod.mk.eta] using
      positiveMovingCore_central T R hz hfar.le) hz hfar
  simpa only [add_zero, Prod.mk.eta, positiveMovingCentralJet] using h

theorem positiveMovingCoreJet_beyond (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hfar : (R : ℝ) / 2 + 1 < z.1) :
    featureJet (positiveMovingCoreFeatures T R) z = positiveMovingBeyondJet T R z := by
  have h := featureJet_eq_readoutFirstJet_of_eqOn
    (movingTransportFeatures u.map ⟨T.Tu⟩) (contDiffOn_movingTransportFeatures u.map u.smooth ⟨T.Tu⟩)
    (positiveMovingCoreFeatures T R) movingExteriorReadout contDiff_movingExteriorReadout
    (T.rightAlign R R.property) (-(R : ℝ)) (isOpen_lt continuous_const continuous_fst)
    (fun z hz hfar ↦ by simpa only [sub_eq_add_neg] using
      positiveMovingCore_beyond T R hz hfar.le) hz hfar
  simpa only [← sub_eq_add_neg, positiveMovingBeyondJet] using h

theorem tendstoUniformlyOn_positiveMovingCentralJet
    (hT : PositiveMovingFormula W forward T)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (positiveMovingCentralJet T) (positiveMovingCentralJet T a)
      (𝓝 a) Floer.closedStrip := by
  obtain ⟨B,hB⟩ := exists_movingTransportFeatures_jet_bound w.map w.smooth hBw
    ⟨T.Tw⟩ T.Tw_certified
  exact tendstoUniformlyOn_readoutFirstJet_fixed movingExteriorReadout
    contDiff_movingExteriorReadout _ (continuous_positiveMovingAlignments T hT).1 _ hB a

theorem tendstoUniformlyOn_positiveMovingBeyondJet
    (hT : PositiveMovingFormula W forward T)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) z‖ ≤ B)
    (hJu : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) (z + (r, 0)) -
        featureJet (movingTransportFeatures u.map ⟨T.Tu⟩) z‖ ≤ ε)
    (a : Ici T.start) :
    TendstoUniformlyOn (positiveMovingBeyondJet T) (positiveMovingBeyondJet T a)
      (𝓝 a) Floer.closedStrip := by
  obtain ⟨B,hB⟩ := hBu
  have h := tendstoUniformlyOn_readoutFirstJet_translated movingExteriorReadout
    contDiff_movingExteriorReadout _ (continuous_positiveMovingAlignments T hT).2
    (fun R : Ici T.start ↦ -(R : ℝ)) continuous_subtype_val.neg _ hB hJu a
  unfold positiveMovingBeyondJet
  simpa only [sub_eq_add_neg] using h

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
