module

public import JainFirst.Unconditional.TrineCollarSobolev.ConfiguredTarget
public import JainFirst.Unconditional.TrineCollarSobolev.ConfiguredRawState

/-! Complete fixed-parameter Sobolev evidence for the actual original
local-S unary collar, without reselecting the strip, packet or weight. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
  JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeBaseStage JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Fibre" => TrineArcFibre
local notation "Jets" => Fibre × Fibre × Fibre
local notation "Planes" => JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε : ℝ} {rate δ : ℝ} {hδ : 0 < δ}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily C hδ)
  (b : TrineHeightBrokenConfigurations (F.data a))
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)
  (gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ)
  (hAcceptance : PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap)

local notation "G" => NativeRetainedUnaryGeometry.Trine.geometry F a
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t
local notation "hrNeck" => K.original_neck_le.trans (rNeck).property.le

include hAcceptance in
/-- At every actual retained local-S collar parameter, the same native
unary solution has Sobolev realization, and its unchanged original source
is exactly the polygon completion. The original correction contributes
its own three weighted jets, with no substitution of a nearby state. -/
theorem trineOriginalCollarSobolevAndCompletedSource :
    let Z := C.regionalZero b (rNeck).val hrNeck
    let U := trineOriginalUnaryConfiguration K b t d
    let u := U.val.2.solution.toFun
    let q := trineOriginalUnaryMap C b (rNeck).val hrNeck d
    let B := trineOriginalUnaryFrame C b (rNeck).val hrNeck d
    let data := originalUnarySobolevData d δ
    let e := unarySobolevSourceEquiv d hδ.le (Planes A b (rNeck).val) 4
    U.val.1 = d ∧ EqOn u q d.surface ∧
      SobolevRealization ((unaryMarkedData G (![false,true] : Fin 2 → Bool) U.val.1).1)
        data δ (min (gap b.1) (gap b.2.1)) 4 trineOriginalUnaryBranes u
        (trineOriginalRebasedFrame q u B) (trineOriginalUnaryPlanes (A := A) b (rNeck).val d) ∧
      ((e Z.correction).val : ℂ → Jets) =ᵐ[data.measure]
        weightedJet data d (trineOriginalUnaryDisplacement C b (rNeck).val hrNeck d) ∧
      ∀ w, Real.exp (-(2 * δ)) * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖w‖ := by
  dsimp only
  obtain ⟨hD,hMap⟩ := trineOriginalUnaryConfiguration_readback K b t d
  exact ⟨hD,hMap,trineOriginalConfiguredSobolevRealization_originalData K b t d gap hAcceptance,
    trineOriginalUnaryCorrection_completedJet C b (rNeck).val hrNeck d hδ,
    fun w ↦ trineOriginalUnarySourceNorms (A := A) (hδ := hδ.le) b (rNeck).val d w⟩

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalCollarSobolevAndCompletedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalCollarSobolevAndCompletedSource
