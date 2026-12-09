module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmCoreValuePhysical
import JainFirst.NativeInterface.V2.StripJetCongruence

/-! The three raw jets of the actual original V6 smooth generator. The
single explicit telescope avoids reconstructing the marked chart for each
section variable. The raw operand has its original Lp type and the physical
operand its original fibre type; no state, cutoff or lift is changed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace DiscRightInverse
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μS" => ((volume : Measure Point).restrict Floer.openStrip)

local notation "V6F[" X "]" => (Dart X → EuclideanSpace ℝ (Fin 2))
local notation "V6J[" X "]" => (V6F[X] × V6F[X] × V6F[X])

/-- Read all three physical raw slots from the V6 certificate for the
same original marked generator. At the producer the implicit raw argument
is literally the measured back-read of its bounded map on the old slice. -/
theorem ordinaryMarkedDiscArm_rawJets_of_certified_original_reader
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
    {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
    (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
    (c : RetainedOrdinaryDiscCarrier P s)
    (d : DiscFaceChart
    (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (μL := ordinaryFaceMaslov G φ s c.2.1)
    (p₀ := sideChordPoint c.1 c.2.1)
    (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E))
    (c.2.2 : OrdinaryFaceFibre G φ P s c.1 c.2.1) (4 : ℝ≥0∞))
    (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)
    (reader : (RealCompactDiscW1p (p := 4) d.planes) →L[ℝ] C(Floer.closedDisc,V6F[E]))
    (hq : MapsTo (ordinaryMarkedDiscArmSource s c f node ε) Floer.closedStrip Floer.closedDisc)
    (κ : Point → ℝ) (vd : d.source) (ξ : ℂ → V6F[E])
    {raw : StripW1p δ (W.ordinaryMeasured s c node ε hε).native.chart.planes 4}
    (hReader : ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) reader)
    (hCore : ordinaryMarkedDiscArmPlateauGeneratorRawReadback W s c d.disc
      (planesD := d.planes) d.marked.toGraphDiscSection f node ε hε reader hq κ vd.val raw)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hξJet : (vd.val.val : ℂ → V6J[E]) =ᵐ[μD]
      surfaceJet compactDiscNorm Floer.closedDisc ξ) :
    @Filter.EventuallyEq Point V6J[E] (MeasureTheory.ae μS)
      (fun z : Point ↦ (raw.val : Lp V6J[E] 4 μS) z)
      (stripJet (E := V6F[E]) δ (fun z : Point ↦
        (κ z • (W.ordinaryMeasured s c node ε hε).frame 0 z
          (ordinaryMarkedDiscArmPhysicalOldTangent s c d.disc
            d.marked.toGraphDiscSection f node ε ξ z) : V6F[E]))) := by
  refine Filter.EventuallyEq.trans hCore.2.1 ?_
  filter_upwards [Floer.openStrip_ae] with z hz
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  refine (stripJet_eqOn_closedStrip_of_eqOn (E := V6F[E]) δ ?_) hc
  intro w hw
  exact ordinaryMarkedDiscArmCoreValue_eq_physical_at
    W s c d f node ε hε reader hq κ vd ξ hReader hξ hξJet w hw

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArm_rawJets_of_certified_original_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArm_rawJets_of_certified_original_reader
