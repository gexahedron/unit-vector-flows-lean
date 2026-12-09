module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreOnSlice

/-! SOURCE-ONLY one-point reader leaf for the same original V6 branch.
The single replacement is the certified compact reader value at q(z).
The old map, time map, inverse frame and actual Q frame are untouched.
No completed-state representative is constructed, no raw chart is recast,
and no derivative, cutoff, density, norm or inverse statement is inferred. -/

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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Vdisc" => RealCompactDiscW1p (p := 4) d.planes

variable (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "Q" => W.ordinaryMeasured s c node ε hε
local notation "q" => ordinaryMarkedDiscArmSource s c f node ε

/-- At an actual closed-strip point, the V6 reader certificate identifies
the literal CoreValue with κ times the genuine physical reader of the
SAME represented marked-source vector. No smooth representative for an
arbitrary vector, or global derivative readback, is asserted. -/
theorem ordinaryMarkedDiscArmCoreValue_eq_physical_at
    (reader : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
    (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
    (κ : Point → ℝ) (vd : d.source) (ξ : ℂ → Fibre)
    (hReader : ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) reader)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hξJet : (vd.val.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD]
      surfaceJet compactDiscNorm Floer.closedDisc ξ)
    (z : Point) (hz : z ∈ Floer.closedStrip) :
    ordinaryMarkedDiscArmCoreValue W s c d.disc d.marked.toGraphDiscSection
      f node ε hε reader hq κ vd.val z =
      κ z • (Q).frame 0 z (ordinaryMarkedDiscArmPhysicalOldTangent s c d.disc
        d.marked.toGraphDiscSection f node ε ξ z) := by
  have hvRead : reader vd.val ⟨q z,hq hz⟩ = ξ (q z) :=
    hReader ξ vd.val hξ hξJet ⟨q z,hq hz⟩
  simp only [ordinaryMarkedDiscArmCoreValue,dite_eq_left hz,
    ordinaryMarkedDiscArmPhysicalOldTangent]
  rw [hvRead]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmCoreValue_eq_physical_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArmCoreValue_eq_physical_at
