module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreExtension
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLinearWithSource

/-! Equality on a genuine generator for the SAME supplied marked-source
extension. The original f, Q, delta, kappa, bounded reader and core map are
not reselected. Backread and agreement are exactly the fields of the
published extension_of_source theorem. Arbitrary old lifts, other exterior
masks and the old marked-domain restriction remain separate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μS" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jD" => surfaceJet compactDiscNorm Floer.closedDisc

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)
  (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))
  (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "side" => c.2.1
local notation "q" => ordinaryMarkedDiscArmSource s c f node ε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "CoreD" => ordinaryDiscArmSmoothGenerators planesD
local notation "Xold" => StripW1p δ (Qₓ).native.chart.planes 4
local notation "Xmeas" => FaceConformalW1p side node ε δ (Qₓ).native.chart.planes
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

/-- On one genuine generator the canonical measured extension equals
ANY represented b with the same localized physical Ψ jets. No uniqueness
of the existential automorphism is invoked: f is a fixed input throughout.
This proves the old hLift only when UD is this same canonical Lε. -/
theorem ordinaryMarkedDiscArm_plateau_extension_eq_localized_core
    (κ : Point → ℝ)
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
    (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
    (hR : ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
      (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD] jD ξ →
      ∀ w : Floer.closedDisc, R v w = ξ w)
    (U : CoreD →ₗ[ℝ] Xold)
    (hU : ∀ v : CoreD,
      ((U v).val : Point → Fibre × Fibre × Fibre) =ᵐ[μS]
        stripJet δ (ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val))
    (L₀ : Vdisc →L[ℝ] Xold) (Lε : Vdisc →L[ℝ] Xmeas)
    (hBack : ∀ v : Vdisc, (Qₓ).sourceEquiv.symm (Lε v) = L₀ v)
    (hAgree : ∀ v : CoreD, L₀ v.val = U v)
    (v : CoreD) (ξ : ℂ → Fibre)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hξJet : (v.val.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD] jD ξ)
    (b : Xmeas)
    (hbJet : (((Qₓ).sourceEquiv.symm b).val : Point → Fibre × Fibre × Fibre) =ᵐ[μS]
      stripJet δ (fun z : Point ↦ κ z • (Qₓ).frame 0 z
        (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z))) :
    Lε v.val = b := by
  let u := ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val
  let Ψ := fun z : Point ↦ (Qₓ).frame 0 z
    (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z)
  have hEq : EqOn u (fun z ↦ κ z • Ψ z) Floer.closedStrip := by
    intro z hz
    have hv : R v.val ⟨q z,hq hz⟩ = ξ (q z) :=
      hR ξ v.val hξ hξJet ⟨q z,hq hz⟩
    simp only [u,Ψ,ordinaryMarkedDiscArmCoreValue,dite_eq_left hz,
      ordinaryMarkedDiscArmPhysicalOldTangent]
    rw [hv]
  have hJets {z : Point} (hz : z ∈ Floer.closedStrip) :
      stripJet δ u z = stripJet δ (fun w ↦ κ w • Ψ w) z := by
    rw [stripJet,stripJet,hEq hz,fderivWithin_congr' hEq hz]
  apply (Qₓ).sourceEquiv.symm.injective
  rw [hBack,hAgree]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hU v,hbJet,Floer.openStrip_ae] with z hu hb hz
  rw [hu,hb]
  exact hJets (Ioo_subset_Icc_self hz)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArm_plateau_extension_eq_localized_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMarkedDiscArm_plateau_extension_eq_localized_core
