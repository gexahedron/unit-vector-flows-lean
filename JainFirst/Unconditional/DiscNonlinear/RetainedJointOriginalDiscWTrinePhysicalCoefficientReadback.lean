module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledFiniteCoefficientControl
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation

/-! Exact all-region equation for the same local-S chart and fixed
original face midpoint. No compactness theorem is needed here. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Tag" => RetainedOriginalTrineDiscCarrier F aL
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "Input" => (Bkg × E₃)
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "b₀[" j "]" => TrineFace.preglue j.2.2 0 (one_pos : (0:ℝ)<1)

/-- Fixed local-S physical principal at the same face midpoint. -/
def trineFixedPhysicalPrincipal (j : Tag) : Input → E₃ →L[ℝ] E₃ :=
  scaledTrineFacePrincipal (b₀[j]) (F.data aL)

/-- Fixed local-S lower term with the exact scaled Hamiltonian. -/
def trineFixedPhysicalZeroth (j : Tag) : Input → E₃ :=
  scaledTrineFaceZeroth (b₀[j]) (F.data aL)

def trineActualScaledBackground (W : RetainedJointOriginalDiscW P δ) (j : Tag)
    (node ε : ℝ) (hε : 0 < ε) (z : Point) : Bkg :=
  scaled_trine_native_feature ((W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε)
    j.2.1 node ε z

/-- The true Gram domain of the fixed finite coefficients for this tag. -/
def trineFixedPhysicalDomain (j : Tag) : Set Input :=
  scaledTrineFaceFeatureDomain (b₀[j])

theorem trineFixedPhysicalDomain_isOpen (j : Tag) :
    IsOpen (trineFixedPhysicalDomain j) := by
  change IsOpen ((fun q : Input ↦ (q.1.2.1,q.2)) ⁻¹' trineSpatialResidualDomain (b₀[j]))
  exact (isOpen_trineSpatialResidualDomain (b₀[j])).preimage
    (continuous_fst.snd.fst.prodMk continuous_snd)

/-- The actual local-S completed equation on every regional state,
with both finite coefficients held fixed at the original face's
physical midpoint. -/
theorem RetainedJointOriginalDiscW.trinePhysicalEquation_ae_fixed_midpoint
    (W : RetainedJointOriginalDiscW P δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (hW : W.PhysicalDomains) (j : Tag) (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    let β := trineActualScaledBackground W j node ε hε
    ∀ b ∈ Q.region, (Q.equation b : Point → E₃) =ᵐ[faceConformalMeasure j.2.1 node ε] fun z ↦
      (Q.measuredJets b z).2.1 +
        trineFixedPhysicalPrincipal j (β z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        Real.exp (δ * |z.1|) • trineFixedPhysicalZeroth j (β z,Q.readValue b z) := by
  dsimp only
  intro b hb
  let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
  let f := TrineFace.preglue j.2.2 node hε
  let T := (W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε
  obtain ⟨K₀,U₀,_,_,hKU,hDom⟩ := hW.2 j.1
  obtain ⟨hP,hQR,hTube,S,hSame,_⟩ := (W.trine j.1 j.2.1 j.2.2 node ε hε).property
  have hRadius : S.radius = W.radius := (literal_tube_pair_eq Q.native.tube S hP hSame
    (F.data aL) (0,0) 0).1.symm.trans hQR
  obtain ⟨hRange,hSub⟩ := hDom j.2.1 j.2.2 node ε hε
  have hU : U₀ ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain f := by
    rw [hRadius]
    exact hSub
  have hEq := trine_measured_equation_ae_scaled_finite_coefficients Q T S hP hSame hTube
    (preglue_smooth j.2.2 node hε) U₀ (hRange.trans hKU) hU hb
  have hm : f o = (b₀[j]) o :=
    (preglue_spatial_midpoint_eq_original_chord hεL hπ j.2.2 node hε).trans
      (preglue_spatial_midpoint_eq_original_chord hεL hπ j.2.2 0 one_pos).symm
  obtain ⟨heG,heZ⟩ := scaledTrineFaceCoefficients_eq_of_midpoint (F.data aL) f (b₀[j]) hm
  filter_upwards [hEq] with z hz
  rw [heG,heZ] at hz
  exact hz


/-- info: 'JainFirst.Unconditional.DiscNonlinear.trineFixedPhysicalDomain_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trineFixedPhysicalDomain_isOpen

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trinePhysicalEquation_ae_fixed_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.trinePhysicalEquation_ae_fixed_midpoint

end JainFirst.Unconditional.DiscNonlinear
