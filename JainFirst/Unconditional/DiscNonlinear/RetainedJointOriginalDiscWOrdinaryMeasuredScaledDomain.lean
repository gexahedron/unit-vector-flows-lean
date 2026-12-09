module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficients

/-! A genuine domain for the same W's scaled finite G/Z. The
ordinary primary is unchanged, so its native coefficient-domain
proof serves the two scaled first derivatives and the extra scale. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "mₓ" => ordinaryDiscFaceCore c.2.2 node hε
local notation "Tₓ" => ((W.ordinary s).frames c).transport node ε hε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "aₓ" => faceSourceFactor c.2.1 node ε
local notation "Jₓ" => (P.data s).complexStructure

/-- Keep the exact physical coefficient domain of W while allowing
both measured first-jet slots, plus the Hamiltonian/scale factor. -/
theorem ordinaryMeasured_scaled_finite_coefficient_domain
    (hDomains : W.PhysicalDomains) :
    ∃ U : Set Features, IsOpen U ∧
      MapsTo (fun z : Point ↦
        let j : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G Aₓ mₓ Tₓ z
        (((j.1,(aₓ z • j.2.1,aₓ z • j.2.2)),aₓ z) : Features)) Floer.closedStrip U ∧
      ContDiffOn ℝ ∞ (nativeDiscScaledSpatialPrincipal G φ Aₓ mₓ Jₓ)
        (U ×ˢ ball (0 : Fibre) (Qₓ).native.tube.radius) ∧
      ContDiffOn ℝ ∞ (nativeDiscScaledSpatialZeroth G φ Aₓ mₓ Jₓ)
        (U ×ˢ ball (0 : Fibre) (Qₓ).native.tube.radius) := by
  obtain ⟨U₀,hU₀,hDom⟩ := hDomains.1 s
  obtain ⟨hRange,hProd⟩ := hDom c node ε hε
  let U : Set Features := (fun q : Features ↦ q.1.1) ⁻¹' U₀ c
  have hU : IsOpen U := (hU₀ c).preimage (continuous_fst.comp continuous_fst)
  have hR : (Qₓ).native.tube.radius = W.radius := W.ordinaryMeasured_original_radius s c node ε hε
  have he : U ×ˢ ball (0 : Fibre) (Qₓ).native.tube.radius ⊆
      nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ mₓ := by
    rw [hR]
    intro q hq
    exact hProd ⟨hq.1,hq.2⟩
  refine ⟨U,hU,?_,
    (contDiffOn_nativeDiscScaledSpatialPrincipal G φ Aₓ mₓ Jₓ).mono he,
    (contDiffOn_nativeDiscScaledSpatialZeroth G φ Aₓ mₓ Jₓ).mono he⟩
  intro z _
  exact hRange (mem_range_self (stripParameter z.1,chordParameter z.2))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_scaled_finite_coefficient_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_scaled_finite_coefficient_domain

end JainFirst.Unconditional.DiscNonlinear
