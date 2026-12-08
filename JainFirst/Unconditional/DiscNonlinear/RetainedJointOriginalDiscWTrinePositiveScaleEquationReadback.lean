module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredHadamardFlatten
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleCentreReadback

/-! The exact local-S nonlinear equation in the flat target, on the
original retained Q region. The source transport is supplied. Both
coefficients are fixed at the literal original marked midpoint. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineArcFibre := FiniteDimensional.proper ℝ TrineArcFibre

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "side" => j.2.1

/-- For the original local-S row at any positive scale, the transported
equation is exactly its compact centre offset plus the two derivative
slots and the factored value slot. All inputs remain in the actual W. -/
theorem trineMeasured_equation_flatten_ae_fixed_factored
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.trineMeasured j.1 side j.2.2 node ε hε
    let β := trineActualScaledBackground W j node ε hε
    ∀ (g : X₀ ≃L[ℝ] FaceConformalW1p side node ε δ Q.native.chart.planes)
      (u : X₀), g u ∈ Q.region →
      ((faceConformalLpIsometry side node hε (Q.equation (g u)) :
        StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν] fun z ↦
        (discCentreInsertionSupport side node).indicator (fun p ↦
          (faceSqrtFactor side node ε p)⁻¹ • (Real.exp (δ * |p.1|) •
            trineFixedPhysicalZeroth j (β p,0))) z +
        ((g u).val z).2.1 + trineFixedPhysicalPrincipal j (β z,Q.readValue (g u) z)
          ((g u).val z).2.2 + fiberHadamardFactor (trineFixedPhysicalZeroth j)
            (β z,Q.readValue (g u) z) ((g u).val z).1 := by
  dsimp only
  intro g u hu
  let Q := W.trineMeasured j.1 side j.2.2 node ε hε
  let β := trineActualScaledBackground W j node ε hε
  let f := TrineFace.preglue j.2.2 node hε
  let f₀ := TrineFace.preglue j.2.2 0 (one_pos : (0:ℝ)<1)
  let T := (W.trineFrames j.1 side j.2.2).transport node ε hε
  obtain ⟨K,U₀,_,hU₀,hKU,hDom⟩ := hW.2 j.1
  obtain ⟨hRange,_⟩ := hDom side j.2.2 node ε hε
  obtain ⟨_,hDom₀⟩ := hDom side j.2.2 0 1 one_pos
  let U : Set Bkg := (fun q ↦ q.2.1) ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage (continuous_fst.comp continuous_snd)
  have hBg : ∀ᵐ z ∂faceConformalMeasure side node ε, β z ∈ U :=
    Eventually.of_forall fun z ↦ by
      change trineSpatialFeatures f T (stripParameter z.1,chordParameter z.2) ∈ U₀
      exact hKU (hRange (mem_range_self (stripParameter z.1,chordParameter z.2)))
  have hR : Q.native.tube.radius = W.radius :=
    W.trineMeasured_original_radius j.1 side j.2.2 node ε hε
  have hSub : U ×ˢ ball (0:Fibre) Q.native.tube.radius ⊆ scaledTrineFaceFeatureDomain f₀ := by
    rw [hR]
    intro p hp
    change (p.1.2.1,p.2) ∈ trineSpatialResidualDomain f₀
    exact hDom₀ ⟨hp.1,hp.2⟩
  have hZ : ContDiffOn ℝ ∞ (trineFixedPhysicalZeroth j)
      (U ×ˢ ball (0:Fibre) Q.native.tube.radius) :=
    (contDiffOn_scaledTrineFaceZeroth f₀ (F.data aL)).mono hSub
  have hEq := W.trinePhysicalEquation_ae_fixed_midpoint hεL hπ hW j node ε hε
  have hFact := Q.equation_ae_flattened_factored_actual_coefficients β U hU hBg
    (trineFixedPhysicalPrincipal j) (trineFixedPhysicalZeroth j) hZ hEq hu
  have hO := trineMeasured_centre_flatten_ae_fixed_scaledZ W j node hεL hπ hW hε
  filter_upwards [hFact,hO] with z hf ho
  rw [hf,ho]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.trineMeasured_equation_flatten_ae_fixed_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trineMeasured_equation_flatten_ae_fixed_factored

end JainFirst.Unconditional.DiscNonlinear
