module

public import JainFirst.Floer.RoundDiscProductTrineEquatorSection
public import JainFirst.Floer.RoundDiscProductEquatorVariation
public import JainFirst.Floer.RoundDiscProductStateVariation
public import JainFirst.Floer.RoundDiscProductTrineEquatorRawVariation
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductEquatorVariation
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube

/-! The exact product physical state variation on represented raw jets. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "V₁" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "K" => closedBall (0 : ℂ) 1
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" => roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "fstₗ" => ContinuousLinearMap.fst ℝ V₁ V₂
local notation "sndₗ" => ContinuousLinearMap.snd ℝ V₁ V₂

/-- The genuine state derivative of the verified product map uses the same
inverse vertical frame as the physical product section. -/
theorem roundTrineEquatorNativeVariation (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (x v : W(i))
    (hx₁ : (E(i) x).1 ∈ d.U) (hx₂ : (E(i) x).2 ∈ roundDiscEquatorNativeRegion hq)
    (ξ : ℂ → V₁ × V₂) (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hv : (v.val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet ξ) (z : K) :
    HasMFDerivAt 𝓘(ℝ) Iₚ (fun s : ℝ ↦ m(hq,d,a) (x + s • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((roundTrineEquatorNativeFrame hq i d a x z).symm (ξ z) : V₁ × V₂)) := by
  obtain ⟨he₁, he₂⟩ := roundTrineEquator_represented_factors i v ξ hξ hv
  refine roundDiscProductStateVariation (E := V₁) (F := V₂)
    (I := triangleModel) (J := 𝓡 2) (p := (q : ℝ≥0∞))
    (P := roundTrineAmbientPlanes i) (Q := roundDiscEquatorNativePlanes)
    d.map (roundDiscEquatorNativeMap hq a) x v z (ξ z)
    (d.frame (E(i) x).1 z) (roundDiscEquatorNativeFrame hq a (E(i) x).2 z) ?_ ?_
  · exact d.frame_variation (E(i) x).1 hx₁ (fstₗ ∘ ξ) (E(i) v).1
      ((fstₗ).contDiff.comp_contDiffOn hξ) he₁ z z.property
  · exact roundDiscEquatorNativeVariation hq a hx₂ (E(i) v).2
      ((sndₗ).contDiff.comp_contDiffOn hξ) he₂ z

/-- Revision-43 compatibility name for the already proved actual raw
factor projection. The original variation theorem/signature is retained. -/
theorem roundTrineEquatorNativeVariation_raw_split (i : Fin 3)
    (x : W(i)) {ξ : ℂ → V₁ × V₂} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hx : (x.val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet ξ) :
    (((E(i) x).1).val : ℂ → V₁ × V₁ × V₁) =ᵐ[μ] jet (fun z ↦ (ξ z).1) ∧
      (((E(i) x).2).val : ℂ → V₂ × V₂ × V₂) =ᵐ[μ] jet (fun z ↦ (ξ z).2) := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    using roundTrineEquator_represented_factors i x ξ hξ hx

end JainFirst.NativeInterface.V2
