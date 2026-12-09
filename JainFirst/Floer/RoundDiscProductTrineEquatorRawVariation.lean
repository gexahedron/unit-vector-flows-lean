module

public import JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
public import JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductTube

/-! Exact raw projection onto the genuine smooth field representatives
of the completed product graph. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "V₁" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "fstₗ" => ContinuousLinearMap.fst ℝ V₁ V₂
local notation "sndₗ" => ContinuousLinearMap.snd ℝ V₁ V₂

/-- Actual raw first-jet representation persists under each product projection. -/
theorem roundTrineEquator_represented_factors (i : Fin 3) (v : W(i))
    (ξ : ℂ → V₁ × V₂) (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hv : (v.val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet ξ) :
    (((E(i) v).1.val : ℂ → V₁ × V₁ × V₁) =ᵐ[μ] jet (fstₗ ∘ ξ)) ∧
      (((E(i) v).2.val : ℂ → V₂ × V₂ × V₂) =ᵐ[μ] jet (sndₗ ∘ ξ)) :=
  roundDiscProduct_represented_factors (E := V₁) (F := V₂) (p := (q : ℝ≥0∞))
    (P := roundTrineAmbientPlanes i) (Q := roundDiscEquatorNativePlanes) v hξ hv

end JainFirst.NativeInterface.V2
