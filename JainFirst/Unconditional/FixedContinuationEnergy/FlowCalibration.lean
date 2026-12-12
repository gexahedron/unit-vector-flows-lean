module

public import JainFirst.Unconditional.FixedContinuationEnergy.WindingEquality
public import JainFirst.Pairwise.NativeCylindricalFactorTransport
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Pairwise.NativeCylindricalFactorTransport
import all JainFirst.Floer.V4.Cards.Generators2Tangents

/-! Transport the area and the determinant winding around the same
relative disc. This also applies to compositions of Hamiltonian time maps. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

variable (P : StripData (sphereProductForm D))
  (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

open CategoryTheory NativeCylindricalFactor CrossBlock ContinuationWeight
local notation "Zₘ" => ModuleCat.of ℤ ℤ

include hB in
theorem flow_calibrated (h : Calibrated B) :
    Calibrated (chordFinalLowerBrane P B) := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  let A := moving P B 1
  let hA := moving_valid P B hB 1
  let β : SmoothEmbedding B.model Iₛ ∞ B.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding B.embedding hB.2.1.isSmoothEmbedding
  let γ : SmoothEmbedding B.model Iₛ ∞ B.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding (chordFlow P 0 1 ∘ B.embedding)
      hA.2.1.isSmoothEmbedding
  have hb : mpullback B.model Iₛ β (sphereProductForm D).val = 0 :=
    mpullback_eq_zero_of_isLagrangianMap (hωD).isNondegenerate hB.2.1.isLagrangianMap
  have hg : mpullback B.model Iₛ γ (sphereProductForm D).val = 0 :=
    mpullback_eq_zero_of_isLagrangianMap (hωD).isNondegenerate hA.2.1.isLagrangianMap
  let f := chordTimeDiffeomorph P (hωD).isNondegenerate 0 1
  have he (x : Target) : f x = chordFlow P 0 1 x :=
    chordTimeDiffeomorph_apply P (hωD).isNondegenerate 0 1 x
  have hf : mpullback Iₛ Iₛ f (sphereProductForm D).val = (sphereProductForm D).val := by
    rw [funext he]
    exact chordFlow_mpullback P hωD 0 1
  have hβ : ∀ x, f (β x) = γ x := fun x ↦ he (β x)
  let r := factorPairIso f β γ hβ
  have hw := winding_transport P B hB A hA rfl r.hom he
  intro _ z
  obtain ⟨z₀, hz⟩ := (TopPair.singularHomologyMapIso Zₘ r 2).toLinearEquiv.surjective z
  change TopPair.singularHomologyMap r.hom Zₘ 2 z₀ = z at hz
  rw [← hz]
  calc
    _ = factorArea ωD (product_closed D) β hb z₀ :=
      factorArea_transport f β γ hβ ωD (product_closed D) hb ωD (product_closed D) hg hf z₀
    _ = Real.pi * (complexLineSectionWinding (braneThom B hB) z₀ : ℝ) := h hB z₀
    _ = _ := by rw [hw]; rfl

end JainFirst.Unconditional.FixedContinuationEnergy
