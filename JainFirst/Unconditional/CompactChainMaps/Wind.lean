module
public import JainFirst.Unconditional.FixedContinuationEnergy.FlowCalibration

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

/-! Even winding for a brane is preserved under the actual Hamiltonian time map. -/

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


def EvenWinding (A : BraneData Iₛ Target) : Prop :=
  ∀ (hA : A.Valid (hωD).isNondegenerate) (z : DiscClass (M := Target) A.support),
    Even (complexLineSectionWinding (braneThom A hA) z)

def EvenOn (B : BraneData Iₛ Target) {L : Set Target}
    (hL : B.support = L) (hB : B.Valid (hωD).isNondegenerate) : Prop :=
  ∀ z : DiscClass (M := Target) L,
    Even (complexLineSectionWinding
        (determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of Target) L)
          (C := Det) (exists_sphereProductBraneDeterminantSquareSection B hB).choose
          (exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.1
          (fun x ↦ ne_zero_of_mem_determinantSquareRay
            ((exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.2
              ⟨x.val,hL.symm ▸ x.property⟩))) z)

theorem winding_of_support {U : BraneData Iₛ Target} {L : Set Target}
    {hL : U.support = L} {hU : U.Valid (hωD).isNondegenerate}
    (h : EvenOn U hL hU) : EvenWinding U := by
  subst L
  exact fun _ ↦ h

include hB in
theorem flow_even_winding (h : EvenWinding B) :
    EvenWinding (chordFinalLowerBrane P B) := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  let A := moving P B 1
  let hA := moving_valid P B hB 1
  let β : SmoothEmbedding B.model Iₛ ∞ B.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding B.embedding hB.2.1.isSmoothEmbedding
  let γ : SmoothEmbedding B.model Iₛ ∞ B.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding (chordFlow P 0 1 ∘ B.embedding)
      hA.2.1.isSmoothEmbedding
  let f := chordTimeDiffeomorph P (hωD).isNondegenerate 0 1
  have he (x : Target) : f x = chordFlow P 0 1 x :=
    chordTimeDiffeomorph_apply P (hωD).isNondegenerate 0 1 x
  have hβ : ∀ x, f (β x) = γ x := fun x ↦ he (β x)
  let r := factorPairIso f β γ hβ
  have hw := winding_transport P B hB A hA rfl r.hom he
  intro _ z
  obtain ⟨z₀, hz⟩ := (TopPair.singularHomologyMapIso Zₘ r 2).toLinearEquiv.surjective z
  change TopPair.singularHomologyMap r.hom Zₘ 2 z₀ = z at hz
  rw [← hz]
  change Even (complexLineSectionWinding (braneThom A hA) (TopPair.singularHomologyMap r.hom Zₘ 2 z₀))
  have ht := h hB z₀
  rw [hw] at ht
  exact ht

end JainFirst.Unconditional.FixedContinuationEnergy
