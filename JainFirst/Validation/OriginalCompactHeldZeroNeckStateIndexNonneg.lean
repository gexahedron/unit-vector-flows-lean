module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Nonnegative state index of a retained compact identity-face row

Use the centre and map equality from the zero-neck clause of CompactRegularAt.
The original weighted section is supplied, not chosen from an existential
regularity conclusion. No stationarity or claim of index zero is needed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 3200000

local instance compactZeroNeckIndexLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance compactZeroNeckIndexStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)

/-- For the original chart, hRegFace is the underlying pair equality of the
identity-face readout. It fixes both parameters and the complete native map.
The index is that of the state derivative only, without the real neck column. -/
theorem compact_zero_neck_state_index_nonneg
    {low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
    {A B : StripData (sphereProductForm (Dart Edge))}
    {Qf : CompactContinuationFamily (E := Edge) A B}
    {Qr : CompactContinuationFamily (E := Edge) B A}
    {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters} {δ : ℝ}
    {L₀ L₁ : Set (Dart Edge → UnitSphere)} {input output : HamiltonianChord A L₀ L₁}
    {c : HilbertParameters}
    (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    (a : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    (hRegFace : (p₀,a.map) = (((0 : ℝ),c),w.map))
    (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ)
    (h₀ : (j₀ : low.carrier → Target) = low.embedding)
    (h₁ : (j₁ : high.carrier → Target) = high.embedding)
    (hu : u'.map = a.map)
    (hGeom : Nonempty (FixedSphereProductReadoutGeometry P.reference))
    (hFred : P.linearization.IsFredholm)
    (hδ : 0 < δ)
    (hL₀ : low.support = L₀) (hL₁ : high.support = L₁)
    (hBase : ∀ v : Strip A input output, ActualStripStateRegular low high δ v) :
    0 ≤ P.linearization.index := by
  have hT : p₀.1 = 0 := congrArg Prod.fst (congrArg Prod.fst hRegFace)
  have hm : u'.map = w.map := hu.trans (congrArg Prod.snd hRegFace)
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [cobordismFixedBoundary_embeddingBrane, h₀]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [cobordismFixedBoundary_embeddingBrane, h₁]
  obtain ⟨v,hv⟩ := identity_base_strip (input := input) (output := output)
    (by rw [selectedCompactRelativeData_identity]) w
  obtain ⟨H⟩ := hGeom
  have hs := P.identity_state_surjective H hT hδ low high hL₀ hL₁ hj₀ hj₁
    v (hm.trans hv) (hBase v) hFred
  obtain ⟨_,_,_,hD,_⟩ := P.nativeSection
  rw [hD.fderiv] at hs
  rw [P.linearization.index_of_surjective hs]
  exact Int.natCast_nonneg _

end Compact
end JainFirst.Unconditional.RelativeContinuationFredholm

/-- info: 'JainFirst.Unconditional.RelativeContinuationFredholm.compact_zero_neck_state_index_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeContinuationFredholm.compact_zero_neck_state_index_nonneg
