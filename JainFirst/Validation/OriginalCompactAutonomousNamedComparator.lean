module

public import JainFirst.Validation.OriginalCompactMatchedSameCentre
public import JainFirst.Unconditional.ContinuationActualIndex.CompactBranes
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips

/-!
Produce the measured comparator at an actual autonomous strip, with the
original weight, original named branes and both entire chord paths. The
auxiliary family is evaluated only at zero, where its *whole datum* is
the autonomous datum. No parameter of the paper is chosen here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
open Unconditional.ContinuationNearbyCoordinates
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre (D → Vec3)
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
attribute [local instance] matchedKeptOSameCentreLpFour matchedCentreFeatureFinite

/-- The state operator and the readout come from one calibrated centred
section. In particular a separate existential index chart will not do. -/
theorem compact_autonomous_named_comparator
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {A : StripData form}
    (fam : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A univ univ)
    (hfam : fam.data 0 = ContinuationData.ofStripData A)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {δ gp gm : ℝ} (hp : AdmissibleWeight δ gp) (hm : AdmissibleWeight δ gm)
    (hSpecPlus : EndSpectralRealization A low high (chordFlow A 0) input gp)
    (hSpecMinus : EndSpectralRealization A low high (chordFlow A 0) output gm)
    (jets : EndpointEndJets A L₀ L₁ δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧
      (∀ s v, S.frame 0 (s,0) v ∈ planes false s ↔ low.TangentAt (stripMap (S.map 0) (s,0)) v) ∧
      (∀ s v, S.frame 0 (s,1) v ∈ planes true s ↔ high.TangentAt (stripMap (S.map 0) (s,1)) v) ∧
      IsPhysicalState S (ContinuationData.ofStripData A) L ∧ L.IsFredholm ∧
      HasIndex low high A A input.val output.val u.map L.index ∧
      Nonempty (PhysicalReadout incl S Feature) := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hLowRange : range ⇑j₀ = L₀ := by
    refine Eq.trans ?_ hlow
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hHighRange : range ⇑j₁ = L₁ := by
    refine Eq.trans ?_ hhigh
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  clear hlow hhigh
  subst L₀
  subst L₁
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  have hSpecPlus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input gp := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output gm := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hStrip : ∃ v : ContinuationStrip (fam.data 0) (fun _ ↦ range ⇑j₀)
      (fun _ ↦ range ⇑j₁) input.val output.val, v.map = u.map := by
    rw [hfam]
    exact ⟨u.toContinuation,rfl⟩
  obtain ⟨v,hv⟩ := hStrip
  have hEnd : ContinuationStripFullEndJets v δ :=
    fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := input) (output := output)
      jets jets (fam.exact_negative 0) (fam.exact_positive 0)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v
  obtain ⟨planes,S,L,hMap,hLower,hUpper,hState,hFred,hCal,hRead⟩ :=
    compact_physical_comparator fam 0 j₀ j₁ hLow' hHigh' input output v hp hm
      hSpecPlus' hSpecMinus' hEnd
  rw [hLowBrane] at hLower
  rw [hHighBrane] at hUpper
  rw [hfam] at hState
  rw [hLowBrane,hHighBrane,hv] at hCal
  exact ⟨planes,S,L,hMap.trans hv,hLower,hUpper,hState,hFred,hCal,hRead⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_autonomous_named_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_autonomous_named_comparator

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
