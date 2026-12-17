module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactExistence
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.NativeInterface.V2.Strips

/-! Compact Fredholmness stated on the original named branes. The only
casts concern set membership and leave the actual chord paths, chosen
continuation solution, spectral realization, weight and section unchanged. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × FeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fredholmCompactBranesRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactBranesRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactBranesRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmCompactBranesRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmCompactBranesRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmCompactBranesContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Literal compact state derivative, retaining the native section coefficient
witness so its local zero and regularity consumers use the same section. -/
def FixedPairFredholmWitness (low high : BraneData I Target)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
    {O K : Set Target} (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (δ : ℝ) (u : C(ChordInterval × ChordInterval, Target))
    (input output : C(ChordInterval, Target)) : Prop :=
  ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
    (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
    (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
    S.map 0 = u ∧
    (∀ b t, S.map b (chordStart,t) = output t ∧ S.map b (chordFinish,t) = input t) ∧
    (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ low.support ∧
      S.map b (stripParameter s,chordFinish) ∈ high.support) ∧
    (∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
      low.TangentAt (stripMap (S.map b) (s,0)) v) ∧
    (∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
      high.TangentAt (stripMap (S.map b) (s,1)) v) ∧
    ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set HilbertParameters)) ∧
    Ψ (0,a₀) = 0 ∧ HasFDerivAt (fun x ↦ Ψ (x,a₀)) L 0 ∧
    HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧
    Nonempty (ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L) ∧
    (fderiv ℝ (fun x ↦ Ψ (x,a₀)) 0).IsFredholm

theorem exists_braneCompactContinuationSection_fredholm
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairFredholmWitness low high family a₀ δ u.map input.val output.val := by
  subst L₀
  subst L₁
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hLowRange : range ⇑j₀ = low.support := by
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hHighRange : range ⇑j₁ = high.support := by
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  let input' : HamiltonianChord Pplus (range j₀) (range j₁) :=
    ⟨input.val, hLowRange.symm ▸ input.property.1,
      hHighRange.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord Pminus (range j₀) (range j₁) :=
    ⟨output.val, hLowRange.symm ▸ output.property.1,
      hHighRange.symm ▸ output.property.2.1, output.property.2.2⟩
  let u' : ContinuationStrip (family.data a₀) (fun _ ↦ range ⇑j₀)
      (fun _ ↦ range ⇑j₁) input'.val output'.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := fun t ↦ hLowRange.symm ▸ u.atLower t
      atUpper := fun t ↦ hHighRange.symm ▸ u.atUpper t
      smooth := u.smooth
      equation := u.equation
      finiteEnergy := u.finiteEnergy }
  have hEnd' : ContinuationStripFullEndJets u' δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, u'] using hEnd
  have hSpecPlus' : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input' gapPlus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output' gapMinus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,hC,hFred⟩ :=
    exists_actualCompactContinuationSection_fredholm hω family a₀ j₀ j₁ hLow' hHigh' input' output'
      u' hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd'
  refine ⟨planes,S,Ψ,L,B,hMap,hEnds,?_,?_,?_,hSmooth,hZero,hL,hB,hC,hFred⟩
  · simpa only [hLowRange,hHighRange] using hSides
  · simpa only [hLowBrane] using hSide₀
  · simpa only [hHighBrane] using hSide₁

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_braneCompactContinuationSection_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_braneCompactContinuationSection_fredholm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
