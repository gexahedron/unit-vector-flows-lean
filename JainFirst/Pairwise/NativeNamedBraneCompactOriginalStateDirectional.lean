module

public import JainFirst.Pairwise.NativeCompactPhysicalOriginalStateDirectional
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityBranes
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
import all JainFirst.NativeInterface.V2.Strips

/-!
UNCOMPILED research candidate. This is the original-state compact directional
attachment on the paper's actual named BraneData. The full brane record
equalities are proved from the original embeddings. The universal C,x
interface is rewritten before applying it to the supplied original chart.
No chart, state, family, physical chord, weight or phase is selected again.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

local instance namedCompactOriginalStateJetProper :
    ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

/-- The supplied original state has every directional Fredholm operator and
bounded right inverse in the original spectral window. Both named branes are
kept as complete records; equality of supports alone is never used to
identify their tangent spaces. -/
theorem exists_namedBraneCompactOriginalState_directional_rightInverse
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    (a : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    (u : ContinuationStrip (family.data a)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a' (v : ContinuationStrip (family.data a')
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val),
      ContinuationStripFullEndJets v δ)
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) input.val output.val}
    {x : StripW1p δ C.planes 4}
    (g : ChartReadoutGeometry (X := X) incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = u.map)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x)) :
    ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
      (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
        N z j = spatialCoefficientFirstJet
          (fun p ↦ C.coefficients.principal (a,p))
          (fun p ↦ C.coefficients.zeroth (a,p))
          (C.coefficients.background z) (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q)
            Floer.closedStrip z (0,1)) j) ∧
      fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x =
        stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : Fibre, N z (0,v,0) = v) ∧
      ∀ α, |α| ≤ δ →
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
        ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
          (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
            ContinuousLinearMap.id ℝ _ := by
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
  let u' : ContinuationStrip (family.data a) (fun _ ↦ range ⇑j₀)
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
  have hAllEnd' : ∀ a (v : ContinuationStrip (family.data a)
      (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input'.val output'.val),
      ContinuationStripFullEndJets v δ := by
    intro a v
    let v' : ContinuationStrip (family.data a) (fun _ ↦ low.support)
        (fun _ ↦ high.support) input.val output.val :=
      { map := v.map
        atOutput := v.atOutput
        atInput := v.atInput
        atLower := fun t ↦ hLowRange ▸ v.atLower t
        atUpper := fun t ↦ hHighRange ▸ v.atUpper t
        smooth := v.smooth
        equation := v.equation
        finiteEnergy := v.finiteEnergy }
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, v'] using hAllEnd a v'
  have hAttachment :
      ∀ {C' : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
          (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁)
          (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
          (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input'.val output'.val}
        {x' : StripW1p δ C'.planes 4},
        ChartReadoutGeometry (X := X) incl C' →
        x' ∈ C'.tube.core → C'.tube.map x' = u'.map →
        Surjective (fderiv ℝ (fun q ↦ C'.sectionMap (q,a)) x') →
        ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
          (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
            N z j = spatialCoefficientFirstJet
              (fun p ↦ C'.coefficients.principal (a,p))
              (fun p ↦ C'.coefficients.zeroth (a,p))
              (C'.coefficients.background z) (C'.tube.fullBoundedValue x' z)
              (fderivWithin ℝ (fun q ↦ C'.tube.fullBoundedValue x' q)
                Floer.closedStrip z (0,1)) j) ∧
          fderiv ℝ (fun q ↦ C'.sectionMap (q,a)) x' =
            stripJetOperator δ C'.planes 4 N ∧
          (∀ᵐ z ∂ν, ∀ v : Fibre, N z (0,v,0) = v) ∧
          ∀ α, |α| ≤ δ →
            (stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C'.planes 4,
              (stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N α)).comp Q =
                ContinuousLinearMap.id ℝ _ := by
    intro C' x' g' hx' hMap' hOnto'
    exact exists_actualCompactOriginalState_directional_rightInverse
      hω family a j₀ j₁ hLow' hHigh' input' output' u'
      hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd' hAllEnd'
      g' hx' hMap' hOnto'
  dsimp only [input',output',u'] at hAttachment
  rw [hLowRange,hHighRange,hLowBrane,hHighBrane] at hAttachment
  exact hAttachment g hx hMap hOnto

/-- Use the strong INITIAL regularity witness once. The original domain,
core, map, zero, Fredholm index and onto facts are returned on exactly the
same C,x, together with the original-state directional result. This does
not take or upgrade a previously chosen weak NativeRegularAt witness. -/
theorem exists_namedBraneCompact_directional_regularWitness
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    (a : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    (u : ContinuationStrip (family.data a)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a' (v : ContinuationStrip (family.data a')
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val),
      ContinuationStripFullEndJets v δ)
    (hSelected : NativeRegularAtWithChart (Z := X × (Point →L[ℝ] X))
      family δ (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high)
      input.val output.val (fun C ↦ Nonempty (ChartReadoutGeometry (X := X) incl C))
      (a,u.map)) :
    ∃ C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
        (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) input.val output.val,
      Nonempty (ChartReadoutGeometry (X := X) incl C) ∧
      ∃ x : StripW1p δ C.planes 4,
        (x,a) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = u.map ∧
        C.sectionMap (x,a) = 0 ∧
        (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x).IsFredholm ∧
        (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x).index = C.stateLinearization.index ∧
        Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x) ∧
        ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
          (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
            N z j = spatialCoefficientFirstJet
              (fun p ↦ C.coefficients.principal (a,p))
              (fun p ↦ C.coefficients.zeroth (a,p))
              (C.coefficients.background z) (C.tube.fullBoundedValue x z)
              (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q)
                Floer.closedStrip z (0,1)) j) ∧
          fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x =
            stripJetOperator δ C.planes 4 N ∧
          (∀ᵐ z ∂ν, ∀ v : Fibre, N z (0,v,0) = v) ∧
          ∀ α, |α| ≤ δ →
            (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
              (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
                ContinuousLinearMap.id ℝ _ := by
  obtain ⟨C,⟨g⟩,x,hDomain,hCore,hMap,hZero,hFred,hIndex,hOnto⟩ := hSelected
  refine ⟨C,⟨g⟩,x,hDomain,hCore,hMap,hZero,hFred,hIndex,hOnto,?_⟩
  exact exists_namedBraneCompactOriginalState_directional_rightInverse
    low high hLow hHigh family a hlow hhigh u hWeightPlus hWeightMinus
    hSpecPlus hSpecMinus hEnd hAllEnd g hCore hMap hOnto

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
