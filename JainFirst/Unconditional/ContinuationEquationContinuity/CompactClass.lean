module

public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactContinuity
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric

/-!
# Continuous compact breaking families from the original class hypotheses

The strengthened class predicate uses the original compact admissible frame
types. For each original matched pair, a single family is chosen before its
base neck, together with the whole-fibre readout law of that same family.
Every base has the genuine weighted source gauges and the full native/C1
equation conclusion. Forgetting the added conclusions returns the same
original admissible witnesses.

The producer has exactly the hypotheses of `compactFamilyBreakingFrames`:
nondegenerate endpoint branes, the published completion of central limit
levels, the original coordinates and rotation flows, and a nonnegative
weight. The endpoint and continuation first-jet bounds are proved by the
existing `ClassGeneric` suppliers, not added to the class interface.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.assemblyJetProper

section Definition

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "IM" => sphereProductModel D

/-- Every original compact matched pair has one original admissible frame
family with its whole-fibre readout law and the full local native/C1
conclusion at every base neck. The source gauge is chosen independently
of the proof of weight nonnegativity. -/
def CompactContinuousFramesOf {form : SmoothTwoForm IM Target}
    (K : ContinuationData form) (lower upper : ChordInterval → Set Target)
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target)
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set Target)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval,Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ∃ T : NegativeCompactFrames lowerBrane upperBrane δ (Cm x) w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ) ∧
  (∀ (output : C(ChordInterval,Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ∃ T : PositiveCompactFrames lowerBrane upperBrane δ (Cp x) w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ)

/-- Forget the added readout and continuity certificates to exactly the
original compact admissible frame families, preserving their witnesses. -/
theorem CompactContinuousFramesOf.toAdmissible
    {form : SmoothTwoForm IM Target} {K : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
    {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set Target}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}
    (h : CompactContinuousFramesOf K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) :
    CompactBreakingFramesOf K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp := by
  refine ⟨fun input x y w u ↦ ?_,fun output x y w u ↦ ?_⟩
  · obtain ⟨T,-⟩ := h.1 input x y w u
    exact ⟨T⟩
  · obtain ⟨T,-⟩ := h.2 output x y w u
    exact ⟨T⟩

end Definition

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "M" => D → UnitSphere
local notation "IM" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

section Sets

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The canonical negative producer with the original named boundary sets,
retaining the readout law and continuity for the same family. Its
ordinary-strip bound follows from the existing endpoint theorem. -/
theorem exists_negativeContinuousCompactFrames_ofSets
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ M) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ M)
    {L₀ L₁ : Set M} (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁)
    {D₀ : ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : NegativeExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : NegativeCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  subst h₀ h₁
  obtain ⟨T,hT,hNatural,hTrace⟩ := exists_negativeCanonicalCompactFrames j₀ j₁ (hσ).isNondegenerate
    family b hcol C w u F (exists_endpointStrip_firstJet_bound endD u) hBw hδ
  exact ⟨T,hNatural,fun a ↦ negative_compact_hasLocalNativeC1 j₀ j₁ T hT hTrace endD hBw hδ a⟩

/-- The original positive producer with named boundary sets, retaining the
same-family whole-fibre readout law and continuity. -/
theorem exists_positiveContinuousCompactFrames_ofSets
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ M) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ M)
    {L₀ L₁ : Set M} (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁)
    {D₀ : ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : PositiveExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  subst h₀ h₁
  obtain ⟨T,hT,hNatural,hTrace⟩ := exists_positiveCanonicalCompactFrames j₀ j₁ (hσ).isNondegenerate
    family b hcol C w u F (exists_endpointStrip_firstJet_bound endD u) hBw hδ
  exact ⟨T,hNatural,fun a ↦ positive_compact_hasLocalNativeC1 j₀ j₁ T hT hTrace endD hBw hδ a⟩

end Sets

section Branes

/-- Retain the original named Lagrangian branes and whole-fibre readout law
in the negative continuous family. The embedding-brane conversion is the
same one as the old constructor. -/
theorem exists_negativeContinuousCompactFrames_branes
    (low high : BraneData IM M)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hσ).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hσ).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set M} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : NegativeExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : NegativeCompactFrames (fun _ ↦ low) (fun _ ↦ high) δ C w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have h := exists_negativeContinuousCompactFrames_ofSets j₀ j₁ hr₀ hr₁ family b hcol C w u F endD hBw hδ
  rwa [hj₀,hj₁] at h

theorem exists_positiveContinuousCompactFrames_branes
    (low high : BraneData IM M)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hσ).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hσ).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set M} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : PositiveExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveCompactFrames (fun _ ↦ low) (fun _ ↦ high) δ C w u,
      CompactReadoutNatural T.coefficients ∧
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have h := exists_positiveContinuousCompactFrames_ofSets j₀ j₁ hr₀ hr₁ family b hcol C w u F endD hBw hδ
  rwa [hj₀,hj₁] at h

end Branes

/-- The original compact class hypotheses produce original admissible
families with joint readout naturality and continuity for every negative
and positive matched breaking. -/
theorem compactFamilyContinuousFrames {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) {L₀ L₁ : Set M} {A : StripData σ} (frame : NondegenerateEnd A L₀ L₁)
    (endM : NondegenerateEnd Pm L₀ L₁) (endP : NondegenerateEnd Pp L₀ L₁)
    (hLev : ContinuationChordEnds.LimitLevelsComplete (K.family.data b) (fun _ ↦ L₀)
      (fun _ ↦ L₁) Pm Pp L₀ L₁ L₀ L₁)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp)
    (Fm : ∀ x, Nonempty (ChordRotationFlow (Cm x))) (Fp : ∀ x, Nonempty (ChordRotationFlow (Cp x)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    CompactContinuousFramesOf (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ frame.low)
      (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp := by
  have := frame.low_boundaryless
  have := frame.high_boundaryless
  have := frame.low_manifold
  have := frame.high_manifold
  refine ⟨fun input x y w u ↦ ?_,fun output x y w u ↦ ?_⟩
  · obtain ⟨T,hNatural,hT⟩ := exists_negativeContinuousCompactFrames_branes frame.low frame.high
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (negativeExactCollar_of_fixed (K.family.exact_negative b)) (Cm x) w u (Fm x).some endM
      (exists_kStrip_firstJet_bound K b endM endP hLev w) hδ
    refine ⟨T,hNatural,fun a ↦ ?_⟩
    obtain ⟨G,hG⟩ := hT a
    exact ⟨G,fun _ ↦ hG⟩
  · obtain ⟨T,hNatural,hT⟩ := exists_positiveContinuousCompactFrames_branes frame.low frame.high
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (positiveExactCollar_of_fixed (K.family.exact_positive b)) (Cp x) w u (Fp x).some endP
      (exists_kStrip_firstJet_bound K b endM endP hLev w) hδ
    refine ⟨T,hNatural,fun a ↦ ?_⟩
    obtain ⟨G,hG⟩ := hT a
    exact ⟨G,fun _ ↦ hG⟩

end JainFirst.Unconditional.ContinuationEquationContinuity
