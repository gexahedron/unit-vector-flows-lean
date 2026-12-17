module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly

/-!
# The retained frames of one compact breaking on named branes (roadmap R4c, brane layer)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

`PaperBreakingFrames` names the boundary tracks by sets (`G.vertexConstraint`, `edgeStage s`, …) and
the branes by `BraneData` (`graphBranes …`, `nativeStageBrane s`, …), while the R3 theorems of
Assembly.lean are stated for two smooth embeddings `j₀`, `j₁` with tracks `range j₀`, `range j₁` and
branes `cobordismFixedBoundary_embeddingBrane j₀`, `…j₁`. This file removes the difference:

* `nonempty_negative/positiveCompactFrames_ofSets`: tracks any sets `L₀ = range j₀`, `L₁ = range j₁`;
* `nonempty_negative/positiveCompactFrames_branes`: branes any two Lagrangian `BraneData` with supports
  `L₀`, `L₁` (the embedding brane of `SmoothEmbedding.ofIsSmoothEmbedding` is the brane itself, as in
  `exists_braneCompactContinuation_regularChart`).

The hypotheses are otherwise exactly those of the R3 theorems; the conclusions are the structured
admissible families `NegativeCompactFrames` / `PositiveCompactFrames` (Assembly.lean).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance branesJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

section Sets

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The negative R3 theorem with the tracks given as sets equal to the two ranges. -/
theorem nonempty_negativeCompactFrames_ofSets
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {L₀ L₁ : Set (D → UnitSphere)} (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁)
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : NegativeExactCollar (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (NegativeCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u) := by
  subst h₀ h₁
  exact nonempty_negativeCompactFrames j₀ j₁ hω family a₀ hcol C w u F hBu hBw hδ

/-- The positive R3 theorem with the tracks given as sets equal to the two ranges. -/
theorem nonempty_positiveCompactFrames_ofSets
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {L₀ L₁ : Set (D → UnitSphere)} (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁)
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : PositiveExactCollar (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (PositiveCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u) := by
  subst h₀ h₁
  exact nonempty_positiveCompactFrames j₀ j₁ hω family a₀ hcol C w u F hBu hBw hδ

end Sets

section Branes

/-- **Negative breaking, named branes.** The R3 theorem for two Lagrangian `BraneData` with supports
`L₀`, `L₁` (the tracks of `K`). -/
theorem nonempty_negativeCompactFrames_branes
    (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    (hLow : hω.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : hω.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set (D → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : NegativeExactCollar (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (NegativeCompactFrames (fun _ ↦ low) (fun _ ↦ high) δ C w u) := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have h := nonempty_negativeCompactFrames_ofSets j₀ j₁ hr₀ hr₁ hω family a₀ hcol C w u F hBu hBw hδ
  rwa [hj₀, hj₁] at h

/-- **Positive breaking, named branes.** The R3 theorem for two Lagrangian `BraneData` with supports
`L₀`, `L₁` (the tracks of `K`). -/
theorem nonempty_positiveCompactFrames_branes
    (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    (hLow : hω.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : hω.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set (D → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : PositiveExactCollar (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (PositiveCompactFrames (fun _ ↦ low) (fun _ ↦ high) δ C w u) := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have h := nonempty_positiveCompactFrames_ofSets j₀ j₁ hr₀ hr₁ hω family a₀ hcol C w u F hBu hBw hδ
  rwa [hj₀, hj₁] at h

end Branes

/-! ## Every breaking of one sphere-product datum -/

section Of

/-- **Every breaking of one sphere-product continuation datum has an admissible retained family of
the compact class**: for every negative matched pair a `NegativeCompactFrames`, for every positive
one a `PositiveCompactFrames`, about the preglues in the coordinates `Cm`, `Cp` (the strengthened
form of `BreakingFramesOf`, with the spliced frames, the O3 identities and the frame identification
as fields). -/
def CompactBreakingFramesOf {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    (K : ContinuationData form) (lower upper : ChordInterval → Set (D → UnitSphere))
    (lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere))
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set (D → UnitSphere))
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    Nonempty (NegativeCompactFrames lowerBrane upperBrane δ (Cm x) w u)) ∧
  (∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    Nonempty (PositiveCompactFrames lowerBrane upperBrane δ (Cp x) w u))

/-- The compact-class families forget to the recorded statement `BreakingFramesOf`, read by the
sphere-product inclusion. -/
theorem CompactBreakingFramesOf.toFramesOf
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
    {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}
    (h : CompactBreakingFramesOf K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) :
    BreakingFramesOf (cobordismFixedBoundary_sphereProductInclusion D) Feature K lower upper
      lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  ⟨fun input x y w u ↦ (h.1 input x y w u).map fun T ↦ T.toNegativeBreakingFrames,
    fun output x y w u ↦ (h.2 output x y w u).map fun T ↦ T.toPositiveBreakingFrames⟩

end Of

end JainFirst.Unconditional.ContinuationBreakingFrames
