module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Models
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred

/-!
# Package XD, part 3 (D2): surjectivity does not depend on the completed section

`surjective_linearization_transfer`: for a strip of a datum with the height Hamiltonian, two
completed physical sections of the same strip at the same weight (axes `a` and `b` with `b = a`)
have conjugate linearizations: `frameConjugacy` (package T2 of `mixed-regularity`) compares each of
them with the derivative at `0` of the section of one auxiliary tube `S₀` of the same core (built
on any transport `T₀` with a compact jet background, its own coefficient domain, `b = 0`), exactly
as in `StageRegularity/Stationary/Main.lean`. Hence one is onto iff the other is.

`surjective_exteriorLeft`, `surjective_exteriorRight`: the linearizations of the exterior models of
the retained family are onto, from `AllStripsRegular` (the retained `selectedSection`), at a stage
`s ≠ ∅`, through `W.axes = a` (D1).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **D2 (transfer).** Two completed physical sections of one strip at one weight, for axes
`a = b`, given a transport `T₀` of the straightened core (axes `b`) with a compact jet background:
if the linearization of the first is onto, so is that of the second. -/
theorem surjective_linearization_transfer {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {A : StripData (sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G A stage} (u : Strip A i o)
    (a b : Dart E → Vec3) (hba : b = a)
    (hH : A.hamiltonian = (mixedStageRoundData b).hamiltonian) {δ : ℝ} (hδ : 0 < δ)
    (T₀ : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
    (bg₀ : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet₀ : ∀ z ∈ Floer.closedStrip,
      bg₀ z = mixedStageCompatibleCoreSpatialJetAt G b (MixedStageCompatibleCoreMap.ofStrip G u) T₀ z)
    (hCompact₀ : closure (range bg₀) ⊆ Prod.fst ⁻¹'
      range (mixedStageCompatibleCoreSpatialFeatures G b (MixedStageCompatibleCoreMap.ofStrip G u) T₀))
    (C₁ : CompletedPhysicalSection G φ a u δ) (C₂ : CompletedPhysicalSection G φ b u δ)
    (h₁ : Surjective C₁.linearization) : Surjective C₂.linearization := by
  classical
  subst hba
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ b m T₀
  obtain ⟨S, hRad, hTube, hmap, -, -, -⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ b m T₀ δ hδ.le r hr
  let W₀ : Set (RoundGraphSpatialJetFeatures E) := Prod.fst ⁻¹' U₀
  have hW₀ : IsOpen W₀ := hU₀.preimage continuous_fst
  have hDom : W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ b m :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hg := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ b m
    A.complexStructure).mono hDom
  have hf := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ b m
    A.complexStructure).mono hDom
  have hBg : bg₀ ∈ boundedCompositionDomain W₀ := fun _ hz ↦ hRange (hCompact₀ hz)
  have hMap : S.map 0 = u.map := hmap
  obtain ⟨e₁, t₁, hConj₁⟩ := frameConjugacy G φ b A hH m u hδ T₀ bg₀ hJet₀ S hTube W₀ hW₀ hDom
    hg hf hBg 0 S.zero_mem_core hMap C₁
  obtain ⟨e₂, t₂, hConj₂⟩ := frameConjugacy G φ b A hH m u hδ T₀ bg₀ hJet₀ S hTube W₀ hW₀ hDom
    hg hf hBg 0 S.zero_mem_core hMap C₂
  -- the derivative of the auxiliary section at `0` is onto
  have hD : Surjective (fderiv ℝ (S.spatialSection bg₀ W₀ hW₀ _ _ hg hf) 0) := by
    intro y
    obtain ⟨w, hw⟩ := h₁ (t₁ y)
    refine ⟨e₁.symm w, t₁.injective ?_⟩
    have h := DFunLike.congr_fun hConj₁ (e₁.symm w)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h, hw]
  intro y
  obtain ⟨x, hx⟩ := hD (t₂.symm y)
  refine ⟨e₂ x, ?_⟩
  have h := DFunLike.congr_fun hConj₂ x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [h, hx, ContinuousLinearEquiv.apply_symm_apply]

/-- **D2, left model.** The linearization of the left exterior model of the retained family is
onto, given the regularity of the retained sections. -/
theorem surjective_exteriorLeft {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v)) : Surjective Mo.left.linearization := by
  let W := retainedFrames G φ hw u v
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨bg, hJet, hCompact⟩ :=
    exists_compactJetBackground G φ P hw hH u W.axes W.hamiltonian_eq W.left W.left_certified
  exact surjective_linearization_transfer G φ u a W.axes (retainedFrames_axes_eq hs W)
    W.hamiltonian_eq hw.1 W.left bg hJet hCompact (selectedSection G φ P hw hs u) Mo.left
    (hreg s hs middle output u)

/-- **D2, right model.** The linearization of the right exterior model of the retained family is
onto, given the regularity of the retained sections. -/
theorem surjective_exteriorRight {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v)) : Surjective Mo.right.linearization := by
  let W := retainedFrames G φ hw u v
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨bg, hJet, hCompact⟩ :=
    exists_compactJetBackground G φ P hw hH v W.axes W.hamiltonian_eq W.right W.right_certified
  exact surjective_linearization_transfer G φ v a W.axes (retainedFrames_axes_eq hs W)
    W.hamiltonian_eq hw.1 W.right bg hJet hCompact (selectedSection G φ P hw hs v) Mo.right
    (hreg s hs input middle v)

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior
