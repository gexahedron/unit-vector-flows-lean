module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Onto
public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Transfer the actual full growing Fredholm index of the selected
proper-stage section to the exterior model with the retained frame.
This is the same exact bounded source/target conjugacy used by the
existing onto theorem, not an assumption of index invariance between
arbitrary charts. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 Analysis Native.StripAnalysis NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.SelectedSection Unconditional.StageRegularity
open Unconditional.StageGluing.Frames
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Exterior
open NativeSelectedStageQuotient

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem retainedGrowingIndex_transfer {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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
    (h₁ : C₁.linearization.IsFredholm) :
    C₂.linearization.IsFredholm ∧ C₂.linearization.index = C₁.linearization.index := by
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
  let : ProperSpace (RoundGraphSpatialJetFeatures E) := FiniteDimensional.proper ℝ _
  let D := fderiv ℝ (S.spatialSection bg₀ W₀ hW₀
    (mixedStageCompatibleCoreSpatialPrincipal G φ b m A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ b m A.complexStructure) hg hf) 0
  have hD₁ : D.IsFredholm ↔ C₁.linearization.IsFredholm :=
    ContinuousLinearMap.isFredholm_iff_of_comp_eq e₁ t₁ hConj₁.symm
  have hD₂ : D.IsFredholm ↔ C₂.linearization.IsFredholm :=
    ContinuousLinearMap.isFredholm_iff_of_comp_eq e₂ t₂ hConj₂.symm
  have hI₁ : C₁.linearization.index = D.index := by
    calc
      _ = (C₁.linearization.comp e₁.toContinuousLinearMap).index :=
        (C₁.linearization.index_comp_equiv e₁).symm
      _ = (t₁.toContinuousLinearMap.comp D).index :=
        congrArg ContinuousLinearMap.index hConj₁
      _ = _ := D.index_equiv_comp t₁
  have hI₂ : C₂.linearization.index = D.index := by
    calc
      _ = (C₂.linearization.comp e₂.toContinuousLinearMap).index :=
        (C₂.linearization.index_comp_equiv e₂).symm
      _ = (t₂.toContinuousLinearMap.comp D).index :=
        congrArg ContinuousLinearMap.index hConj₂
      _ = _ := D.index_equiv_comp t₂
  exact ⟨hD₂.mp (hD₁.mpr h₁),hI₂.trans hI₁.symm⟩

/-- The actual proper-stage left exterior derivative has index one
on the retained growing source, since its original orbit is isolated. -/
theorem proper_leftExterior_growing_index_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v)) (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (P.data s) middle output ⟨u,hu⟩} :
      Set (StripModuli middle output))) :
    Mo.left.linearization.IsFredholm ∧ Mo.left.linearization.index = 1 := by
  let W := retainedFrames G φ hw u v
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨bg,hJet,hCompact⟩ :=
    exists_compactJetBackground G φ P hw hH u W.axes W.hamiltonian_eq W.left W.left_certified
  have hx := retainedGrowingIndex_transfer G φ u a W.axes (retainedFrames_axes_eq hs W)
    W.hamiltonian_eq hw.1 W.left bg hJet hCompact (selectedSection G φ P hw hs u) Mo.left
    (selectedSection_fredholm G φ P hw hs u).1
  refine ⟨hx.1,hx.2.trans ?_⟩
  exact selectedStage_index_one_of_isolated G φ P hw hs u hu (hreg s hs middle output u) hIso

/-- The identical growing-weight comparison for the right exterior,
with its own complete original ordered chords. -/
theorem proper_rightExterior_growing_index_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v)) (hv : v.Nonstationary)
    (hIso : IsOpen ({stripPoint (P.data s) input middle ⟨v,hv⟩} :
      Set (StripModuli input middle))) :
    Mo.right.linearization.IsFredholm ∧ Mo.right.linearization.index = 1 := by
  let W := retainedFrames G φ hw u v
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨bg,hJet,hCompact⟩ :=
    exists_compactJetBackground G φ P hw hH v W.axes W.hamiltonian_eq W.right W.right_certified
  have hx := retainedGrowingIndex_transfer G φ v a W.axes (retainedFrames_axes_eq hs W)
    W.hamiltonian_eq hw.1 W.right bg hJet hCompact (selectedSection G φ P hw hs v) Mo.right
    (selectedSection_fredholm G φ P hw hs v).1
  refine ⟨hx.1,hx.2.trans ?_⟩
  exact selectedStage_index_one_of_isolated G φ P hw hs v hv (hreg s hs input middle v) hIso

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_leftExterior_growing_index_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_leftExterior_growing_index_one

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_rightExterior_growing_index_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_rightExterior_growing_index_one
