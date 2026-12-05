module

public import JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient
public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Native.StripAnalysis.SliceIndex
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Unconditional.SelectedTranslation.Main
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all Mathlib.Basic.Real.Basic

/-!
# Isolation in the original selected-stage quotient

At an actual regular strip of full index one, the normalized physical
phase removes the complete kernel of the retained section derivative.
Its zero is therefore isolated on the same phase slice. The represented
quotient homeomorphism transfers that isolation to the original native
translation quotient.

The original family, positive weight, full chords, section, derivative
and translation orbit are retained. The argument needs no smooth action
on the weighted completion and no smooth native quotient atlas. It does
not assert compactness or finiteness of an entire isolated fibre.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Restriction to a phase normalized on the actual kernel direction
isolates the zero of an onto Fredholm section of full index one. -/
private theorem normalizedSlice_zero_isolated
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : W → Y) (L : W →L[ℝ] Y) (slice : W →L[ℝ] ℝ) (orbit : W)
    (hf : HasFDerivAt f L 0) (hf₀ : f 0 = 0)
    (hFred : L.IsFredholm) (hSurj : Surjective L) (hOne : L.index = 1)
    (hNorm : slice orbit = 1) (hKernel : L orbit = 0) :
    IsOpen ({⟨0, hf₀⟩} : Set {x : slice.ker // f x.val = 0}) := by
  let : CompleteSpace slice.ker := slice.isClosed_ker.completeSpace_coe
  obtain ⟨hSlice, hOnto⟩ :=
    JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
      L slice orbit hNorm hKernel hFred
  obtain ⟨_, _, _, _, hSFred, hSIndex, _⟩ := hSlice
  let A : slice.ker →L[ℝ] Y := L.comp slice.ker.subtypeL
  have hFD : HasFDerivAt (fun x : slice.ker ↦ f x.val) A 0 :=
    hf.comp 0 slice.ker.subtypeL.hasFDerivAt
  have hZero : A.index = 0 := by
    rw [hSIndex, hOne]
    norm_num
  have hAcc : ¬ AccPt (0 : slice.ker) (𝓟 {x : slice.ker | f x.val = 0}) :=
    not_accPt_levelSet_of_index_eq_zero hFD
      (LinearMap.range_eq_top.mpr (hOnto hSurj)) hSFred.finite_ker hZero
  apply (isOpen_singleton_iff_punctured_nhds _).mpr
  apply (nhds_ne_subtype_eq_bot_iff
    (S := {x : slice.ker | f x.val = 0}) (x := ⟨0, hf₀⟩)).mpr
  exact not_neBot.mp hAcc

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "σ" => sphereProductForm D

local instance selectedStageIsolationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance selectedStageIsolationManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- An actual nonstationary proper-stage strip whose retained derivative
is onto and has full index one is isolated in the original native
translation quotient. No native quotient atlas is a premise. -/
theorem selectedStage_isolated_of_index_one
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hSurj : Surjective (selectedSection G φ P hw hs u).linearization)
    (hOne : (selectedSection G φ P hw hs u).linearization.index = 1) :
    IsOpen ({stripPoint (P.data stage) i o ⟨u, hn⟩} : Set (Floer.StripModuli i o)) := by
  let C := selectedSection G φ P hw hs u
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ C.chart.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨Q, Nbh, O, _, huNbh, hO, _, hB₀, H, hH⟩ :=
    exists_selectedStage_representedQuotient G φ P hw hs u hn
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
    C.chart.sectionMap Q.slice C.chart.map
    (fun v : {v : Strip (P.data stage) i o // v.Nonstationary} ↦ v.val.map)
  let b₀ : B := ⟨0, hB₀⟩
  let Z := {x : Q.slice.ker // C.chart.sectionMap x.val = 0}
  let z₀ : Z := ⟨0, C.chart_centre.2.2⟩
  let read (b : B) : Z := ⟨⟨b.val, b.property.2.2.1⟩, b.property.2.1⟩
  have hRead : Continuous read :=
    (continuous_subtype_val.subtype_mk (fun b : B ↦ b.property.2.2.1)).subtype_mk
      (fun b : B ↦ b.property.2.1)
  have hZeroOpen : IsOpen ({z₀} : Set Z) :=
    normalizedSlice_zero_isolated C.chart.sectionMap C.linearization Q.slice
      (selectedOrbit G φ P hw hs u) C.hasFDerivAt C.chart_centre.2.2
      (selectedSection_fredholm G φ P hw hs u).1 hSurj hOne Q.slice_normalized
      (selectedOrbit_linearization G φ P hw hs u)
  have hPreimage : read ⁻¹' ({z₀} : Set Z) = ({b₀} : Set B) := by
    ext b
    constructor
    · intro hb
      apply Subtype.ext
      exact congrArg (fun z : Z ↦ z.val.val) hb
    · intro hb
      have hb' : b = b₀ := hb
      subst b
      rfl
  have hBOpen : IsOpen ({b₀} : Set B) := hPreimage ▸ hZeroOpen.preimage hRead
  have hPoint : (H b₀).val = stripPoint (P.data stage) i o ⟨u, hn⟩ :=
    hH b₀ ⟨u, hn⟩ huNbh C.chart_centre.2.1
  have hImage : IsOpen ((Subtype.val : O → Floer.StripModuli i o) ''
      (H '' ({b₀} : Set B))) :=
    hO.isOpenMap_subtype_val _ (H.isOpenMap _ hBOpen)
  simpa only [image_singleton, hPoint] using hImage

/-- The selected regular member isolates every original nonstationary
proper-stage strip of retained full index one. -/
theorem retainedRegular_selectedStage_isolated_of_index_one
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hOne : (selectedSection G φ P hw hs u).linearization.index = 1) :
    IsOpen ({stripPoint (P.data stage) i o ⟨u, hn⟩} : Set (Floer.StripModuli i o)) :=
  selectedStage_isolated_of_index_one G φ P hw hs u hn (hRegular stage hs i o u hn) hOne

end JainFirst.Pairwise.NativeSelectedStageQuotient
