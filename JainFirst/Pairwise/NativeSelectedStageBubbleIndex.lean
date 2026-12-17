module

public import JainFirst.Pairwise.NativeSelectedStageRelativeIndex
public import JainFirst.Pairwise.NativeSelectedStageBubbleClasses
public import JainFirst.Unconditional.SelectedTranslation.Main

/-!
# Actual proper-stage component indices and a finite boundary-class defect

The operator in every conclusion is the derivative of the same retained
`selectedSection`, on the original `StageWeight` domain. Its retained physical
translation vector proves strict positivity at every regular nonstationary
strip. No new section, analysis weight or numerical index is selected.

For two strips with the same full ordered chord ends, a finite sum of actual
boundary-disc classes in their original labelled class group gives precisely
the corresponding loss of native determinant Maslov index. Class conservation
is an explicit geometric input. It is not replaced by an index or energy
identity. This module does not construct an extracted building or identify a
finite matched chain with one principal strip.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => Dart E → UnitSphere
local notation "L" s:max => stripLabels G.vertexConstraint (edgeStage s)
local notation "A" => TopCat.of Mₛ

local instance nativeSelectedStageBubbleExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Nonnegativity uses the actual retained full derivative, with no quotient
or independently supplied index. -/
theorem nativeSelectedStage_chart_index_nonneg
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hreg : Surjective (selectedSection G φ P hw hs u).linearization) :
    0 ≤ (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index := by
  have hD : fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u).linearization :=
    (selectedSection G φ P hw hs u).hasFDerivAt.fderiv
  rw [hD,
    (selectedSection G φ P hw hs u).linearization.index_of_surjective hreg]
  exact Int.natCast_nonneg _

/-- A nonstationary physical strip has positive full retained derivative
index: its represented translation is a nonzero vector in that same kernel. -/
theorem nativeSelectedStage_chart_index_pos
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hreg : Surjective (selectedSection G φ P hw hs u).linearization)
    (hu : u.Nonstationary) :
    0 < (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index := by
  let C := selectedSection G φ P hw hs u
  let _ : FiniteDimensional ℝ C.linearization.ker :=
    (selectedSection_fredholm G φ P hw hs u).1.finite_ker
  let z : C.linearization.ker :=
    ⟨selectedOrbit G φ P hw hs u, selectedOrbit_linearization G φ P hw hs u⟩
  have hz : z ≠ 0 := fun hzero ↦
    selectedOrbit_ne_zero G φ P hw hs u hu (congrArg Subtype.val hzero)
  have hk : 0 < Module.finrank ℝ C.linearization.ker :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := C.linearization.ker)).2 ⟨z, hz⟩
  have hD : fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      C.linearization := C.hasFDerivAt.fderiv
  rw [hD, C.linearization.index_of_surjective hreg]
  exact_mod_cast hk

/-- A nonpositive retained index forces the original physical strip to be
stationary, without changing its complete ordered chord endpoints. -/
theorem nativeSelectedStage_not_nonstationary_of_chart_index_nonpos
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hreg : Surjective (selectedSection G φ P hw hs u).linearization)
    (hidx : (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index ≤ 0) :
    ¬ u.Nonstationary := fun hu ↦
  (nativeSelectedStage_chart_index_pos G φ P hw hs u hreg hu).not_ge hidx

/-- A geometric class defect of a single actual same-ended principal strip
gives the exact full retained index loss. Every supplied class is retained;
there is no numerical index, energy defect or smaller-weight premise. -/
theorem nativeSelectedStage_chart_index_eq_principal_add_boundary_maslov
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u v : Strip (P.data s) i o)
    {ι : Type} [Fintype ι] (side : ι → Bool)
    (B : ∀ j, DiscClass ((L s) (side j)))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (B j)) :
    (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index =
      (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index +
        ∑ j, nativeSelectedStageBoundaryMaslov G φ s (side j) (B j) := by
  have h := nativeSelectedStage_chart_index_sub_eq_maslov G φ P hw hs u v
  rw [nativeSelectedStage_closedMaslov_eq_boundary_sum G φ u v side B hClass] at h
  omega

end JainFirst.Pairwise
