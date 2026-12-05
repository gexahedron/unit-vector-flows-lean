module

public import JainFirst.Pairwise.NativeSelectedStageBubbleGeometry
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex

/-!
# Low-index proper-stage exclusion with one original principal strip

Fix the same ordinary family, original stage weight, retained section and
complete ordered chord ends throughout. For a finite family of actual tame
disc/sphere components whose full labelled classes account for the difference
between the source and one principal strip, the index loss is derived from
those classes. Regularity of the actual retained principal derivative then
excludes all nonconstant bubbles in index at most one. In index at most two,
any bubble forces a stationary principal strip and exactly one nonconstant
Maslov-two disc; every other physical component is constant.

The statements do not construct the principal strip or the bubble components,
prove class conservation for a convergent sequence, or supply proper-stage
index additivity for a matched chain with several principal levels. Those
geometric extraction/chain obligations remain separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "L" s:max => stripLabels G.vertexConstraint (edgeStage s)
local notation "A" => TopCat.of Mₛ

local instance nativeSelectedStageBubbleExclusionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
  {i o : mixedStageChord G (P.data s) s}
  (u v : Strip (P.data s) i o)
  {ι : Type} [Fintype ι] (side : ι → Bool)
  (J : ι → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (c : ∀ j, StableDiscComponent (I := sphereProductModel (Dart E))
    (stripLabels G.vertexConstraint (edgeStage s) (side j)) (J j))

local notation "idx" w:max =>
  ContinuousLinearMap.index (fderiv ℝ
    (StripSectionChart.sectionMap (CompletedPhysicalSection.chart
      (selectedSection G φ P hw hs w))) 0)
local notation "μ" j:max =>
  nativeSelectedStageBoundaryMaslov G φ s (side j) (StableDiscComponent.relClass (c j))

/-- Full labelled class conservation gives the exact physical bubble index
loss of the original retained section derivatives. -/
theorem nativeSelectedStage_bubble_family_index
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass) :
    idx u = idx v + ∑ j, μ j :=
  nativeSelectedStage_chart_index_eq_principal_add_boundary_maslov
    G φ P hw hs u v side (fun j ↦ (c j).relClass) hClass

/-- At source index at most two, the total actual bubble Maslov cost is
at most two. The principal derivative is precisely the retained full one. -/
theorem nativeSelectedStage_bubble_maslov_sum_le_two
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 2) : ∑ j, μ j ≤ 2 := by
  have hi := nativeSelectedStage_chart_index_nonneg G φ P hw hs v hreg
  have he := nativeSelectedStage_bubble_family_index G φ P hw hs u v side J c hClass
  omega

/-- Source index at most two excludes every nonconstant physical sphere,
including when the principal strip is stationary. Constant sphere ghosts
still require a separate stable-domain argument before they can be removed. -/
theorem nativeSelectedStage_lowIndex_spheres_constant
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 2) (j : ι) (q : HolomorphicSphere (J j))
    (hq : c j = .sphere q) : ∀ x y, q.val x = q.val y := by
  intro x y
  by_contra hxy
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hsum := nativeSelectedStage_bubble_maslov_sum_le_two
    G φ P hw hs u v side J c hreg hClass hidx
  have hgap := nativeSelectedStageBubbleSphere_four_le_maslov
    G φ s (side j) (hJ j) q ⟨x, y, hxy⟩
  rw [hq] at hjle
  omega

/-- An index-at-most-one source has no nonconstant original component in
any class-conserving one-principal configuration. -/
theorem nativeSelectedStage_index_one_no_bubbles
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 1) : ∀ j, ¬ nativeSelectedStageBubbleNonconstant G (c j) := by
  intro j hj
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_nonneg G φ P hw hs v hreg
  have he := nativeSelectedStage_bubble_family_index G φ P hw hs u v side J c hClass
  omega

/-- At source index at most two, a nonstationary principal component
excludes every nonconstant disc and sphere in the same full class defect. -/
theorem nativeSelectedStage_nonstationary_principal_no_bubbles
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hv : v.Nonstationary) (hJ : ∀ j, (σ).Tames (J j))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 2) : ∀ j, ¬ nativeSelectedStageBubbleNonconstant G (c j) := by
  intro j hj
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_pos G φ P hw hs v hreg hv
  have he := nativeSelectedStage_bubble_family_index G φ P hw hs u v side J c hClass
  omega

/-- A nonconstant bubble in an index-at-most-two configuration forces
the original source index to be two and the original principal index to be
zero. The principal physical map is stationary. -/
theorem nativeSelectedStage_bubble_forces_stationary_principal
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 2)
    (hb : ∃ j, nativeSelectedStageBubbleNonconstant G (c j)) :
    idx u = 2 ∧ idx v = 0 ∧ (∑ j, μ j) = 2 ∧ ¬ v.Nonstationary := by
  obtain ⟨j, hj⟩ := hb
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_nonneg G φ P hw hs v hreg
  have he := nativeSelectedStage_bubble_family_index G φ P hw hs u v side J c hClass
  have hvzero : idx v = 0 := by omega
  refine ⟨by omega, hvzero, by omega, ?_⟩
  exact nativeSelectedStage_not_nonstationary_of_chart_index_nonpos
    G φ P hw hs v hreg hvzero.le

/-- The only possible nonconstant bubble in a class-conserving
one-principal configuration of source index at most two is one actual
Maslov-two disc. Its original map, physical side, target structure and full
relative class are all retained. Every other component is physically constant.
Constant ghosts are not removed without an independent stability argument. -/
theorem nativeSelectedStage_onePrincipal_bubble_classification
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (c j).relClass)
    (hidx : idx u ≤ 2)
    (hb : ∃ j, nativeSelectedStageBubbleNonconstant G (c j)) :
    idx u = 2 ∧ idx v = 0 ∧ ¬ v.Nonstationary ∧
      ∃ j, μ j = 2 ∧
        (∃ d : HolomorphicDisc Iₛ ((L s) (side j)) (J j),
          c j = .disc d ∧ d.val.Nonconstant) ∧
        ∀ k, k ≠ j → μ k = 0 ∧ ¬ nativeSelectedStageBubbleNonconstant G (c k) := by
  classical
  obtain ⟨hu2, hv0, hsum, hv⟩ := nativeSelectedStage_bubble_forces_stationary_principal
    G φ P hw hs u v side J c hreg hJ hClass hidx hb
  obtain ⟨j, hj⟩ := hb
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hj2 : μ j = 2 := by omega
  refine ⟨hu2, hv0, hv, j, hj2,
    nativeSelectedStageBubbleComponent_maslov_two_is_disc G φ s (side j) (hJ j) (c j) hj2, ?_⟩
  have hrest : ∑ k ∈ (Finset.univ : Finset ι).erase j, μ k = 0 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset ι))
      (f := fun k ↦ μ k) (Finset.mem_univ j)
    omega
  intro k hk
  have hk0 : μ k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hnonneg a)).mp hrest k (by simp [hk])
  exact ⟨hk0, (nativeSelectedStageBubbleComponent_maslov_zero_iff_constant
    G φ s (side k) (hJ k) (c k)).mp hk0⟩

end JainFirst.Pairwise
