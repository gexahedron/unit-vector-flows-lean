module

public import JainFirst.Pairwise.NativeSelectedStageBubbleExclusion
public import JainFirst.NativeInterface.V2.OrdinaryStripIndex

/-!
# Proper-stage bubble exclusion from the original physical energy budget

For a source and one principal strip with the same full ordered chord ends,
the existing exact retained-section energy/index identity converts a physical
mass inequality into an index inequality. The original component areas are
computed by their actual native determinant Maslov maps. No conservation of
the full labelled class, index-additivity premise, energy equality, neck
identity, or replacement of the retained analysis weight is assumed.

Consequently one-principal limits of source index at most one have no
nonconstant bubbles. At source index at most two, a nonconstant bubble forces
the original principal strip to be stationary, precisely one nonconstant
Maslov-two disc, and equality in the original mass budget. Multi-principal
chain index additivity and extraction of a physical mass budget remain
separate geometric obligations.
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

local instance nativeSelectedStageBubbleEnergyExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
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

/-- Compute the sum of the actual component areas from their unchanged
native determinant classes; no positivity or class conservation is needed. -/
theorem nativeSelectedStage_bubble_family_area :
    (∑ j, (c j).area σ) = Real.pi * ((∑ j, μ j : ℤ) : ℝ) := by
  simp_rw [nativeSelectedStageBubbleComponent_area G φ]
  rw [← Finset.mul_sum, ← Int.cast_sum]

/-- The full retained chart derivatives, at the same original weight,
give the existing physical energy/index equality for the same ordered ends. -/
theorem nativeSelectedStage_chart_energy_sub_eq_pi_index_sub :
    u.energy - v.energy = Real.pi * ((idx u - idx v : ℤ) : ℝ) := by
  have hDu : fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u).linearization :=
    (selectedSection G φ P hw hs u).hasFDerivAt.fderiv
  have hDv : fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0 =
      (selectedSection G φ P hw hs v).linearization :=
    (selectedSection G φ P hw hs v).hasFDerivAt.fderiv
  rw [hDu, hDv]
  exact nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub
    G φ P hw hs u v

/-- Original physical mass cannot exceed the source energy without the
corresponding native determinant cost. The hypothesis is an actual energy
inequality, not class conservation or an assumed numerical index loss. -/
theorem nativeSelectedStage_bubble_energy_index_budget
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy) :
    idx v + ∑ j, μ j ≤ idx u := by
  have he := nativeSelectedStage_chart_energy_sub_eq_pi_index_sub G φ P hw hs u v
  rw [nativeSelectedStage_bubble_family_area G φ side J c] at hBudget
  have hscaled : Real.pi * ((idx v + ∑ j, μ j : ℤ) : ℝ) ≤
      Real.pi * (idx u : ℝ) := by
    push_cast at he hBudget ⊢
    nlinarith
  have hr := le_of_mul_le_mul_left hscaled Real.pi_pos
  exact_mod_cast hr

/-- An index-at-most-one source admits no nonconstant bubble in a
one-principal physical mass budget, without any class-conservation premise. -/
theorem nativeSelectedStage_energyBudget_index_one_no_bubbles
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 1) : ∀ j, ¬ nativeSelectedStageBubbleNonconstant G (c j) := by
  intro j hj
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_nonneg G φ P hw hs v hreg
  have he := nativeSelectedStage_bubble_energy_index_budget G φ P hw hs u v side J c hBudget
  omega

/-- For a nonstationary principal strip, source index at most two
excludes all nonconstant bubbles from the physical mass budget alone. -/
theorem nativeSelectedStage_energyBudget_nonstationary_no_bubbles
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hv : v.Nonstationary) (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 2) : ∀ j, ¬ nativeSelectedStageBubbleNonconstant G (c j) := by
  intro j hj
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_pos G φ P hw hs v hreg hv
  have he := nativeSelectedStage_bubble_energy_index_budget G φ P hw hs u v side J c hBudget
  omega

/-- At source index at most two, every sphere in a one-principal
physical mass budget is constant, without a conservation-of-class premise. -/
theorem nativeSelectedStage_energyBudget_spheres_constant
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 2) (j : ι) (q : HolomorphicSphere (J j))
    (hq : c j = .sphere q) : ∀ x y, q.val x = q.val y := by
  intro x y
  by_contra hxy
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hi := nativeSelectedStage_chart_index_nonneg G φ P hw hs v hreg
  have he := nativeSelectedStage_bubble_energy_index_budget G φ P hw hs u v side J c hBudget
  have hgap := nativeSelectedStageBubbleSphere_four_le_maslov
    G φ s (side j) (hJ j) q ⟨x, y, hxy⟩
  rw [hq] at hjle
  omega

/-- Any nonconstant bubble in an index-at-most-two physical budget
forces source index two, principal index zero and exact saturation of the
native determinant budget. The principal physical strip is stationary. -/
theorem nativeSelectedStage_energyBudget_bubble_forces_stationary
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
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
  have he := nativeSelectedStage_bubble_energy_index_budget G φ P hw hs u v side J c hBudget
  have hvzero : idx v = 0 := by omega
  refine ⟨by omega, hvzero, by omega, ?_⟩
  exact nativeSelectedStage_not_nonstationary_of_chart_index_nonpos
    G φ P hw hs v hreg hvzero.le

/-- A nonconstant boundary bubble at source index at most two can only
occur on the diagonal of the original complete chord carrier. This is
equality of full Hamiltonian chord paths, not only their initial points. -/
theorem nativeSelectedStage_energyBudget_bubble_forces_equal_ends
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 2)
    (hb : ∃ j, nativeSelectedStageBubbleNonconstant G (c j)) : i = o := by
  have hv := (nativeSelectedStage_energyBudget_bubble_forces_stationary
    G φ P hw hs u v side J c hreg hJ hBudget hidx hb).2.2.2
  by_contra hne
  exact hv (NativeInterface.V2.nonstationary_of_distinct_chords v hne)

/-- The physical lower-semicontinuity inequality becomes equality as
soon as an index-at-most-two one-principal configuration has a nonconstant
bubble. This conclusion requires neither no-neck energy nor class stability. -/
theorem nativeSelectedStage_energyBudget_saturates
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 2)
    (hb : ∃ j, nativeSelectedStageBubbleNonconstant G (c j)) :
    v.energy + (∑ j, (c j).area σ) = u.energy := by
  obtain ⟨hu2, hv0, hsum, -⟩ := nativeSelectedStage_energyBudget_bubble_forces_stationary
    G φ P hw hs u v side J c hreg hJ hBudget hidx hb
  have he := nativeSelectedStage_chart_energy_sub_eq_pi_index_sub G φ P hw hs u v
  rw [hu2, hv0] at he
  rw [nativeSelectedStage_bubble_family_area G φ side J c, hsum]
  norm_num at he ⊢
  linarith

/-- The complete one-principal low-index classification follows from
original physical mass control alone. Exactly one original actual disc has
Maslov two, the retained principal is stationary of index zero, the source
has index two, all other components are constant, and no energy is lost. -/
theorem nativeSelectedStage_energyBudget_bubble_classification
    (hreg : Surjective (selectedSection G φ P hw hs v).linearization)
    (hJ : ∀ j, (σ).Tames (J j))
    (hBudget : v.energy + (∑ j, (c j).area σ) ≤ u.energy)
    (hidx : idx u ≤ 2)
    (hb : ∃ j, nativeSelectedStageBubbleNonconstant G (c j)) :
    idx u = 2 ∧ idx v = 0 ∧ ¬ v.Nonstationary ∧
      v.energy + (∑ j, (c j).area σ) = u.energy ∧
      ∃ j, μ j = 2 ∧
        (∃ d : HolomorphicDisc Iₛ ((L s) (side j)) (J j),
          c j = .disc d ∧ d.val.Nonconstant) ∧
        ∀ k, k ≠ j → μ k = 0 ∧ ¬ nativeSelectedStageBubbleNonconstant G (c k) := by
  classical
  obtain ⟨hu2, hv0, hsum, hv⟩ := nativeSelectedStage_energyBudget_bubble_forces_stationary
    G φ P hw hs u v side J c hreg hJ hBudget hidx hb
  have henergy := nativeSelectedStage_energyBudget_saturates
    G φ P hw hs u v side J c hreg hJ hBudget hidx hb
  obtain ⟨j, hj⟩ := hb
  have hnonneg (k : ι) :=
    nativeSelectedStageBubbleComponent_maslov_nonneg G φ s (side k) (hJ k) (c k)
  have hjgap := nativeSelectedStageBubbleComponent_two_le_maslov
    G φ s (side j) (hJ j) (c j) hj
  have hjle : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
  have hj2 : μ j = 2 := by omega
  refine ⟨hu2, hv0, hv, henergy, j, hj2,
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
