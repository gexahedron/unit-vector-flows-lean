module

public import JainFirst.Floer.GraphStageDiscGeometry
public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
public import JainFirst.StableDiscThreshold

/-!
# Actual energy gaps for every graph stage and every tame structure

The original stage integration formula is topological and applies to every
smooth disc. Its integer periods, together with actual positivity, give a
uniform `2π` gap for every tame almost complex structure. When every edge is
replaced, all original degrees are even and the gap improves to `4π`.
These are physical area bounds, independent of a native Maslov calibration.
-/

public noncomputable section

open CategoryTheory Classical Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E]

/-- Every original smooth stage disc has an integer `2π` area period. -/
theorem graphStageDisc_area_mem_two_pi (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    ∃ n : ℤ, u.area (sphereProductForm (Dart E)) = (2 * Real.pi) * (n : ℝ) :=
  ⟨∑ e : E, stageDegrees s u.relClass e, graphStageDisc_area s u⟩

/-- A disc constant on its actual closed source has zero physical area,
by its full original relative class and the stage integration theorem. -/
theorem graphStageDisc_area_zero_of_not_nonconstant (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) (hu : ¬ u.Nonconstant) :
    u.area (sphereProductForm (Dart E)) = 0 := by
  rw [graphStageDisc_area, disc_relClass_eq_zero_of_not_nonconstant u hu, map_zero]
  change (2 * Real.pi) * ((∑ _e : E, (0 : ℤ) : ℤ) : ℝ) = 0
  simp

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

/-- The first positive physical disc area is at least `2π` at every
literal stage, uniformly over all tame structures on the original target. -/
theorem graphStageDisc_two_pi_le_area_of_tame (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hu : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area (sphereProductForm (Dart E)) := by
  obtain ⟨n, hn⟩ := graphStageDisc_area_mem_two_pi s u.val
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u hJ hu
  rw [hn] at hp ⊢
  have hnR : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hnI : (0 : ℤ) < n := by exact_mod_cast hnR
  have hge : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  nlinarith [Real.pi_pos]

/-- Zero area is equivalent to constancy on the original closed source
for any tame structure, without a round-coordinate hypothesis. -/
theorem graphStageDisc_area_zero_iff_of_tame (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) :
    u.val.area (sphereProductForm (Dart E)) = 0 ↔ ¬ u.val.Nonconstant := by
  constructor
  · intro h hn
    have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u hJ hn
    rw [h] at hp
    exact lt_irrefl _ hp
  · exact graphStageDisc_area_zero_of_not_nonconstant s u.val

/-- A disc below the first positive period is constant in its original
physical map, and hence represents zero in the full relative group. -/
theorem graphStageDisc_small_area_relClass_zero (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hu : u.val.area (sphereProductForm (Dart E)) < 2 * Real.pi) :
    u.val.relClass = 0 := by
  apply disc_relClass_eq_zero_of_not_nonconstant
  intro hn
  exact hu.not_ge (graphStageDisc_two_pi_le_area_of_tame s hJ u hn)

/-- At the fully replaced stage, the exact original area period is `4π`
times the sum of the actual antidiagonal intersection degrees. -/
theorem graphStageDisc_univ_area (u :
    Disc (sphereProductModel (Dart E)) (edgeStage (Finset.univ : Finset E))) :
    u.area (sphereProductForm (Dart E)) = (4 * Real.pi) *
      ((∑ e : E, stageDiagonalDegree Finset.univ e (Finset.mem_univ e) u.relClass : ℤ) : ℝ) := by
  rw [graphStageDisc_area]
  simp_rw [graphStageDegrees_of_mem Finset.univ _ (Finset.mem_univ _)]
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- Every nonconstant disc at the actual all-antidiagonal stage costs
at least `4π`, for every tame target structure. -/
theorem graphStageDisc_univ_four_pi_le_area_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E))
      (edgeStage (Finset.univ : Finset E)) J) (hu : u.val.Nonconstant) :
    4 * Real.pi ≤ u.val.area (sphereProductForm (Dart E)) := by
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u hJ hu
  rw [graphStageDisc_univ_area] at hp ⊢
  let n : ℤ := ∑ e : E,
    stageDiagonalDegree Finset.univ e (Finset.mem_univ e) u.val.relClass
  have hnR : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hnI : (0 : ℤ) < n := by exact_mod_cast hnR
  have hge : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  change 4 * Real.pi ≤ 4 * Real.pi * (n : ℝ)
  nlinarith [Real.pi_pos]

/-- The actual all-antidiagonal stage admits no disc of physical area
`2π`, even when the tame structure is not a product structure. -/
theorem graphStageDisc_univ_area_ne_two_pi_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E))
      (edgeStage (Finset.univ : Finset E)) J) :
    u.val.area (sphereProductForm (Dart E)) ≠ 2 * Real.pi := by
  intro h
  by_cases hn : u.val.Nonconstant
  · have hb := graphStageDisc_univ_four_pi_le_area_of_tame hJ u hn
    rw [h] at hb
    linarith [Real.pi_pos]
  · have hz := graphStageDisc_area_zero_of_not_nonconstant Finset.univ u.val hn
    rw [h] at hz
    linarith [Real.pi_pos]

/-- In a finite family of actual stage discs with total area `2π`, one
disc carries all the area and every other physical disc is constant. -/
theorem graphStageDiscFamily_unique_nonconstant_at_two_pi {ι : Type} [Fintype ι]
    (s : Finset E) (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : ι → HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hE : ∑ i, (u i).val.area (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ i, (u i).val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      (u i).val.Nonconstant ∧ ∀ j, j ≠ i → ¬ (u j).val.Nonconstant := by
  have ha (i : ι) := (u i).area_nonneg hJ
  have hda (i : ι) (hi : 0 < (u i).val.area (sphereProductForm (Dart E))) :
      2 * Real.pi ≤ (u i).val.area (sphereProductForm (Dart E)) := by
    apply graphStageDisc_two_pi_le_area_of_tame s hJ
    by_contra hn
    exact hi.ne' (graphStageDisc_area_zero_of_not_nonconstant s (u i).val hn)
  obtain ⟨i, hi, hrest, _⟩ := exists_single_disc_at_two_pi
    (a := fun i ↦ (u i).val.area (sphereProductForm (Dart E)))
    (b := fun _ : Empty ↦ (0 : ℝ)) ha (fun _ ↦ le_rfl) hda
    (fun j ↦ j.elim) (by simpa using hE)
  refine ⟨i, hi, ?_, fun j hj ↦ (graphStageDisc_area_zero_iff_of_tame s hJ (u j)).1 (hrest j hj)⟩
  by_contra hn
  have hz := graphStageDisc_area_zero_of_not_nonconstant s (u i).val hn
  rw [hi] at hz
  linarith [Real.pi_pos]

end JainFirst.Floer.V4
