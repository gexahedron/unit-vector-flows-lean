module

public import JainFirst.J0TriangleDiscCompactness
import all JainFirst.J0TriangleSphereArea
import all JainFirst.J0TriangleDiscCompactness
import all JainFirst.TrineLagrangian

/-! The sharp minimum disc and sphere area bounds hold for every
structure tamed by the trine product form. -/

public noncomputable section

open CategoryTheory Complex Filter Function HomologicalComplex Manifold MeasureTheory Metric
open Module Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

open JainFirst.SphereAreaComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Every nonconstant disc for a tame trine structure has positive
integral intersection sum and actual area at least `2π`. -/
theorem triangleTame_two_pi_le_disc_area {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hJ : trineProductForm.Tames J) (u : HolomorphicDisc triangleModel triangle J)
    (hnc : u.val.Nonconstant) : 2 * Real.pi ≤ u.val.area trineProductForm := by
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap hJ isLagrangianEmbedding_trineLevel
  rw [hrange] at hgap
  have hpos := hε.trans_le (u.le_area_of_gap hgap hnc)
  let n : ℤ := ∑ i, trineIntersection u.val.relClass i
  have harea : u.val.area trineProductForm = (2 * Real.pi) * (n : ℝ) := by
    rw [j0R4_triangleDisc_area_eq_relativeArea, trineRelativeArea_eq_intersection_sum]
    simp only [n, Int.cast_sum]
  rw [harea] at hpos ⊢
  have hn : 0 < n := by
    have h : 0 < (n : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi)

/-- The round product area of any smooth sphere is an integral multiple
of `4π`. The auxiliary parameter only supplies its smooth representative. -/
theorem triangleSphere_area_mem_four_pi {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (u : HolomorphicSphere J) : ∃ n : ℤ, u.area trineProductForm = (4 * Real.pi) * (n : ℝ) := by
  obtain ⟨z, hz⟩ := exists_normalized_cycle
  let a := ContinuousMap.singularHomologyMap ℤ 2 ⟨u.val, u.property.1.continuous⟩
    ((smoothSingularHomologyIso 𝓘(ℝ, ℂ) (OnePoint ℂ) Zₘ 2).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, ℂ) (OnePoint ℂ) : SSet).chainComplex Zₘ).homologyπ 2 z))
  have harea : u.area trineProductForm = trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) := by
    rw [HolomorphicSphere.area, ← integral_eq_affine_area trineProductForm u.property.1]
    have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
      contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal trineProductForm
      ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
      mpullback_trineProductForm_trineLevel u.property.1 z
    change trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) = _ at hperiod
    rw [hperiod]
    simpa only [SmoothForm.coe_mpullback] using
      integral_eq_cycle z hz (SmoothForm.mpullback u.val u.property.1 trineProductForm)
  rw [harea]
  exact trineRelativeArea_absolute_mem_four_pi a

private theorem triangleTame_sphere_area_pos {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hJ : trineProductForm.Tames J) (u : HolomorphicSphere J) (hnc : ∃ x y, u.val x ≠ u.val y) :
    0 < u.area trineProductForm := by
  have hi := (SmoothForm.mpullback u.val u.property.1 trineProductForm).isSmoothForm
    |>.integrableTopForm (isClosed_tsupport _).isCompact Complex.basisOneI
  rw [SmoothForm.coe_mpullback] at hi
  have hint : Integrable (boundaryAreaDensity trineProductForm
      (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) univ) :=
    (OnePoint.integrable_apply_coe hi).congr
      (Eventually.of_forall (affine_pullback trineProductForm u.property.1))
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  obtain ⟨ε, hε, hgap⟩ := exists_pos_sphere_area_gap hJ
  apply hε.trans_le
  apply hgap u.property.1.continuous ((u.property.1.of_le (by simp)).comp hcoe) u.property.2 hint
  rintro ⟨a, ha⟩
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy ((ha x).trans (ha y).symm)

/-- The strict sphere gap used in the minimal-area evaluation transport
holds on the whole space of tame structures. -/
theorem triangleTame_four_pi_le_sphere_area {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hJ : trineProductForm.Tames J) (u : HolomorphicSphere J) (hnc : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area trineProductForm := by
  obtain ⟨n, hn⟩ := triangleSphere_area_mem_four_pi u
  have hpos := triangleTame_sphere_area_pos hJ u hnc
  rw [hn] at hpos ⊢
  have hnpos : 0 < n := by
    have h : 0 < (n : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR
    (by positivity : (0 : ℝ) ≤ 4 * Real.pi)

end JainFirst.Floer
