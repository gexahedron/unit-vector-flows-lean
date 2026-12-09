module

public import JainFirst.J0TriangleSphereArea
public import JainFirst.J0FixedDiscCompactness
public import JainFirst.HigherJetDiscBounds
public import JainFirst.DiscAreaClass
import all JainFirst.TrineLagrangian
import all JainFirst.TrineRelativeArea
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Fixed-area compactness for actual product-holomorphic triangle discs

The area comparison identifies actual disc integrals with their relative periods.
Integral intersection coordinates give the `2π` disc threshold, and the native sphere comparison
gives the strict sphere threshold. Closed-form extraction and HJ4's uniform jets
then supply fixed-structure compactness, including eventual relative class equality.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section FixedStructure

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- Closed-form compactness at a single tame structure needs only the geometric
minimal-disc bound and strict sphere bound. The embedding and all jet bounds are proved. -/
theorem fixedDiscSequentialCompactness_of_isClosed
    (hclosed : form.IsClosed) (hL : hform.IsLagrangianEmbedding I' j)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Tames J)
    {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I (range j) J,
      v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J,
      (∃ x y, v.val x ≠ v.val y) → A < v.area form) :
    FixedDiscSequentialCompactness form (range j) J A := by
  obtain ⟨n, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he' := he.isImmersion_of_injective_mfderiv (by simp) hinj
  apply fixedDiscSequentialCompactness_of_isClosed_and_local_jet_bounds
    hemb.isEmbedding he' hclosed hL J hJ hA hdisc hsphere
  intro u v ρ _ _ hval
  exact exists_local_reparametrized_disc_jets hemb.isEmbedding he' hL hJ
    (structuresConverge_const J) u v ρ hval

end FixedStructure

/-- The actual area integral of every smooth triangle disc is its relative area.
This specializes POT3's source integration theorem to the fixed trine boundary. -/
theorem j0R4_triangleDisc_area_eq_relativeArea (u : Disc triangleModel triangle) :
    u.area trineProductForm = trineRelativeArea u.relClass := by
  let : ChartedSpace (Fin 3 → ℝ) triangle := trineLevelChartedSpace
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ triangle := trineLevelIsManifold
  let : CompactSpace triangle := trineLevelCompactSpace
  exact DiscAreaComparison.area_eq_relativeArea
    isLagrangianEmbedding_trineLevel.isSmoothEmbedding trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel u

/-- The actual area integral in every positive diagonal class is `2π`. -/
theorem j0R4_triangleDisc_area_of_diagonalClass (i : Fin 3)
    (u : Disc triangleModel triangle) (hclass : u.relClass = trineDiagonalBasis i) :
    u.area trineProductForm = 2 * Real.pi := by
  rw [j0R4_triangleDisc_area_eq_relativeArea, hclass, trineRelativeArea_diagonalBasis]

/-- Every nonconstant actual product-holomorphic triangle disc has area at least `2π`. -/
theorem triangleProduct_two_pi_le_disc_area
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hnc : u.val.Nonconstant) : 2 * Real.pi ≤ u.val.area trineProductForm := by
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap
    triangleProductStructure_tames isLagrangianEmbedding_trineLevel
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
    (by positivity : 0 ≤ 2 * Real.pi)

/-- Actual `J₀` triangle discs of area `2π` have a smooth unbubbled strict-subsequence
limit of area `2π`, and their relative classes eventually equal the limit class. -/
theorem triangleProduct_fixedDiscSequentialCompactness :
    FixedDiscSequentialCompactness trineProductForm triangle
      triangleProductStructure (2 * Real.pi) := by
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  have hdisc : ∀ v : HolomorphicDisc triangleModel
      (range (Subtype.val : TrineLevel → TrineProduct)) triangleProductStructure,
      v.val.Nonconstant → 2 * Real.pi ≤ v.val.area trineProductForm := by
    rw [hrange]
    exact triangleProduct_two_pi_le_disc_area
  have hc := fixedDiscSequentialCompactness_of_isClosed
    (j := (Subtype.val : TrineLevel → TrineProduct))
    isSymplectic_trineProductForm.isClosed isLagrangianEmbedding_trineLevel
    triangleProductStructure triangleProductStructure_tames (by positivity : 0 < 2 * Real.pi)
    hdisc triangleProduct_two_pi_lt_sphere_area
  simpa only [hrange] using hc

end JainFirst.Floer
