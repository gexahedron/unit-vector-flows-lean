module

public import JainFirst.StripSectionConstraints
import all JainFirst.StripSectionCayley
import all JainFirst.StripCompatibleCharts
import all TauCeti.Geometry.Symplectic.Cayley.Basic

/-!
# Compatible charts for supported boundary-fixed sections

For a varying symplectic form and a compatible base structure in a fixed bundle
trivialization, the actual compatible fields with supported `Cᵏ` increments and
prescribed boundary values are homeomorphic to an open subset of a closed Banach
subspace. The maps are the norm-smooth rational maps already constructed. Global
gluing of different base charts is a separate geometric construction.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {K : Compacts X} (σ : X → SymplecticForm V)
  (J : X → AlmostComplexStructure V) (S : Set X)

local notation "E" => NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K
local notation "A" => fun x ↦ LinearMap.toContinuousLinearMap
  (AlmostComplexStructure.toLinearMap (J x))

/-- Actual compatible endomorphism fields, represented by their supported `Cᵏ`
increments from the base and satisfying the prescribed boundary value. -/
def compatibleSectionIncrements : Set E :=
  {f | (∀ x, ∃ L : AlmostComplexStructure V, (σ x).Compatible L ∧
      A x + f x = LinearMap.toContinuousLinearMap L.toLinearMap) ∧
    EqOn (f : X → V →L[ℝ] V) 0 S}

/-- Compatible Cayley coordinates in the actual closed boundary-value Banach space. -/
def compatibleSectionCoordinateDomain : Set (cayleySectionDirections (k := k) (K := K) σ J S) :=
  {C | ∀ x, (C.val x).toLinearMap ∈ (σ x).compatibleCayleyBall (J x)}

/-- This is an open coordinate domain in the actual boundary-value Banach model. -/
theorem isOpen_compatibleSectionCoordinateDomain (hJ : ∀ x, (σ x).Compatible (J x))
    (hq : Continuous (fun p : X × V ↦ σ p.1 p.2 (J p.1 p.2))) :
    IsOpen (compatibleSectionCoordinateDomain (k := k) (K := K) σ J S) :=
  isOpen_compatibleSectionCoordinates σ J S hJ hq

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem base_square (x : X) : A x * A x = -1 := by
  ext v
  exact (J x).apply_apply v

private theorem increment_denominator (hJ : ∀ x, (σ x).Compatible (J x))
    {f : E} (hf : f ∈ compatibleSectionIncrements σ J S) (x : X) :
    IsUnit (1 - A x * (A x + f x)) := by
  obtain ⟨L, hL, hLf⟩ := hf.1 x
  rw [hLf]
  exact (hJ x).tames.isUnit_one_sub_mul_of_toLinearMap hL.tames
    (LinearMap.coe_toContinuousLinearMap (J x).toLinearMap)
    (LinearMap.coe_toContinuousLinearMap L.toLinearMap)

private theorem increment_coordinate_mem (hJ : ∀ x, (σ x).Compatible (J x))
    (hA : ContDiff ℝ k A) {f : E} (hf : f ∈ compatibleSectionIncrements σ J S) (x : X) :
    (sectionCayley hA f x).toLinearMap ∈ (σ x).compatibleCayleyBall (J x) := by
  obtain ⟨L, hL, hLf⟩ := hf.1 x
  have heq : sectionCayley hA f x = compatibleCayleyCoordinate (J x) L := by
    rw [sectionCayley_apply hA (base_square J) f (increment_denominator σ J S hJ hf) x,
      hLf, compatibleCayleyCoordinate_eq]
  rw [heq]
  exact ((compatibleCayleyHomeomorph (hJ x)) ⟨L, hL⟩).property

private def sectionChartForward (hJ : ∀ x, (σ x).Compatible (J x))
    (hA : ContDiff ℝ k A) (f : compatibleSectionIncrements (k := k) (K := K) σ J S) :
    compatibleSectionCoordinateDomain (k := k) (K := K) σ J S := by
  have hball := increment_coordinate_mem σ J S hJ hA f.property
  have hlinear : sectionCayley hA f.val ∈ cayleySectionDirections σ J S := by
    rw [mem_cayleySectionDirections]
    refine ⟨fun x ↦ ?_, sectionCayley_eqOn_zero hA f.property.2⟩
    have h := hball x
    refine ⟨?_, h.2⟩
    rw [AlmostComplexStructure.mem_tangentSpace, h.1.1]
    exact neg_add_cancel _
  exact ⟨⟨sectionCayley hA f.val, hlinear⟩, hball⟩

private def sectionChartInverse (hJ : ∀ x, (σ x).Compatible (J x))
    (hA : ContDiff ℝ k A) (C : compatibleSectionCoordinateDomain (k := k) (K := K) σ J S) :
    compatibleSectionIncrements (k := k) (K := K) σ J S := by
  have hunit : ∀ x, IsUnit (1 - C.val.val x) := fun x ↦
    SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (C.property x))
  refine ⟨sectionInverseCayley hA C.val.val, ?_, ?_⟩
  · intro x
    let L := (compatibleCayleyHomeomorph (hJ x)).symm ⟨C.val.val x, C.property x⟩
    refine ⟨L.val, L.property, ?_⟩
    rw [sectionInverseCayley_apply hA _ hunit x,
      compatibleCayleyHomeomorph_symm_formula (hJ x)]
    abel
  · exact sectionInverseCayley_eqOn_zero hA
      ((mem_cayleySectionDirections σ J S C.val.val).1 C.val.property).2

/-- A genuine compatible boundary-fixed section chart in the supported `Cᵏ` norm.
Its target is the open domain in the closed Banach space `cayleySectionDirections`.
The base and compatible fields may vary with the base point. -/
def compatibleSectionCayleyHomeomorph (hJ : ∀ x, (σ x).Compatible (J x))
    (hA : ContDiff ℝ k A) :
    compatibleSectionIncrements (k := k) (K := K) σ J S ≃ₜ
      compatibleSectionCoordinateDomain (k := k) (K := K) σ J S where
  toFun := sectionChartForward σ J S hJ hA
  invFun := sectionChartInverse σ J S hJ hA
  left_inv f := by
    apply Subtype.ext
    exact (sectionCayleyOpenPartialHomeomorph hA (base_square J)).left_inv
      (increment_denominator σ J S hJ f.property)
  right_inv C := by
    apply Subtype.ext
    apply Subtype.ext
    apply (sectionCayleyOpenPartialHomeomorph hA (base_square J)).right_inv
    exact fun x ↦ SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (C.property x))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.2
    intro f
    exact (contDiffAt_sectionCayley (n := 0) hA (base_square J)
      (increment_denominator σ J S hJ f.property)).continuousAt.comp continuousAt_subtype_val
  continuous_invFun := by
    have hc : Continuous (fun D :
        compatibleSectionCoordinateDomain (k := k) (K := K) σ J S ↦ D.val.val) :=
      (cayleySectionDirections σ J S).subtypeL.continuous.comp continuous_subtype_val
    have hraw : Continuous (fun D :
        compatibleSectionCoordinateDomain (k := k) (K := K) σ J S ↦
          sectionInverseCayley hA D.val.val) := by
      apply continuous_iff_continuousAt.2
      intro C
      have hunit : ∀ x, IsUnit (1 - C.val.val x) := fun x ↦
        SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
          (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (C.property x))
      exact (contDiffAt_sectionInverseCayley (n := 0) hA hunit).continuousAt.comp
        (f := fun D : compatibleSectionCoordinateDomain (k := k) (K := K) σ J S ↦ D.val.val)
        hc.continuousAt
    exact hraw.subtype_mk fun C ↦ (sectionChartInverse σ J S hJ hA C).property

end JainFirst.UREG
