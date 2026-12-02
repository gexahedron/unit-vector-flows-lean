module

public import JainFirst.Floer.PolygonCapExtension
public import JainFirst.Floer.PolygonClassOrientation
import JainFirst.TrineHolomorphicDisc
import all JainFirst.DiscAreaClassSource
import all JainFirst.Floer.PolygonClassOrientation

/-! A determinant section over the complex-oriented compactified disk. -/

public noncomputable section

open Bundle CategoryTheory Metric Set TauCeti
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open DiscAreaComparison

local notation "D₂" => TopCat.disk 2
local notation "B₁" => TopCat.diskBoundary 2
local notation "Q" => diskBoundaryPair 2

/-- The standard real two-disc in the ordered complex coordinates `1, I`. -/
def standardToComplexDisc : C(D₂, closedDisc) :=
  ⟨fun z ↦ ⟨diskComplexParameter z,
    TrineHolomorphicDisc.diskComplexParameter_mem z⟩,
    diskComplexParameter.continuous.subtype_mk _⟩

@[simp] theorem standardToComplexDisc_comp_complexToStandardDisc :
    standardToComplexDisc.comp complexToStandardDisc = ContinuousMap.id closedDisc := by
  apply ContinuousMap.ext
  intro z
  exact Subtype.ext (diskComplexParameter_diskPoint z.val z.property)

@[simp] theorem standardToComplexDisc_complexToStandardDisc (z : closedDisc) :
    standardToComplexDisc (complexToStandardDisc z) = z :=
  ContinuousMap.congr_fun standardToComplexDisc_comp_complexToStandardDisc z

theorem standardToComplexDisc_boundary (z : B₁) :
    standardToComplexDisc ((Q).map z) = boundaryInclusion (sphereOneIsoCircleUnlifted.hom z) := by
  exact Subtype.ext (diskComplexParameter_boundary_eq_circle z)

theorem complexToStandardDisc_boundary (z : discBoundary) :
    complexToStandardDisc (boundaryInclusion z) = (Q).map (sphereOneIsoCircleUnlifted.inv z) :=
  (ContinuousMap.congr_fun complexToStandardBoundary_inclusion z).symm

variable {B ι : Type} [TopologicalSpace B] (C : VectorBundleCore ℂ B ℂ ι)
  (f : C(closedDisc, B))

local notation "T" => thomPair ℂ C.Fiber
private def closedDiscBoundarySubset : Set closedDisc := Subtype.val ⁻¹' discBoundary
local notation "A" => closedDiscBoundarySubset

local instance : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) :=
  fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _

private def complexDiscBoundaryToCircle : C(A, discBoundary) :=
  ⟨fun z ↦ ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- Extend the boundary section on the expanded complex disc and preserve the
exact radial homotopy there. The extension also defines a map out of the
standard two-disc pair used for the complex orientation class. -/
theorem exists_complexDiscWindingPairMap
    (b : C(discBoundary, (T).snd))
    (hb : ∀ z, (b z).val.proj = f (boundaryInclusion z)) :
    ∃ (w : Q ⟶ T) (h : TopCat.Homotopy (TopCat.ofHom f ≫ zeroSectionHom ℂ C.Fiber)
        (TopCat.ofHom complexToStandardDisc ≫ TopPair.Hom.fst w)),
      (∀ z, (TopPair.Hom.fst w z).proj = f (standardToComplexDisc z)) ∧
        ∀ (t : I) (z : discBoundary), h (t, boundaryInclusion z) =
          TotalSpace.mk' ℂ (f (boundaryInclusion z)) ((t : ℝ) • (b z).val.2) := by
  let Q' := TopPair.ofSubset (X := TopCat.of closedDisc) A
  have hc : IsClosed A := isClosed_sphere.preimage continuous_subtype_val
  let b' : (Q').snd ⟶ (T).snd := TopCat.ofHom (b.comp complexDiscBoundaryToCircle)
  have hb' (z : (Q').snd) : (b' z).val.proj = f z.val := hb (complexDiscBoundaryToCircle z)
  obtain ⟨w₀,h₀,hw₀,hbase,h⟩ := exists_windingPairMap_of_boundarySection C f hc b' hb'
  let o : C(B₁, A) := ⟨fun z ↦ ⟨standardToComplexDisc ((Q).map z),
      mem_sphere_zero_iff_norm.mpr (norm_diskComplexParameter_boundary z)⟩,
    (standardToComplexDisc.continuous.comp ((Q).map).hom.continuous).subtype_mk _⟩
  let α : Q ⟶ Q' := TopPair.ofHom (TopCat.ofHom standardToComplexDisc) (TopCat.ofHom o)
    (TopCat.ext fun _ ↦ rfl)
  let w : Q ⟶ T := α ≫ w₀
  have hf : TopCat.ofHom complexToStandardDisc ≫ TopPair.Hom.fst w = TopPair.Hom.fst w₀ := by
    exact TopCat.ext fun z ↦ congrArg (TopPair.Hom.fst w₀)
      (standardToComplexDisc_complexToStandardDisc z)
  refine ⟨w, h₀.cast rfl (congrArg TopCat.Hom.hom hf.symm), fun z ↦ hbase (standardToComplexDisc z), ?_⟩
  intro t z
  have hz : (TopPair.Hom.fst w₀ (boundaryInclusion z)) =
      (b z).val := by
    let x : (Q').snd := ⟨boundaryInclusion z, z.property⟩
    have eq := TopPair.Hom.w_apply w₀ x
    rw [hw₀] at eq
    exact eq.symm
  change h₀ (t, boundaryInclusion z) = _
  rw [h, hz]

end JainFirst.Floer
