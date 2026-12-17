module

public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyOnFreeRegion
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion

/-!
# Package F of `cylindrical-test-curves--end-perturbations`: the end family exists

`familyExists : FamilyExists G edge hRef upper hUpper hR`. For every height `a` and every collar `U`, the generic
free-region engine `exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion`
(`Pairwise/CobordismFixedBoundaryHilbertFamilyOnFreeRegion.lean:42`) is applied to each end index with base the seed
`P a i = originalHeightData hRef upper hUpper a i` and open set the permitted region `endFreeRegion a U` (open:
`isOpen_chordFlowFreeTarget`; relatively compact: it lies in `(0, 1) × M` and `M` is compact), with the sphere
inclusion/normalization. The Cayley centre `freezeSmooth 0 (P a i)` is the common lower slice `Jref`
(`nativeCylindricalEndReferenceData_freeze_zero`). One parameter for all indices; `choose` over the finite index set.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "P" => originalHeightData hRef upper hUpper

theorem seed_freeze_zero (a : Dart E → Vec3) (i : Finset E × Bool) :
    (P a i).complexStructure.freezeSmooth 0 = Jref :=
  nativeCylindricalEndReferenceData_freeze_zero hRef (hUpper i)

theorem seed_freeze_one (a : Dart E → Vec3) (i : Finset E × Bool) :
    (P a i).complexStructure.freezeSmooth 1 = upper i :=
  nativeCylindricalEndReferenceData_freeze_one hRef (hUpper i)

theorem endFreeRegion_subset (a : Dart E → Vec3) (U : Set Mₛ) :
    endFreeRegion hRef upper hUpper a U ⊆ Ioo (0 : ℝ) 1 ×ˢ univ :=
  inter_subset_left

theorem endFreeRegion_isOpen (a : Dart E → Vec3) {U : Set Mₛ} (hU : IsClosed U) :
    IsOpen (endFreeRegion hRef upper hUpper a U) :=
  isOpen_chordFlowFreeTarget (P a (∅, false)) hω hU

theorem endFreeRegion_closure_isCompact (a : Dart E → Vec3) (U : Set Mₛ) :
    IsCompact (closure (endFreeRegion hRef upper hUpper a U)) :=
  (isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure
    (closure_minimal ((endFreeRegion_subset hRef upper hUpper a U).trans
      (prod_mono Ioo_subset_Icc_self subset_rfl)) (isClosed_Icc.prod isClosed_univ))

theorem sphereProductInclusion_isClosedEmbedding :
    Topology.IsClosedEmbedding (sphereProductInclusion (Dart E)) := by
  have hleft : LeftInverse (sphereProductNormalize (Dart E)) (sphereProductInclusion (Dart E)) :=
    sphereProductNormalize_inclusion (Dart E)
  exact (sphereProductInclusion_contMDiff (Dart E)).continuous.isClosedEmbedding hleft.injective

/-- The engine applied to one index. -/
theorem exists_indexFamily (a : Dart E → Vec3) {U : Set Mₛ} (hU : IsClosed U)
    (i : Finset E × Bool) :
    ∃ (C₀ : ∀ q : ℝ × Mₛ, TangentSpace (sphereProductModel (Dart E)) q.2 →L[ℝ]
        TangentSpace (sphereProductModel (Dart E)) q.2)
      (D : Compacts (ℝ × (Dart E → Vec3))) (χ : ℝ × (Dart E → Vec3) → ℝ) (r : ℝ)
      (family : HilbertParameters → StripData (sphereProductForm (Dart E))),
      (∀ q : ℝ × Mₛ, (C₀ q).toLinearMap ∈
        ((hω).symplecticFormAt q.2).compatibleCayleyBall (Jref.almostComplexStructureAt q.2)) ∧
      (∀ q : ℝ × Mₛ, (P a i).complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show Fₛ →L[ℝ] Fₛ from Jref.toEndomorphism q.2) (C₀ q)) ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
      (∀ q : ℝ × Mₛ, χ (q.1, sphereProductInclusion (Dart E) q.2) ≠ 0 ↔
        q ∈ endFreeRegion hRef upper hUpper a U) ∧
      tsupport χ ⊆ interior (D : Set (ℝ × (Dart E → Vec3))) ∧ 0 < r ∧
      (∀ p, (family p).hamiltonian = (P a i).hamiltonian) ∧
      JointStripComplexSmooth (fun p ↦ (family p).complexStructure) ∧
      (∀ p (q : ℝ × Mₛ),
        (fun C : TangentSpace (sphereProductModel (Dart E)) q.2 →L[ℝ]
            TangentSpace (sphereProductModel (Dart E)) q.2 ↦
          C.toLinearMap ∈ ((hω).symplecticFormAt q.2).compatibleCayleyBall
              (Jref.almostComplexStructureAt q.2) ∧
            (family p).complexStructure.tangentEndomorphism q =
              compatibleCayleyFormula (show Fₛ →L[ℝ] Fₛ from Jref.toEndomorphism q.2) C)
          (C₀ q + nativeRelativeHilbertCoefficient (sphereProductForm (Dart E)) Jref
            (sphereProductInclusion (Dart E)) (sphereProductNormalize (Dart E)) D χ
            ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) r) p) q)) ∧
      ∀ p (q : ℝ × Mₛ), p = 0 ∨ q ∉ endFreeRegion hRef upper hUpper a U →
        (family p).complexStructure.tangentEndomorphism q =
          (P a i).complexStructure.tangentEndomorphism q := by
  have hJ := seed_freeze_zero hRef upper hUpper a i
  obtain ⟨C₀, D, χ, S, r, family, hC₀, hBase, hχ, hχRange, hActive, hSupport, _, hr, hH, hSmooth,
      hCoeff, hFrozen⟩ :=
    exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion (sphereProductForm (Dart E)) hω
      (sphereProductInclusion (Dart E)) (sphereProductNormalize (Dart E))
      (sphereProductAmbientOpen (Dart E)).isOpen (sphereProductInclusion_contMDiff (Dart E))
      sphereProductInclusion_isClosedEmbedding (contMDiffOn_sphereProductNormalize (Dart E))
      (fun x _ ↦ sphereProductInclusion_mem_ambientOpen (Dart E) x)
      (sphereProductNormalize_inclusion (Dart E)) (P a i)
      (endFreeRegion_isOpen hRef upper hUpper a hU)
      (endFreeRegion_closure_isCompact hRef upper hUpper a U)
  rw [hJ] at hC₀ hBase hCoeff
  exact ⟨C₀, D, χ, r, family, hC₀, hBase, hχ, hχRange, hActive, hSupport, hr, hH, hSmooth, hCoeff,
    hFrozen⟩

/-- **Package F.** -/
theorem familyExists : FamilyExists G edge hRef upper hUpper hR := by
  intro a U hU
  choose C₀ D χ r family hC₀ hBase hχ hχRange hActive hSupport hr hH hSmooth hCoeff hFrozen using
    exists_indexFamily hRef upper hUpper a hU.1
  exact ⟨{
    baseCoefficient := C₀
    support := D
    cutoff := χ
    radius := r
    data := fun p i ↦ family i p
    base_valid := hC₀
    base_eq := hBase
    cutoff_smooth := hχ
    cutoff_range := hχRange
    cutoff_active := hActive
    cutoff_support := hSupport
    radius_pos := hr
    sameHamiltonian := fun p i ↦ hH i p
    jointSmooth := hSmooth
    coefficient := fun p i q ↦ hCoeff i p q
    frozen := fun p i q ↦ hFrozen i p q }⟩

end JainFirst.Unconditional.CylindricalEndData
