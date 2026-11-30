module

public import JainFirst.PaperFaithful.Pearl2.TrineProductCompatibility
public import JainFirst.Native.NativeRelativeHilbertFamily
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.NativeRelativeHilbertFamily

/-! Genuine compatible almost complex structures for ordinary trine
discs. The separable Hilbert parameter acts on the physical target
only, through smooth ambient fields and their tangent restriction. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 7300000

local notation "M" => TrineProduct
local notation "Iₘ" => triangleModel
local notation "V" => (Fin 3 → Vec3)
local notation "Λ" => HilbertParameters
local notation "ModelE" => (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "EndAt" x:max => (TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x)
local notation "σ" => trineProductForm
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "J₀" => triangleProductStructure
local notation "hJ" => triangleProductStructure_compatible

/-- The actual nested trine target in the round ambient sphere coordinates. -/
def trineAmbientInclusion : M → V :=
  sphereProductInclusion (Fin 3) ∘ JainFirst.Native.BlockG.triangleCoordinates.symm

/-- Retraction to the nested trine target on the open nonzero-coordinate set. -/
def trineAmbientNormalize : V → M :=
  JainFirst.Native.BlockG.triangleCoordinates ∘ sphereProductNormalize (Fin 3)

private theorem trineAmbientInclusion_smooth : ContMDiff Iₘ 𝓘(ℝ, V) ∞ trineAmbientInclusion :=
  (sphereProductInclusion_contMDiff (Fin 3)).comp JainFirst.Native.BlockG.triangleCoordinates.symm.contMDiff

private theorem trineAmbientNormalize_smooth :
    ContMDiffOn 𝓘(ℝ, V) Iₘ ∞ trineAmbientNormalize (sphereProductAmbientOpen (Fin 3) : Set V) :=
  JainFirst.Native.BlockG.triangleCoordinates.contMDiff.comp_contMDiffOn (contMDiffOn_sphereProductNormalize (Fin 3))

private theorem trineAmbientInclusion_mem (x : M) :
    trineAmbientInclusion x ∈ (sphereProductAmbientOpen (Fin 3) : Set V) :=
  sphereProductInclusion_mem_ambientOpen (Fin 3) _

private theorem trineAmbientNormalize_left : LeftInverse trineAmbientNormalize trineAmbientInclusion := by
  intro x
  unfold trineAmbientNormalize trineAmbientInclusion
  simp only [comp_apply, sphereProductNormalize_inclusion, Diffeomorph.apply_symm_apply]

/-- The actual smooth ambient test field restricted to the physical
tangent bundle and projected to compatible Cayley directions. -/
abbrev trineTargetCayleyDirection (K : Compacts (ℝ × V)) (a : Λ) (x : M) : EndAt x :=
  nativeRelativeHilbertCoefficient σ J₀ trineAmbientInclusion trineAmbientNormalize K (fun _ ↦ 1) a (0, x)

/-- There is a separable Hilbert family of actual compatible target
structures with product base, using the exact normalized endpoint operator
of the synthesized compatible Cayley field. Its support contains the full
physical target in its interior at the evaluation slice. -/
theorem exists_trineOrdinaryHilbertStructures :
    ∃ (K : Compacts (ℝ × V)) (r : ℝ)
      (F : ContMDiffAlmostComplexStructureFamily Iₘ M 𝓘(ℝ, Λ) Λ ⊤),
      ({0} : Set ℝ) ×ˢ range trineAmbientInclusion ⊆ interior (K : Set (ℝ × V)) ∧
      0 < r ∧ F.freezeSmooth 0 = J₀ ∧ (∀ a, (σ).Compatible (F.freezeSmooth a)) ∧
      ∀ a x, let C := trineTargetCayleyDirection K ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) x
        C.toLinearMap ∈ ((hσ).symplecticFormAt x).compatibleCayleyBall ((J₀).almostComplexStructureAt x) ∧
          (F.freezeSmooth a).toEndomorphism x = (J₀).toEndomorphism x * (1 + C) * Ring.inverse (1 - C) := by
  have hK₀ : IsCompact (({0} : Set ℝ) ×ˢ range trineAmbientInclusion) :=
    isCompact_singleton.prod (isCompact_range trineAmbientInclusion_smooth.continuous)
  obtain ⟨K₀, hK, hK'⟩ := exists_compact_superset hK₀
  let K : Compacts (ℝ × V) := ⟨K₀, hK⟩
  have hRaw := contMDiff_nativeRelativeHilbertCoefficient σ hσ J₀ trineAmbientInclusion trineAmbientNormalize
    (sphereProductAmbientOpen (Fin 3)).isOpen trineAmbientInclusion_smooth trineAmbientNormalize_smooth
    (fun x _ ↦ trineAmbientInclusion_mem x) trineAmbientNormalize_left K (fun _ ↦ 1) contDiff_const
  let c (q : M × Λ) := trineTargetCayleyDirection K q.2 q.1
  have hc : ContMDiff ((Iₘ).prod 𝓘(ℝ, Λ)) ((Iₘ).prod 𝓘(ℝ, ModelE →L[ℝ] ModelE)) ∞
      (fun q : M × Λ ↦ TotalSpace.mk' (ModelE →L[ℝ] ModelE)
        (E := fun x : M ↦ EndAt x) q.1 (c q)) :=
    hRaw.comp (contMDiff_snd.prodMk ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst))
  have hZero (x : M) : c (x, 0) = 0 :=
    nativeRelativeHilbertCoefficient_zero_parameter σ J₀ trineAmbientInclusion trineAmbientNormalize K _ (0, x)
  have hcComp (q : M × Λ) : (c q).toLinearMap ∈
      ((hσ).symplecticFormAt q.1).compatibleTangentSpace ((J₀).almostComplexStructureAt q.1) :=
    nativeCompatibleDirection_mem σ J₀ hσ (hJ).invariant _ _
  obtain ⟨r, hr, hs⟩ := exists_nativeCompatibleCayleyNeighborhood σ J₀ hσ (hJ).compatibleAt
    (contMDiff_id : ContMDiff Iₘ Iₘ ∞ (id : M → M)) isCompact_univ c hc hZero hcComp
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hθr (a : Λ) : θ a ∈ ball (0 : Λ) r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact θ.map_source (by rw [show θ.source = univ from OpenPartialHomeomorph.univBall_source ..]; trivial)
  let C (q : Λ × M) := c (q.2, θ q.1)
  have hC : ContMDiff (𝓘(ℝ, Λ).prod Iₘ) ((Iₘ).prod 𝓘(ℝ, ModelE →L[ℝ] ModelE)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (ModelE →L[ℝ] ModelE)
        (E := fun x : M ↦ EndAt x) q.2 (C q)) :=
    hc.comp (contMDiff_snd.prodMk (hθ.contMDiff.comp contMDiff_fst))
  have hCB (q : Λ × M) : (C q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2) :=
    hs q.2 (mem_univ _) (θ q.1) (hθr q.1)
  let L (q : Λ × M) := nativeCayleyPoint σ hσ J₀ (hJ).compatibleAt q.2 (C q) (hCB q)
  have hL : ContMDiff (𝓘(ℝ, Λ).prod Iₘ) ((Iₘ).prod 𝓘(ℝ, ModelE →L[ℝ] ModelE)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (ModelE →L[ℝ] ModelE)
        (E := fun x : M ↦ EndAt x) q.2 ((L q).val.toLinearMap.toContinuousLinearMap)) :=
    contMDiff_nativeCayleyPoint_along σ hσ J₀ (hJ).compatibleAt contMDiff_snd C hCB hC
  let F : ContMDiffAlmostComplexStructureFamily Iₘ M 𝓘(ℝ, Λ) Λ ⊤ :=
    ContMDiffAlmostComplexStructureFamily.ofContMDiff
      (fun q ↦ (L q).val.toLinearMap.toContinuousLinearMap) hL
      (fun q v ↦ (L q).val.apply_apply v)
  have hRead (a : Λ) (x : M) : (F.freezeSmooth a).toEndomorphism x =
      (L (a, x)).val.toLinearMap.toContinuousLinearMap := by
    simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply, F,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply]
  have hEq (a : Λ) (x : M) : (F.freezeSmooth a).toEndomorphism x =
      (J₀).toEndomorphism x * (1 + C (a, x)) * Ring.inverse (1 - C (a, x)) :=
    (hRead a x).trans (nativeCayleyPoint_toContinuousLinearMap σ hσ J₀ (hJ).compatibleAt x (C (a, x)) (hCB (a, x)))
  have hRef : F.freezeSmooth 0 = J₀ := by
    ext x v
    have hθ₀ : θ (0 : Λ) = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    have hz : C (0, x) = 0 := by
      change c (x, θ (0 : Λ)) = 0
      rw [hθ₀]
      exact hZero x
    have h := hEq 0 x
    simp only [hz, add_zero, sub_zero, Ring.inverse_one, mul_one] at h
    exact DFunLike.congr_fun h v
  refine ⟨K, r, F, hK', hr, hRef, ?_, fun a x ↦ ⟨hCB (a, x), hEq a x⟩⟩
  intro a
  apply (hσ).compatible_iff.2
  intro x
  have he : (F.freezeSmooth a).almostComplexStructureAt x = (L (a, x)).val := by
    apply AlmostComplexStructure.toLinearMap_injective
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, hRead]
    exact (LinearMap.coe_toContinuousLinearMap _)
  rw [he]
  exact (L (a, x)).property

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
