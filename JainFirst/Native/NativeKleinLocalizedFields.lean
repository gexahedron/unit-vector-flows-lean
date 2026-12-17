module

public import JainFirst.Native.NativeKleinCayleyCompatibility
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import all JainFirst.Native.NativeCompatibleDirections
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Localized native compatible directions with prescribed value

A compactly supported smooth section supplies the prescribed fibre value.
The native compatible projection, scaled by one quarter, preserves that
value. An independent time bump gives exact support in an arbitrary product
neighborhood, without choosing a global trivialization of the tangent
bundle.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

/-- Every prescribed compatible tangent value has a smooth native field
supported in the given time-target product neighborhood. -/
theorem exists_nativeCompatibleLocalizedField (hJ : σ.Invariant J)
    (t : ℝ) (x : M) (T : Set ℝ) (U : Set M)
    (hT : IsOpen T) (ht : t ∈ T) (hU : IsOpen U) (hx : x ∈ U)
    (A : EndAt x)
    (hA : A.toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) :
    ∃ C : ∀ q : Time, EndAt q.2,
      ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
        (fun q : Time ↦ TotalSpace.mk' End (E := fun y : M ↦ EndAt y) q.2 (C q)) ∧
      (∀ q, (C q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2)) ∧
      C (t, x) = A ∧
      (∀ q : Time, q.1 ∉ T → C q = 0) ∧
      (∀ q : Time, q.2 ∉ U → C q = 0) := by
  obtain ⟨S, hSx, _, hSU⟩ :=
    ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (n := ∞)
      (I := I) (F := End) (V := fun y : M ↦ EndAt y) x ((1 / 4 : ℝ) • A) (hU.mem_nhds hx)
  obtain ⟨ψ, hψS, _, hψ, _, hψ₁⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hT.mem_nhds ht)
  let C (q : Time) : EndAt q.2 := ψ q.1 • nativeCompatibleDirection σ J q.2 (S q.2)
  have hSmooth : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun y : M ↦ EndAt y) q.2 (C q)) :=
    (hψ.contMDiff.comp contMDiff_fst).smul_totalSpace
      (contMDiff_nativeCompatibleDirection_along σ J hσ contMDiff_snd
        (S.contMDiff.comp contMDiff_snd))
  have hCompat (q : Time) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2) :=
    Submodule.smul_mem _ (ψ q.1) (nativeCompatibleDirection_mem σ J hσ hJ _ _)
  refine ⟨C, hSmooth, hCompat, ?_, ?_, ?_⟩
  · change ψ t • nativeCompatibleDirection σ J x (S x) = A
    rw [hψ₁, one_smul, hSx, nativeCompatibleDirection_of_mem σ J hσ x
      ((1 / 4 : ℝ) • A) (Submodule.smul_mem _ _ hA), smul_smul]
    norm_num
  · intro q hq
    have hzero : ψ q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hp ↦ hq (hψS hp))
    simp only [C, hzero, zero_smul]
  · intro q hq
    have hzero : S q.2 = 0 := S.eq_zero_of_notMem_tsupport (fun hp ↦ hq (hSU hp))
    ext v
    simp [C, hzero, nativeCompatibleDirection, nativeSymplecticSkewSum]

end JainFirst.Native.Slice.Block.F3
