module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyFromBase
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-! Reconstruction pins the smooth Cayley base, independently of how the
coefficient was chosen when building a common family. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)

local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- Exact reconstruction of the same datum in the compatible Cayley ball
identifies the coefficient with the original smooth base. -/
theorem contMDiff_nativeCayleyBaseField_of_reconstructs
    (base : StripData (I := I) (M := M) σ)
    (C : ∀ q : Time, EndAt q.2)
    (hC : ∀ q : Time, (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall
        ((base.complexStructure.freezeSmooth 0).almostComplexStructureAt q.2))
    (hEq : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (base.complexStructure.freezeSmooth 0).toEndomorphism q.2)
        (C q)) :
    ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C q)) := by
  let J := base.complexStructure.freezeSmooth 0
  obtain ⟨hJ,B,hB,hSmooth,hBase⟩ := exists_nativeCayleyBaseField_of_stripData hσ base
  have he (q : Time) : C q = B q := by
    let omega : SymplecticForm E := hσ.symplecticFormAt q.2
    let j₀ : AlmostComplexStructure E := J.almostComplexStructureAt q.2
    let hc₀ : omega.Compatible j₀ := hJ q.2
    let E₁ := hc₀.compatibleCayleyEquiv
    let c₀ : End := C q
    let b₀ : End := B q
    let c : omega.compatibleCayleyBall j₀ := ⟨c₀.toLinearMap,hC q⟩
    let b : omega.compatibleCayleyBall j₀ := ⟨b₀.toLinearMap,hB q⟩
    have hR : LinearMap.toContinuousLinearMap j₀.toLinearMap =
        (show End from J.toEndomorphism q.2) :=
      (LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap _ _).2
        (SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap J q.2)
    have hc : LinearMap.toContinuousLinearMap (E₁.symm c).val.toLinearMap =
        compatibleCayleyFormula (show End from J.toEndomorphism q.2) c₀ := by
      have hh := hc₀.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap c₀ c.property
      rw [hR] at hh
      exact hh
    have hb : LinearMap.toContinuousLinearMap (E₁.symm b).val.toLinearMap =
        compatibleCayleyFormula (show End from J.toEndomorphism q.2) b₀ := by
      have hh := hc₀.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap b₀ b.property
      rw [hR] at hh
      exact hh
    have hcb : E₁.symm c = E₁.symm b := by
      apply Subtype.ext
      apply AlmostComplexStructure.toLinearMap_injective
      have hh := hc.trans ((hEq q).symm.trans ((hBase q).trans hb.symm))
      exact congrArg (fun L : End ↦ L.toLinearMap) hh
    change c₀ = b₀
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun z : omega.compatibleCayleyBall j₀ ↦ z.val x)
      (E₁.symm.injective hcb)
  have hCB : C = B := funext he
  rw [hCB]
  exact hSmooth

end JainFirst.Native.Slice.Block.F3
