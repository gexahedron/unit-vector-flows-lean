module

public import JainFirst.Pairwise.MixedStageCobordismRelativeAmbientContinuity
public import JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# The literal cobordism boundary plane in the actual coordinate frame

The actual analytic trace space is a pullback along the physical
centre frame. The forward differential of the genuine coordinate map
therefore gives the original embedded tangent, with no plane-change
hypothesis. Equality of the ambient matrices at the same endpoint also
gives equality of the full physical centre frame.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

local notation "Square" => ChordInterval × ChordInterval

section Matrix

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- At the same target point, equality of the actual ambient matrices is
equality of the original tangent frame. The quantitative fixed-end
certificate therefore controls the full compactified chord frame. -/
theorem mixedStageCobordismRelativeFrame_eq_of_matrix_eq
    (inc : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame inc u) {p q : Square} (hp : u p = u q)
    (hMatrix : F.matrix p = F.matrix q) (x : E) :
    (F.frame p x : E) = F.frame q x := by
  let L (a : M) : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) inc a
  apply inc.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u p)
  calc
    _ = F.matrix p x := (F.matrix_eq p x).symm
    _ = F.matrix q x := DFunLike.congr_fun hMatrix x
    _ = L (u q) (F.frame q x) := F.matrix_eq q x
    _ = _ := congrArg (fun a ↦ L a (F.frame q x)) hp.symm

end Matrix

section Tangent

variable {E H M F Y E' H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Push the true pulled-back boundary plane forward by the physical
frame and the actual coordinate differential. Its image is exactly the
complex-coordinate tangent of the original embedding. -/
theorem mixedStageCobordismRelativeFrame_map_actualTangent
    (emb : SmoothEmbedding J I ∞ N M) (chart : M ≃ₘ⟮I, 𝓘(ℝ, F)⟯ Y)
    {p : M} (x : N) (hx : emb x = p) (e : E ≃L[ℝ] TangentSpace I p) :
    (show Submodule ℝ F from
      ((mfderiv J I emb x).range.comap
        (show E →ₗ[ℝ] E from e.toLinearMap)).map
        (show E →ₗ[ℝ] F from
          (e.trans (chart.mfderivToContinuousLinearEquiv (by simp) p)).toLinearMap)) =
      (mfderiv J 𝓘(ℝ, F) (chart ∘ emb) x).range := by
  subst p
  let C := chart.mfderivToContinuousLinearEquiv (by simp) (emb x)
  let A : Submodule ℝ E := (mfderiv J I emb x).range
  let B : E →ₗ[ℝ] E := e.toLinearMap
  have he : (A.comap B).map B = A := by
    apply Submodule.ext
    intro w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      change e (e.symm w) ∈ A
      rwa [e.apply_symm_apply]
  change (A.comap B).map ((e.trans C).toLinearMap) =
    (mfderiv J 𝓘(ℝ, F) (chart ∘ emb) x).range
  have hcomp : (e.trans C).toLinearMap = C.toLinearMap.comp B := rfl
  rw [hcomp, Submodule.map_comp, he, mfderiv_comp _ (chart.mdifferentiable (by simp) _)
    (emb.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe chart (by simp)) v

end Tangent

end JainFirst.Pairwise
