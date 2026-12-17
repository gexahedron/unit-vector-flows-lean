module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! The exact product tangent-frame operation used by native disc tubes. -/

public noncomputable section

open Manifold
open scoped Manifold

namespace JainFirst.NativeInterface.V2

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- The product reads the two physical tangent vectors without mixing their slots. -/
def roundDiscProductTangentFrame {x : M} {y : N}
    (a : TangentSpace I x ≃L[ℝ] E) (b : TangentSpace J y ≃L[ℝ] F) :
    TangentSpace (I.prod J) (x, y) ≃L[ℝ] (E × F) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)).trans (a.prodCongr b)

@[simp] theorem roundDiscProductTangentFrame_apply {x : M} {y : N}
    (a : TangentSpace I x ≃L[ℝ] E) (b : TangentSpace J y ≃L[ℝ] F)
    (w : TangentSpace (I.prod J) (x, y)) :
    roundDiscProductTangentFrame a b w = (a w.1, b w.2) := by
  change (a.prodCongr b) (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y) w) = _
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rfl

@[simp] theorem roundDiscProductTangentFrame_symm_apply {x : M} {y : N}
    (a : TangentSpace I x ≃L[ℝ] E) (b : TangentSpace J y ≃L[ℝ] F) (w : E × F) :
    (roundDiscProductTangentFrame a b).symm w = (a.symm w.1, b.symm w.2) := by
  change (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)).symm ((a.prodCongr b).symm w) = _
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
  rfl

end JainFirst.NativeInterface.V2
