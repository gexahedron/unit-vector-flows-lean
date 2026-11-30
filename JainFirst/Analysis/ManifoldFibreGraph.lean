module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A smooth spatial tube differentiates along a graph by adding the actual
base derivative and its vertical differential applied to the graph jet. -/

public noncomputable section

open scoped Manifold

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {A V E H M : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule for a graph evaluated through an actual spatial tube. -/
theorem mfderiv_fibreGraph_apply (tube : A × V → M) {ξ : A → V} {z : A}
    (hT : MDifferentiableAt 𝓘(ℝ, A × V) I tube (z, ξ z))
    (hξ : DifferentiableAt ℝ ξ z) (a : A) :
    (mfderiv 𝓘(ℝ, A) I (fun w ↦ tube (w, ξ w)) z a : E) =
      (mfderiv 𝓘(ℝ, A) I (fun w ↦ tube (w, ξ z)) z a : E) +
        (mfderiv 𝓘(ℝ, V) I (fun v ↦ tube (z, v)) (ξ z) (fderiv ℝ ξ z a) : E) := by
  let x := ξ z
  let D : A × V →L[ℝ] E := mfderiv 𝓘(ℝ, A × V) I tube (z, x)
  have harg : HasFDerivAt (fun w : A ↦ (w, ξ w))
      ((ContinuousLinearMap.id ℝ A).prod (fderiv ℝ ξ z)) z :=
    (hasFDerivAt_id z).prodMk hξ.hasFDerivAt
  have hbase : HasFDerivAt (fun w : A ↦ (w, x)) (ContinuousLinearMap.inl ℝ A V) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
  have hfibre : HasFDerivAt (fun q : V ↦ (z, q)) (ContinuousLinearMap.inr ℝ A V) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have ha : (mfderiv 𝓘(ℝ, A) I (fun w ↦ tube (w, ξ w)) z a : E) = D (a, fderiv ℝ ξ z a) := by
    have hd := mfderiv_comp z hT harg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, harg.fderiv] at hd
    exact DFunLike.congr_fun hd a
  have hb : (mfderiv 𝓘(ℝ, A) I (fun w ↦ tube (w, x)) z a : E) = D (a, 0) := by
    have hd := mfderiv_comp z hT hbase.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hbase.fderiv] at hd
    exact DFunLike.congr_fun hd a
  have hc (v : V) : (mfderiv 𝓘(ℝ, V) I (fun q ↦ tube (z, q)) x v : E) = D (0, v) := by
    have hd := mfderiv_comp x hT hfibre.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hfibre.fderiv] at hd
    exact DFunLike.congr_fun hd v
  rw [ha, hb, hc]
  calc
    D (a, fderiv ℝ ξ z a) = D ((a, 0) + (0, fderiv ℝ ξ z a)) := by simp
    _ = _ := map_add D _ _

end JainFirst.Analysis
