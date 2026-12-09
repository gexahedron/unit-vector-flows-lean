module

public import JainFirst.NativeInterface.PolygonValueTubeWeightedFrame
public import JainFirst.NativeInterface.PolygonInteriorAE
public import JainFirst.Floer.PolygonHamiltonianDirection

/-! The reference native solution is a literal zero of the same completed section. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞}

theorem polygonLp_eq_zero_of_weightedResidualAlong_ae (Q : Perturbation (form := form) d)
    (u : ℂ → M) (hu : PerturbedCR Q u) (a : ℂ → ℂ)
    (frame : ∀ w, TangentSpace I (u w) →L[ℝ] E)
    (L : PolygonLp (V := E) S p)
    (hL : L =ᵐ[S.measure] fun w ↦ frame w (Q.residualAlong u w (a w))) : L = 0 := by
  apply Lp.ext
  filter_upwards [hL,ae_mem_polygonOpenDisc S,Lp.coeFn_zero E p S.measure] with w hw hwOpen h₀
  have he : Q.residualAlong u w (a w) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange,PolygonData.residualAlong_one,sub_eq_zero.mpr (hu w hwOpen),map_zero]
  rw [hw,he,map_zero]
  exact h₀.symm

end JainFirst.NativeInterface
