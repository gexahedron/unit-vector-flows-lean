module

public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange
import all JainFirst.Floer.Polygon

/-! Finite original polygon energy on each literal strip-like end. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}
  {Q : PolygonData d form} {labels : Fin (n + 1) → Set M}
  {ends : Fin (n + 1) → C(ChordInterval, M)}

/-- Pulling back the full perturbed two-form density along an actual end
preserves integrability in the literal real half-strip measure. -/
theorem Polygon.integrableOn_end_energyDensity (u : Polygon Q labels ends) (i : Fin (n + 1)) :
    let e := (Q.endChart i).toFun
    IntegrableOn (fun q : ℝ × ℝ ↦ form.eval₂ (u.toFun (e q))
      (Q.derivative u.toFun (e q) (fderiv ℝ e q (1, 0)))
      (Q.derivative u.toFun (e q) (fderiv ℝ e q (0, 1))))
      (interior (endHalfStrip (decide (i = 0)))) := by
  let e := (Q.endChart i).toFun
  let U := interior (endHalfStrip (decide (i = 0)))
  have he (q : ℝ × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ e q :=
    ((Q.endChart i).smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq)).differentiableAt (by simp)
  have hImage : e '' U ⊆ openDisc :=
    image_subset_iff.mpr (fun _ hq ↦ (Q.endChart i).mapsTo_interior _ hq)
  have h := integrableOn_stripConformal_pullback isOpen_interior he
    (Q.endChart i).conformal ((Q.endChart i).inj.mono interior_subset)
    (u.finiteEnergy.mono_set hImage)
  refine h.congr_fun (fun q hq ↦ ?_) isOpen_interior.measurableSet
  rw [(Q.endChart i).conformal q hq]
  exact (Q.energyDensity_conformalDirection u.toFun (e q) (fderiv ℝ e q (1, 0))).symm

end JainFirst.Floer
