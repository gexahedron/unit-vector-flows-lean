module

public import JainFirst.StripBubbleEnergy
public import JainFirst.StripCompactnessFreezing

/-!
# Native strip structures at a bubble scale

CMP2's coefficient-freezing theorem applies to the actual native time-family
chart. Joint smoothness is discharged by the native chart API. At either
boundary label the limiting chart field is the prescribed fixed structure as
soon as the boundary slice equals that structure. No collar equality is needed.
These statements concern coefficients, not the existence of a rescaled map.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- A shrinking strip rescaling freezes every derivative of the native chart
structure at the attaching time, jointly in the rescaled source and target. -/
theorem tendstoContDiffAt_native_structure_rescaling (D : Floer.StripData form)
    {t ε : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (hε : Tendsto ε atTop (𝓝 0)) (x : M) (k : ℕ) (p : ℂ × E)
    (hp : p.2 ∈ (extChartAt I x).target) :
    TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦
      D.complexStructure.inChart (0, x) (t n + ε n * q.1.im, q.2))
      (fun q : ℂ × E ↦ (D.complexStructure.freezeSmooth t₀).inChart x q.2) atTop p := by
  have heq (y : E) : D.complexStructure.inChart (0, x) (t₀, y) =
      (D.complexStructure.freezeSmooth t₀).inChart x y :=
    congrFun (native_structure_inChart_eq_frozen D x t₀) y
  simpa only [heq] using tendstoContDiffAt_time_rescaling
    (isOpen_univ.prod (isOpen_extChartAt_target x))
    (contDiffOn_native_structure_inChart D x) ht hε k p ⟨mem_univ _, hp⟩

/-- At a boundary slice equal to `J₀`, the bubble-scale native structure tends
to `J₀` in every derivative. This applies to either of the two boundary times. -/
theorem tendstoContDiffAt_native_boundary_structure_rescaling
    (D : Floer.StripData form) {J₀ : SmoothAlmostComplexStructure I M} {b : ℝ}
    (hfixed : D.complexStructure.freezeSmooth b = J₀)
    {t ε : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 b)) (hε : Tendsto ε atTop (𝓝 0))
    (x : M) (k : ℕ) (p : ℂ × E) (hp : p.2 ∈ (extChartAt I x).target) :
    TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦
      D.complexStructure.inChart (0, x) (t n + ε n * q.1.im, q.2))
      (fun q : ℂ × E ↦ J₀.inChart x q.2) atTop p := by
  simpa only [hfixed] using
    tendstoContDiffAt_native_structure_rescaling D ht hε x k p hp

end JainFirst.StripCompactness
