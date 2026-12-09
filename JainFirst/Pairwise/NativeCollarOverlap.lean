module

public import JainFirst.Pairwise.NativeFlattenedEdgeCollar

@[expose] public section

noncomputable section

open Set TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The original rounded trace in actual complex coordinates, on either collar
`(r, σ √(1-r²))` of the circle parameter. -/
def roundedComplexTraceCollar (R σ : ℝ) (ν : ℂ) (r τ : ℝ) : ℂ × ℂ :=
  ((r : ℂ) * ν * ((scaled R τ : ℂ) - Complex.I * (τ : ℂ)),
   ((σ * radialRoot r : ℝ) : ℂ) * ν * ((scaled R τ : ℂ) - Complex.I * (τ : ℂ)))

/-- The cotangent graph and the actual rounded complex trace agree pointwise,
using the already proved actual inverse coordinates. -/
theorem graphAreaChart_concreteEdgeGraph {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (z : TraceBase) (hz : |z.1| < R / 4) :
    graphAreaChart (scaled R) σ ν (concreteEdgeGraph R σ z) =
      roundedComplexTraceCollar R σ ν (graphR (scaled R) σ z) (graphTau (scaled R) σ z) := by
  have hq := graph_reconstruct_q (by positivity : 0 < R / 2) (scaled_lower hR) σ z
  have ht := graph_reconstruct_t (by positivity : 0 < R / 2) (scaled_lower hR)
    (contDiff_scaled R).continuous σ hσ z (by linarith)
  apply Prod.ext
  · simp only [graphAreaChart, concreteEdgeGraph, edgeExactGraph, add_apply, smul_apply]
    change ν * ((z.1 : ℂ) + Complex.I *
      ((graphP (scaled R) σ z * 1 + graphEta (scaled R) σ z * 0 : ℝ) : ℂ)) = _
    simp only [mul_one, mul_zero, add_zero]
    rw [← hq]
    simp only [roundedComplexTraceCollar, graphP]
    push_cast
    ring
  · simp only [graphAreaChart, concreteEdgeGraph, edgeExactGraph, add_apply, smul_apply]
    change ν * (((σ * scaled R z.2 +
      (graphP (scaled R) σ z * 0 + graphEta (scaled R) σ z * 1) : ℝ) : ℂ) -
      Complex.I * (z.2 : ℂ)) = _
    simp only [mul_zero, mul_one, zero_add, graphEta, roundedComplexTraceCollar]
    have he : σ * scaled R z.2 +
        (σ * radialRoot (graphR (scaled R) σ z) * scaled R (graphTau (scaled R) σ z) -
          σ * scaled R z.2) =
        σ * radialRoot (graphR (scaled R) σ z) * scaled R (graphTau (scaled R) σ z) := by ring
    rw [he]
    conv_lhs => arg 2; arg 2; rw [← ht]
    push_cast
    ring

/-- The time-zero ambient collar is exactly the original rounded trace. -/
theorem nativeFlattenedCollar_at_start {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (z : graphCollarDomain R) :
    nativeFlattenedCollar R σ 0 ν z =
      roundedComplexTraceCollar R σ ν (graphR (scaled R) σ z) (graphTau (scaled R) σ z) := by
  change graphAreaChart (scaled R) σ ν (concreteFlattenedGraph R σ (R / 8) 0 z) = _
  rw [concreteFlattenedGraph_at_start hR σ hσ (R / 8) z z.property]
  exact graphAreaChart_concreteEdgeGraph hR σ hσ ν z z.property

/-- Exact agreement with the actual original trace on the whole open overlap. -/
theorem nativeFlattenedCollar_rounded_overlap {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (v : ℝ) (ν : ℂ) (z : graphCollarDomain R)
    (hz : R / 8 < |(z : TraceBase).1|) :
    nativeFlattenedCollar R σ v ν z =
      roundedComplexTraceCollar R σ ν (graphR (scaled R) σ z) (graphTau (scaled R) σ z) :=
  (nativeFlattenedCollar_overlap hR σ hσ v ν z hz).trans
    (graphAreaChart_concreteEdgeGraph hR σ hσ ν z z.property)

/-- Joint smoothness of the actual ambient deformation, with its native product
source and target manifold structures. -/
theorem contMDiff_nativeFlattenedCollar_family {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TraceBase))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × graphCollarDomain R => nativeFlattenedCollar R σ p.1 ν p.2) := by
  intro p
  have hg := contDiffAt_concreteFlattenedGraph_family hR σ (R / 8) p.1 p.2 p.2.property
  have hf := (contDiff_graphAreaChart (contDiff_scaled R) σ ν).contDiffAt.comp (p.1, (p.2 : TraceBase)) hg
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TraceBase))
      𝓘(ℝ, ℝ × TraceBase) ∞
      (fun p : ℝ × graphCollarDomain R => (p.1, (p.2 : TraceBase))) p := by
    apply (contMDiffAt_prod_module_iff _).mpr
    exact ⟨contMDiffAt_fst, contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_snd⟩
  exact (hf.fst.contMDiffAt.comp p hc).prodMk (hf.snd.contMDiffAt.comp p hc)

end JainFirst.Pairwise.GraphTrace
