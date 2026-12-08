module

public import JainFirst.StripBubble2Native
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.StripDomain

/-! Body comparison in the actual real/complex closed-strip coordinates;
whole compactified convergence also implies these local value clauses. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Translate the true real closed-body convergence to the same complex
coordinate windows, without changing a time boundary. -/
theorem oneLevel_complex_values_of_real_body
    (u : ℕ → Strip D input output) (v : Strip D input output)
    (hBody : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v.map) atTop K) :
    TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip := by
  let e := Complex.equivRealProdCLM
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z _
  let B := complexStrip ∩ closedBall z 1
  have hc : IsCompact B := (isCompact_closedBall z 1).inter_left isClosed_complexStrip
  have hs : B ⊆ complexStrip := inter_subset_left
  have he : e '' B ⊆ closedStrip := by
    rintro _ ⟨x,hx,rfl⟩
    change x.im ∈ Icc (0 : ℝ) 1
    exact hs hx
  refine ⟨B,inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds _ one_pos)),?_⟩
  exact ((hBody (e '' B) (hc.image e.continuous) he).comp e).mono (subset_preimage_image e B)

/-- The actual compactified continuous-map norm bounds all evaluations,
hence all real closed body comparisons simultaneously. -/
theorem oneLevel_real_body_of_compactified_tendsto
    (u : ℕ → Strip D input output) (v : Strip D input output)
    (h : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map))
    (K : Set (ℝ × ℝ)) :
    TendstoUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v.map) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
  filter_upwards [Metric.tendsto_nhds.1 h η hη] with n hn z _
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (stripParameter z.1,chordParameter z.2)).trans_lt hn

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_complex_values_of_real_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_complex_values_of_real_body

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_real_body_of_compactified_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_real_body_of_compactified_tendsto
