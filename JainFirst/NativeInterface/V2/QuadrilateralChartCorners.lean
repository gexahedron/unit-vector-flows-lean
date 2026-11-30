module

public import JainFirst.NativeInterface.V2.QuadrilateralChartTransitions
import all JainFirst.NativeInterface.V2.QuadrilateralEndpoint
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.NormalizedDomainChart

/-! Compatibility of the positive chart transition at every finite corner. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

private theorem crossRatio_firstChart (p : SewingParameters 1 0) (hp : SewingPositive p) :
    quadrilateralCrossRatio (oneNodeSewingChart p) = scaleAt p :=
  recoverScale_normalizedOneNodeDomain hp

private theorem crossRatio_secondChart (p : SewingParameters 1 0) (hp : SewingPositive p) :
    quadrilateralCrossRatio (secondInputSewingChart p) = 1 - normalizedScale p := by
  change quadrilateralCrossRatio (reflectQuadrilateral (oneNodeSewingChart (reparam p))) = _
  rw [quadrilateralCrossRatio_reflect, crossRatio_firstChart _ (reparam_mem p hp).1,
    reparam_scale p hp]

private theorem crossRatio_tendsto_at_zero (s : Fin 2) (seq : ℕ → SewingParameters 1 0)
    (hp : ∀ k, SewingPositive (seq k)) (hz : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    Tendsto (fun k ↦ quadrilateralCrossRatio (quadrilateralEndpointChart s (seq k))) atTop
      (𝓝 (if s = 0 then 0 else 1)) := by
  fin_cases s
  · exact (scaleAt_tendsto_zero seq hz).congr fun k ↦ (crossRatio_firstChart (seq k) (hp k)).symm
  · have hs : Tendsto (fun k ↦ secondInputSewingDilation (seq k)) atTop (𝓝 0) := by
      have h := contDiff_secondInputSewingDilation.continuous.continuousAt.tendsto.comp hz
      simpa only [Function.comp_def, secondInputSewingDilation_zero oneNodeParameter_nodal] using h
    have hq : Tendsto (fun k ↦ normalizedScale (seq k)) atTop (𝓝 0) := by
      have h := hs.div ((tendsto_const_nhds (x := (1 : ℝ))).add hs) (by norm_num)
      change Tendsto (fun k ↦ normalizedScale (seq k)) atTop (𝓝 ((0 : ℝ) / (1 + 0))) at h
      rwa [zero_div] at h
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    rw [sub_zero] at h
    exact h.congr fun k ↦ (crossRatio_secondChart (seq k) (hp k)).symm

private theorem interiorChart_source_mem (p : SewingParameters 0 1) :
    p ∈ (normalizedInteriorChart 1).source := by
  rw [normalizedInteriorChart_source]
  exact fun i ↦ Fin.elim0 i

/-- If the same normalized domains converge in an endpoint chart and in the
global interior chart at finite parameters, the endpoint parameter is positive.
The genuine overlap then contains both parameters. -/
theorem quadrilateralInteriorTransition_at_finite_limits (s : Fin 2)
    {p : SewingParameters 1 0} {u : SewingParameters 0 1}
    (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters 1 0) (seq' : ℕ → SewingParameters 0 1)
    (heq : ∀ k, SewingPositive (seq k) ∧
      quadrilateralEndpointChart s (seq k) = normalizedInteriorChart 1 (seq' k))
    (hp' : Tendsto seq atTop (𝓝 p)) (hu' : Tendsto seq' atTop (𝓝 u)) :
    p ∈ (quadrilateralInteriorTransition s).source ∧
      u ∈ (quadrilateralInteriorTransition s).target ∧
      quadrilateralInteriorTransition s p = u := by
  let A := quadrilateralEndpointChart s
  let B := normalizedInteriorChart 1
  let E := quadrilateralInteriorTransition s
  have hB := ((B.continuousOn u (interiorChart_source_mem u)).continuousAt
    (B.open_source.mem_nhds (interiorChart_source_mem u))).tendsto.comp hu'
  have hpos : SewingPositive p := by
    by_contra h
    have hzero : parameter p = 0 :=
      le_antisymm (le_of_not_gt fun hp' ↦ h ((sewingPositive_iff_parameter p).mpr hp')) (hp 0)
    have hp₀ : p = oneNodeParameter 0 := by rw [← oneNodeParameter_parameter p, hzero]
    have hzero' : Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := hp₀ ▸ hp'
    have hE := crossRatio_tendsto_at_zero s seq (fun k ↦ (heq k).1) hzero'
    have hc : Continuous quadrilateralCrossRatio := continuous_recoverScale
    have hB' := (hc.continuousAt (x := B u)).tendsto.comp hB
    have hB'' : Tendsto (fun k ↦ quadrilateralCrossRatio (A (seq k))) atTop
        (𝓝 (quadrilateralCrossRatio (B u))) :=
      hB'.congr fun k ↦ congrArg quadrilateralCrossRatio (heq k).2.symm
    have ht := tendsto_nhds_unique hE hB''
    by_cases hs : s = 0
    · exact (quadrilateralCrossRatio_pos (B u)).ne' (by simpa only [ite_eq_left hs] using ht.symm)
    · exact (quadrilateralCrossRatio_lt_one (B u)).ne (by simpa only [ite_eq_right hs] using ht.symm)
  have hpA : p ∈ A.source := by
    change p ∈ (quadrilateralEndpointChart s).source
    rwa [quadrilateralEndpointChart_source]
  have hpE : p ∈ E.source := by
    change p ∈ (quadrilateralInteriorTransition s).source
    rwa [quadrilateralInteriorTransition_source]
  have hA := ((A.continuousOn p hpA).continuousAt (A.open_source.mem_nhds hpA)).tendsto.comp hp'
  have he : A p = B u := by
    apply Subtype.ext
    apply domain_ext
    have hAngleA := (continuous_normalized_angles.tendsto (A p)).comp hA
    have hAngleB := (continuous_normalized_angles.tendsto (B u)).comp hB
    exact tendsto_nhds_unique (hAngleA.congr fun k ↦ congrArg
      (fun d : NormalizedDomain 3 ↦ d.val.angle) (heq k).2) hAngleB
  have he' : E p = u := (quadrilateralInteriorTransition_apply_of_equal s hpos he).1
  exact ⟨hpE, he' ▸ E.map_source hpE, he'⟩

/-- The endpoint-to-interior transition satisfies the finite-corner
neighborhood, smoothness and homeomorphism clauses. -/
theorem quadrilateralInteriorTransition_corner (s : Fin 2)
    {p : SewingParameters 1 0} {u : SewingParameters 0 1}
    (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters 1 0) (seq' : ℕ → SewingParameters 0 1)
    (heq : ∀ k, SewingPositive (seq k) ∧
      quadrilateralEndpointChart s (seq k) = normalizedInteriorChart 1 (seq' k))
    (hp' : Tendsto seq atTop (𝓝 p)) (hu' : Tendsto seq' atTop (𝓝 u)) :
    let E := quadrilateralInteriorTransition s
    ∃ (U : Set (SewingParameters 1 0)) (V : Set (SewingParameters 0 1)),
      p ∈ U ∧ u ∈ V ∧
      U ⊆ {q | ∀ e, 0 ≤ q.1 e} ∧ V ⊆ {q | ∀ e, 0 ≤ q.1 e} ∧
      IsOpen {q : {q : SewingParameters 1 0 | ∀ e, 0 ≤ q.1 e} | q.val ∈ U} ∧
      IsOpen {q : {q : SewingParameters 0 1 | ∀ e, 0 ≤ q.1 e} | q.val ∈ V} ∧
      ContDiffOn ℝ ∞ E U ∧ ContDiffOn ℝ ∞ E.symm V ∧ E p = u ∧
      ∃ e : U ≃ₜ V, (∀ q, (e q).val = E q.val) ∧
        (∀ q, (e.symm q).val = E.symm q.val) := by
  let E := quadrilateralInteriorTransition s
  obtain ⟨hpE, huE, hEu⟩ := quadrilateralInteriorTransition_at_finite_limits s hp seq seq' heq hp' hu'
  refine ⟨E.source, E.target, hpE, huE, ?_, fun _ _ i ↦ Fin.elim0 i,
    E.open_source.preimage continuous_subtype_val, E.open_target.preimage continuous_subtype_val,
    quadrilateralInteriorTransition_contDiffOn s, quadrilateralInteriorTransition_symm_contDiffOn s,
    hEu, E.toHomeomorphSourceTarget, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro q hq i
  change q ∈ (quadrilateralInteriorTransition s).source at hq
  rw [quadrilateralInteriorTransition_source] at hq
  exact (hq i).le

end JainFirst.NativeInterface.V2
