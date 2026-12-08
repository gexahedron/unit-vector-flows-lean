module

public import JainFirst.Analysis.CompactRangeDerivativeLp

/-! A literal local equality of maps preserves the measured derivative
on an open integration domain, without selecting a new derivative. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- Equal physical maps on an open neighbourhood of the integration
domain have identical derivatives there. -/
theorem memLp_fderiv_apply_of_eqOn_neighbourhood
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hK : ∀ z ∈ U, K ∈ 𝓝 z)
    {f g : ℝ × ℝ → E} (hEq : EqOn f g K)
    (v : ℝ × ℝ) {p : ℝ≥0∞}
    (hf : MemLp (fun z ↦ fderiv ℝ f z v) p (volume.restrict U)) :
    MemLp (fun z ↦ fderiv ℝ g z v) p (volume.restrict U) := by
  apply MemLp.ae_eq ?_ hf
  filter_upwards [ae_restrict_mem hU] with z hz
  have h : f =ᶠ[𝓝 z] g := by
    filter_upwards [hK z hz] with q hq
    exact hEq hq
  exact DFunLike.congr_fun h.fderiv_eq v

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.memLp_fderiv_apply_of_eqOn_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.memLp_fderiv_apply_of_eqOn_neighbourhood
