module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.AutonomousGaugeClosed
import all JainFirst.NativeInterface.V2.Boundary

/-! Read literal equation coefficients on one compact arc at a fixed
physical target value, with no reference to an alternate gauge. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Zeroth equation jets give uniform convergence of a literal
Hamiltonian coefficient on a fixed compact window and at fixed x. -/
theorem native_equation_zero_source_coefficient
    {src : ℕ → ℂ → ℂ → M → ℝ}
    {srcJ : ℕ → ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {tgt : ℂ → ℂ → M → ℝ}
    {tgtJ : ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {r : ℕ → SphereAutomorphism} {locus K : Set ℂ}
    (h : EquationConverges src srcJ tgt tgtJ r locus)
    (hK : IsCompact K) (hL : K ⊆ locus) (x : M)
    {v : ℂ} (hv : v ∈ ({1,Complex.I} : Set ℂ)) :
    TendstoUniformlyOn (fun n q ↦ src n (affineRead (r n) q)
      (fderiv ℝ (affineRead (r n)) q v) x) (fun q ↦ tgt q v x) atTop K := by
  let χ := extChartAt I x
  let j (q : ℂ) : ℂ × E := (q,χ x)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hx := mem_extChartAt_source (I := I) x
  have hread : χ.symm (χ x) = x := χ.left_inv hx
  have hS : j '' K ⊆ locus ×ˢ χ.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨hL hq,χ.map_source hx⟩
  have h' := (h x (j '' K) (hK.image hj) hS 0).1 v hv
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h' ε hε] with n hn q hq
  have hq' := hn (j q) (mem_image_of_mem j hq)
  change dist
    (iteratedFDerivWithin ℝ 0 (fun p : ℂ × E ↦ tgt p.1 v (χ.symm p.2))
      (locus ×ˢ χ.target) (j q))
    (iteratedFDerivWithin ℝ 0 (fun p : ℂ × E ↦ src n (affineRead (r n) p.1)
      (fderiv ℝ (affineRead (r n)) p.1 v) (χ.symm p.2))
      (locus ×ˢ χ.target) (j q)) < ε at hq'
  simp only [dist_iteratedFDerivWithin_zero,j,hread] at hq'
  exact hq'

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_equation_zero_source_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_equation_zero_source_coefficient
