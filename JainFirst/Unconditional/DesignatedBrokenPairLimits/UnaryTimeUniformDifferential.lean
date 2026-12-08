module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.EquationZeroSourceJet
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.Data

/-! Recover the two original differential coefficients of the unary
coordinate from the actual scalar equation, without choosing a new gauge. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A fixed nonzero autonomous value allows reading literal transverse
time differentials on any genuine compact unary window. -/
theorem unary_pulledTime_differential_uniform
    (A : StripData form) (dseq : ℕ → PolygonDomain 1) (d : PolygonDomain 1)
    {r : ℕ → SphereAutomorphism} {K locus : Set ℂ}
    (h : EquationConverges (fun m ↦ NativeInterface.oneForm (polygonData A (dseq m)))
      (fun m q x ↦ ((polygonData A (dseq m)).complexStructure q).toEndomorphism x)
      (NativeInterface.oneForm (polygonData A d))
      (fun q x ↦ ((polygonData A d).complexStructure q).toEndomorphism x) r locus)
    (hK : IsCompact K) (hL : K ⊆ locus)
    (hMap : ∀ᶠ m in atTop,∀ q ∈ K,
      r m (q : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface)
    (x : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x) = c)
    {v : ℂ} (hv : v ∈ ({1,Complex.I} : Set ℂ)) :
    TendstoUniformlyOn (fun m q ↦ fderiv ℝ (unaryTime (dseq m) ∘ affineRead (r m)) q v)
      (fun q ↦ fderiv ℝ (unaryTime d) q v) atTop K := by
  let inv : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have he := inv.uniformContinuous.comp_tendstoUniformlyOn
    (native_equation_zero_source_coefficient h hK hL x hv)
  refine (he.congr (hMap.mono fun m hm q hq ↦ ?_)).congr_right fun q _ ↦ ?_
  · have hd := (native_pulledTime_regular (hm q hq)).2.2 v
    simp only [Function.comp_apply,NativeInterface.oneForm,polygonData_oneForm,hH,hd,inv,
      smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    field_simp [hc]
  · simp only [Function.comp_apply,NativeInterface.oneForm,polygonData_oneForm,hH,inv,
      smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    field_simp [hc]

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_pulledTime_differential_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_pulledTime_differential_uniform
