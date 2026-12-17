module

public import JainFirst.Native.StripAnalysis.StripBlockEndEigenvalueGap
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator

/-! Block projection of the actual asymptotic operator. The integrated
estimate only needs equality on the open interval; no two-sided derivative
at the endpoints is silently imposed on a closed-interval test path. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff
open TauCeti.Floer JainFirst.NativeInterface.V2

namespace JainFirst.Native.StripAnalysis

set_option autoImplicit false

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A fixed continuous linear projection commutes with the literal
first-order end operator when it intertwines both coefficient maps. -/
theorem asymptoticOperator_block_apply (R : W →L[ℝ] Z)
    (J : ℝ → AlmostComplexStructure W) (K : ℝ → AlmostComplexStructure Z)
    (S : ℝ → W →L[ℝ] W) (T : ℝ → Z →L[ℝ] Z)
    (v : ℝ → W) (t : ℝ) (hv : DifferentiableAt ℝ v t)
    (hJ : ∀ w, R (J t w) = K t (R w))
    (hS : ∀ w, R (S t w) = T t (R w)) :
    R (asymptoticOperator J S v t) = asymptoticOperator K T (R ∘ v) t := by
  have hd : deriv (R ∘ v) t = R (deriv v t) :=
    (R.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt).deriv
  rw [asymptoticOperator_def, asymptoticOperator_def, hJ, map_sub, hS, hd]
  rfl

variable {ι : Type} [Fintype ι]
  {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {A : (ℝ → W) → ℝ → W} {L U : Submodule ℝ W}
  (P : ∀ i, W →L[ℝ] V i) (B : ∀ i, (ℝ → V i) → ℝ → V i)
  (Lᵢ Uᵢ : ∀ i, Submodule ℝ (V i)) (g : ι → ℝ)
  (hGap : ∀ i, SpectralGapRealization (B i) (Lᵢ i) (Uᵢ i) (g i))
  (hL : ∀ i, MapsTo (P i) L (Lᵢ i)) (hU : ∀ i, MapsTo (P i) U (Uᵢ i))
  (hSplit : ∀ i (v : ℝ → W), ContDiffOn ℝ 1 v (Icc 0 1) → v 0 ∈ L → v 1 ∈ U →
    ∀ t ∈ Ioo (0 : ℝ) 1, P i (A v t) = B i (P i ∘ v) t)

include hGap hL hU hSplit
/-- The gap in the integrated sum of the squared block norms follows
from the actual equation on the open strip end, with both boundary
planes still applied to the original path. -/
theorem sum_block_end_norm_sq_le_of_Ioo {gap : ℝ} (hgap : 0 ≤ gap)
    (hmin : ∀ i, gap ≤ g i) (v : ℝ → W) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hvL : v 0 ∈ L) (hvU : v 1 ∈ U) :
    gap ^ 2 * (∑ i, ∫ t in Icc (0 : ℝ) 1, ‖P i (v t)‖ ^ 2) ≤
      ∑ i, ∫ t in Icc (0 : ℝ) 1, ‖P i (A v t)‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : ContDiffOn ℝ 1 (P i ∘ v) (Icc 0 1) :=
    (P i).contDiff.comp_contDiffOn hv
  have hc := (hGap i).2 (P i ∘ v) hi (hL i hvL) (hU i hvU)
  have he : (∫ t in Icc (0 : ℝ) 1, ‖B i (P i ∘ v) t‖ ^ 2) =
      ∫ t in Icc (0 : ℝ) 1, ‖P i (A v t)‖ ^ 2 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hSplit i v hv hvL hvU t ht]
  rw [he] at hc
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hc
  · exact pow_le_pow_left₀ hgap (hmin i) 2
  · exact setIntegral_nonneg measurableSet_Icc fun t _ ↦ sq_nonneg ‖P i (v t)‖

end JainFirst.Native.StripAnalysis

/-- info: 'JainFirst.Native.StripAnalysis.asymptoticOperator_block_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.asymptoticOperator_block_apply

/-- info: 'JainFirst.Native.StripAnalysis.sum_block_end_norm_sq_le_of_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.sum_block_end_norm_sq_le_of_Ioo
