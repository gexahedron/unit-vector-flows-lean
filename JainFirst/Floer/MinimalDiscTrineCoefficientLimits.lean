module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.Floer.MinimalDiscFixedChartCoefficientLimit
public import JainFirst.Floer.MinimalDiscSupportedCoefficientCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Floer.DiscAnalysis
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation

/-!
# Physical trine coefficients are realized by small supported parameters

For any genuinely converging family of ambient structures, one fixed radius
cutoff produces small Banach parameters containing the exact physical spatial
coefficient on the whole requested smaller ball. These parameters need not
come from any continuously parametrized path of ambient complex structures.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti TopologicalSpace Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "L" => V →L[ℝ] V

/-- The actual supported coordinate coefficient Banach space on a compact
window in the trine model. -/
abbrev TrineCoefficient (K : Compacts V) := SupportedC1Field V L K

/-- The standard structure plus a genuine supported coordinate field. Only
the coefficients near the actual physical curve will be used. -/
@[expose] def trineSupportedStructure {K : Compacts V} (p : TrineCoefficient K × V) : L :=
  standardComplexEndomorphism + p.1 p.2

/-- The actual supported coordinate family is jointly C¹. -/
theorem contDiff_trineSupportedStructure (K : Compacts V) :
    ContDiff ℝ 1 (trineSupportedStructure (K := K)) :=
  contDiff_const.add contDiff_supportedC1Evaluation

@[simp] theorem trineSupportedStructure_zero (K : Compacts V) (x : V) :
    trineSupportedStructure ((0 : TrineCoefficient K), x) = standardComplexEndomorphism := by
  simp [trineSupportedStructure, NormedContDiffMapSupportedIn.coe_zero]

/-- The actual fixed physical structure is a smooth coordinate field on the
whole affine target. The target is all of the coordinate space in this chart. -/
theorem contDiff_trineRotatedChartPushforward (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (i : Fin 3) (g : TriangleRotationGroup) :
    ContDiff ℝ ∞ (J.chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph) := by
  rw [← contDiffOn_univ, ← trineRotatedAffineChart_target i g]
  exact J.contDiffOn_chartPushforward (trineRotatedAffineChart i g).contMDiffOn
    (trineRotatedAffineChart i g).symm.contMDiffOn

/-- Uniform compact spatial convergence of the actual almost complex fields
supplies small supported C¹ parameters which agree with those fields on an
entire fixed open ball. This does not assume or construct an ambient path. -/
theorem exists_trineSupportedCoefficientSequence
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hconv : StructuresConverge J triangleProductStructure)
    (i : Fin 3) (g : TriangleRotationGroup) {r : ℝ} (hr : 0 < r) :
    ∃ (K : Compacts V) (b : ℕ → TrineCoefficient K), Tendsto b atTop (𝓝 0) ∧
      ∀ n x, x ∈ ball (0 : V) r →
        trineSupportedStructure (b n, x) =
          (J n).chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph x := by
  let ψ := trineRotatedAffineChart i g
  let χ : ContDiffBump (0 : V) := ⟨r, r+1, hr, by linarith⟩
  let K : Compacts V := ⟨closedBall 0 (r+1), isCompact_closedBall _ _⟩
  let C (n : ℕ) := (J n).chartPushforward ψ.toOpenPartialHomeomorph
  let C₀ := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
  let A (n : ℕ) := C n - C₀
  have hC (n : ℕ) : ContDiff ℝ 1 (C n) := (contDiff_trineRotatedChartPushforward (J n) i g).of_le (by simp)
  have hC₀ : ContDiff ℝ 1 C₀ := (contDiff_trineRotatedChartPushforward triangleProductStructure i g).of_le (by simp)
  have hA (n : ℕ) : ContDiff ℝ 1 (A n) := (hC n).sub hC₀
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hχK : support χ ⊆ K := by
    change support χ ⊆ closedBall (0 : V) (r+1)
    rw [χ.support_eq]
    exact ball_subset_closedBall
  let b (n : ℕ) : TrineCoefficient K := supportedC1Cutoff χ hχ hχK (A n) (hA n)
  have hKU : (K : Set V) ⊆ ψ.target := by rw [trineRotatedAffineChart_target]; exact subset_univ _
  have hj (k : ℕ) := hconv.tendstoUniformlyOn_fixed_chartPushforward_jets k ψ K.isCompact hKU
  have hval : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖A n x‖ ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hj 0) ε hε] with n hn x hx
    have hh := hn x hx
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ, dist_iteratedFDerivWithin_zero] at hh
    simpa only [A, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, zero_sub, norm_neg, norm_sub_rev] using hh.le
  have hder : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖fderiv ℝ (A n) x‖ ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hj 1) ε hε] with n hn x hx
    have hh := hn x hx
    change dist (iteratedFDeriv ℝ 1 C₀ x) (iteratedFDeriv ℝ 1 (C n) x) < ε at hh
    rw [← norm_iteratedFDeriv_one (A n)]
    change ‖iteratedFDeriv ℝ 1 (C n - C₀) x‖ ≤ ε
    rw [iteratedFDeriv_sub_apply (hC n).contDiffAt hC₀.contDiffAt, norm_sub_rev, ← dist_eq_norm]
    exact hh.le
  refine ⟨K, b, tendsto_supportedC1Cutoff_zero_of_bounds χ hχ hχK A hA hval hder, ?_⟩
  intro n x hx
  have hχx : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  rw [trineSupportedStructure, supportedC1Cutoff_apply, hχx, one_smul]
  change standardComplexEndomorphism + (C n x - C₀ x) = C n x
  rw [show C₀ x = standardComplexEndomorphism from trineRotatedAffineChart_productCoefficient i g x]
  abel

end JainFirst.PaperFaithful.Pearl2
