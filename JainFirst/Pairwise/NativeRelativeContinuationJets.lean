module

public import JainFirst.Pairwise.NativeRelativeContinuationPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# All local Hamiltonian jets at the relative broken face

Every derivative of the actual Hamiltonian difference is the same vanishing
scalar times the corresponding derivative of the original perturbation.
The readout may be any coordinate map smooth near the compact set in question;
global smoothness of a chart extension is not assumed.  The Hilbert parameter
is fixed throughout the limit.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E H M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  (Q : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)

/-- Every local derivative is computed from the actual native subtraction
formula, with exactly the original Hamiltonian and parameter. -/
theorem relativeData_iteratedFDeriv_difference
    (F : ℝ → ContinuationData form) (c : Λ) (φ : X → R2 × M)
    {w : X} (hφ : ContMDiffAt 𝓘(ℝ, X) ((S).prod I) ∞ φ w)
    (n : ℕ) (T : ℝ) :
    iteratedFDeriv ℝ n
      (fun v ↦ (relativeData Q F T c).hamiltonian (φ v) -
        (F T).hamiltonian (φ v)) w =
      (-relativeScale T) •
        iteratedFDeriv ℝ n (fun v ↦ Q.perturbation c (φ v)) w := by
  have hf : ContDiffAt ℝ ∞ (fun v ↦ Q.perturbation c (φ v)) w :=
    ((Q.perturbation c).contMDiff.contMDiffAt.comp w hφ).contDiffAt
  have heq : (fun v ↦ (relativeData Q F T c).hamiltonian (φ v) -
        (F T).hamiltonian (φ v)) =
      (-relativeScale T) • (fun v ↦ Q.perturbation c (φ v)) := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hq : φ v with ⟨z, x⟩
    rw [relativeData_hamiltonian]
    ring
  rw [heq]
  exact iteratedFDeriv_const_smul_apply (hf.of_le (by simp))

/-- The actual local Hamiltonian difference tends to zero to every order. -/
theorem relativeData_iteratedFDeriv_difference_tendsto_zero
    (F : ℝ → ContinuationData form) (c : Λ) (φ : X → R2 × M)
    {w : X} (hφ : ContMDiffAt 𝓘(ℝ, X) ((S).prod I) ∞ φ w) (n : ℕ) :
    Tendsto (fun T : ℝ ↦ iteratedFDeriv ℝ n
      (fun v ↦ (relativeData Q F T c).hamiltonian (φ v) -
        (F T).hamiltonian (φ v)) w) atTop (𝓝 0) := by
  simp_rw [relativeData_iteratedFDeriv_difference Q F c φ hφ n]
  simpa only [neg_smul, neg_zero] using
    (tendsto_relativeScale_smul_zero
      (iteratedFDeriv ℝ n (fun v ↦ Q.perturbation c (φ v)) w)).neg

/-- All orders vanish uniformly on each compact coordinate set. Only local
smoothness of the supplied chart/readout at that set is required. -/
theorem relativeData_uniform_iteratedFDeriv_difference
    (F : ℝ → ContinuationData form) (c : Λ) (φ : X → R2 × M)
    {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContMDiffAt 𝓘(ℝ, X) ((S).prod I) ∞ φ w) (n : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      ‖iteratedFDeriv ℝ n
        (fun v ↦ (relativeData Q F T c).hamiltonian (φ v) -
          (F T).hamiltonian (φ v)) w‖ < ε := by
  have hc : ContinuousOn
      (fun w ↦ iteratedFDeriv ℝ n (fun v ↦ Q.perturbation c (φ v)) w) C := by
    intro w hw
    have hf : ContDiffAt ℝ ∞ (fun v ↦ Q.perturbation c (φ v)) w :=
      ((Q.perturbation c).contMDiff.contMDiffAt.comp w (hφ w hw)).contDiffAt
    exact (hf.differentiableAt_iteratedFDeriv (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc
  let Bplus : ℝ := max B 0 + 1
  have hBB : B ≤ Bplus := (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
  intro ε hε
  have ht : Tendsto (fun T : ℝ ↦ relativeScale T * Bplus) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_relativeScale_zero.mul_const Bplus
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with T hT
  intro w hw
  rw [relativeData_iteratedFDeriv_difference Q F c φ (hφ w hw) n T,
    norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (relativeScale_nonneg T)]
  exact (mul_le_mul_of_nonneg_left ((hB w hw).trans hBB)
    (relativeScale_nonneg T)).trans_lt hT

end JainFirst.Pairwise.NativeRelativeContinuation
