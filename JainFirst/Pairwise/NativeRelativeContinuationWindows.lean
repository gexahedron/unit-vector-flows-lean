module

public import JainFirst.Pairwise.NativeRelativeContinuationPerturbation
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
import Mathlib.Tactic.Linarith

/-!
# Literal selected windows and vanishing central perturbation

Relative perturbations use the original fixed source core.  Thus they vanish
identically on both translated bounded windows past one explicit neck.  On
each compact unshifted window their Hamiltonian tends uniformly to the given
baseline Hamiltonian, with the original relative parameter fixed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  (Q : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)

/-- Both actual coefficients are retained at every point outside the source core. -/
theorem relativeData_agreesAt_base (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) (z : R2)
    (hz : z ∉ Complex.equivRealProdCLM '' closure sourceCore) :
    AgreesAt (relativeData Q F T c) (F T) z z :=
  ⟨relativeData_hamiltonian_of_outside Q F T c hz, fun _ ↦ rfl⟩

/-- A common explicit neck removes the central perturbation from the whole
entering translated window, uniformly in its target and transverse time. -/
theorem relativeData_agreesAt_left_window (F : ℝ → ContinuationData form)
    (c : Λ) (C : ℝ) {T s : ℝ} (hT : max 1 (C + 1) ≤ T)
    (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (relativeData Q F T c) (F T) (s - T, t) (s - T, t) := by
  apply relativeData_agreesAt_base
  rw [real_closure_sourceCore_eq]
  intro hz
  have hTC : C + 1 ≤ T := (le_max_right _ _).trans hT
  have hzlo := hz.1.1
  linarith [hs.2]

/-- The same explicit neck removes it from the entire leaving window. -/
theorem relativeData_agreesAt_right_window (F : ℝ → ContinuationData form)
    (c : Λ) (C : ℝ) {T s : ℝ} (hT : max 1 (C + 1) ≤ T)
    (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (relativeData Q F T c) (F T) (s + T, t) (s + T, t) := by
  apply relativeData_agreesAt_base
  rw [real_closure_sourceCore_eq]
  intro hz
  have hTC : C + 1 ≤ T := (le_max_right _ _).trans hT
  have hzhi := hz.1.2
  linarith [hs.1]

/-- A fixed central point has the same autonomous limiting Hamiltonian
whenever the supplied baseline eventually has that original value. -/
theorem relativeData_central_hamiltonian_limit
    (F : ℝ → ContinuationData form) (c : Λ) (z : R2) (x : M) (Hlimit : ℝ)
    (hF : ∀ᶠ T : ℝ in atTop, (F T).hamiltonian (z, x) = Hlimit) :
    Tendsto (fun T : ℝ ↦ (relativeData Q F T c).hamiltonian (z, x))
      atTop (𝓝 Hlimit) := by
  have hb : Tendsto (fun T : ℝ ↦ (F T).hamiltonian (z, x)) atTop (𝓝 Hlimit) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hF] with T hT
    exact hT.symm
  have hd := tendsto_relativeScale_zero.mul_const (Q.perturbation c (z, x))
  simpa only [relativeData_hamiltonian, zero_mul, sub_zero] using hb.sub hd

/-- Uniform local disappearance of the actual Hamiltonian difference on
every compact source/target set. The same fixed Hilbert parameter is used. -/
theorem relativeData_uniform_hamiltonian_difference
    (F : ℝ → ContinuationData form) (c : Λ)
    {C : Set (R2 × M)} (hC : IsCompact C) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ q ∈ C,
      |(relativeData Q F T c).hamiltonian q - (F T).hamiltonian q| < ε := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (Q.perturbation c).contMDiff.continuous.continuousOn
  let Bplus : ℝ := max B 0 + 1
  have hBB : B ≤ Bplus := (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
  intro ε hε
  have ht : Tendsto (fun T : ℝ ↦ relativeScale T * Bplus) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_relativeScale_zero.mul_const Bplus
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with T hT
  intro q hq
  have hqB : |Q.perturbation c q| ≤ Bplus := by
    rw [← Real.norm_eq_abs]
    exact (hB q hq).trans hBB
  have heq : (relativeData Q F T c).hamiltonian q - (F T).hamiltonian q =
      -(relativeScale T * Q.perturbation c q) := by
    rcases q with ⟨z, x⟩
    rw [relativeData_hamiltonian]
    ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (relativeScale_nonneg T)]
  exact (mul_le_mul_of_nonneg_left hqB (relativeScale_nonneg T)).trans_lt hT

end JainFirst.Pairwise.NativeRelativeContinuation
