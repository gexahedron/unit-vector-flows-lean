module

public import JainFirst.Pairwise.NativeRelativeContinuationScale
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import Mathlib.Geometry.Manifold.Algebra.Structures
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Relative Hilbert perturbations of the same continuation homotopy

One original Hilbert family supplies the parameter directions.  Its original
parameter is multiplied by a smooth factor flat at the identity face and
decaying at the broken face.  The Hamiltonian convention is the native
subtraction convention.  The whole almost complex structure is unchanged.

This is a construction of data.  It supplies no regularity, compactification,
gluing, or count identity.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}

/-- Equality of the actual Hamiltonian and whole compatible structure
determines a native continuation datum; the remaining fields are proofs. -/
theorem continuationData_eq_of_coefficients
    {D D' : ContinuationData form}
    (hH : D.hamiltonian = D'.hamiltonian)
    (hJ : D.complexStructure = D'.complexStructure) : D = D' := by
  cases D
  cases D'
  cases hH
  cases hJ
  rfl

variable (Q : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)

/-- The original Hamiltonian family, with its same parameter scaled relatively. -/
def relativePerturbation (T : ℝ) (c : Λ) : ContinuationHamiltonian I M :=
  Q.perturbation (relativeScale T • c)

theorem relativePerturbation_apply (T : ℝ) (c : Λ) (q : R2 × M) :
    relativePerturbation Q T c q = relativeScale T * Q.perturbation c q :=
  Q.perturbation_smul (relativeScale T) c q

theorem relativePerturbation_zero (T : ℝ) (q : R2 × M) :
    relativePerturbation Q T 0 q = 0 := by
  simp only [relativePerturbation, smul_zero]
  exact Q.perturbation_zero q

theorem relativePerturbation_add (T : ℝ) (c d : Λ) (q : R2 × M) :
    relativePerturbation Q T (c + d) q =
      relativePerturbation Q T c q + relativePerturbation Q T d q := by
  simp only [relativePerturbation, smul_add, Q.perturbation_add]

theorem relativePerturbation_smul (T r : ℝ) (c : Λ) (q : R2 × M) :
    relativePerturbation Q T (r • c) q = r * relativePerturbation Q T c q := by
  rw [relativePerturbation_apply, relativePerturbation_apply, Q.perturbation_smul]
  ring

theorem relativePerturbation_tsupport_subset (T : ℝ) (c : Λ) :
    tsupport (relativePerturbation Q T c : R2 × M → ℝ) ⊆
      (Complex.equivRealProdCLM '' closure sourceCore) ×ˢ K_target :=
  Q.tsupport_perturbation_subset _

/-- At every positive finite neck, all original permitted Hamiltonians
are still present in the relative parameter range. -/
theorem relativePerturbation_range (T : ℝ) (hT : 0 < T) (b : Λ) :
    ∃ c : Λ, relativePerturbation Q T c = Q.perturbation b := by
  obtain ⟨c, hc⟩ := relativeScale_smul_surjective (X := Λ) hT b
  exact ⟨c, congrArg Q.perturbation hc⟩

/-- The selected homotopy is perturbed using the original native sign. -/
def relativeData (F : ℝ → ContinuationData form) (T : ℝ) (c : Λ) :
    ContinuationData form :=
  (F T).perturbHamiltonian (Q.perturbation c) (relativeScale T)

theorem relativeData_hamiltonian (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) (z : R2) (x : M) :
    (relativeData Q F T c).hamiltonian (z, x) =
      (F T).hamiltonian (z, x) - relativeScale T * Q.perturbation c (z, x) := rfl

theorem relativeData_complexStructure (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) :
    (relativeData Q F T c).complexStructure = (F T).complexStructure := rfl

/-- The finite identity face is fixed for every relative parameter. -/
theorem relativeData_eq_base_of_nonpos (F : ℝ → ContinuationData form)
    {T : ℝ} (hT : T ≤ 0) (c : Λ) :
    relativeData Q F T c = F T := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨z, x⟩
    rw [relativeData_hamiltonian, relativeScale_eq_zero_of_nonpos hT, zero_mul, sub_zero]
  · rfl

/-- Zero relative parameter retains the identical supplied baseline. -/
theorem relativeData_parameter_zero (F : ℝ → ContinuationData form) (T : ℝ) :
    relativeData Q F T 0 = F T := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨z, x⟩
    rw [relativeData_hamiltonian, Q.perturbation_zero, mul_zero, sub_zero]
  · rfl

/-- Scaling the parameter and scaling its Hamiltonian define the same datum. -/
theorem relativeData_eq_rescaled_parameter (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) :
    relativeData Q F T c =
      (F T).perturbHamiltonian (relativePerturbation Q T c) 1 := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨z, x⟩
    rw [relativeData_hamiltonian, ContinuationData.perturbHamiltonian_apply,
      relativePerturbation_apply, one_smul]
  · rfl

/-- Outside the same fixed source support, the original Hamiltonian is exact. -/
theorem relativeData_hamiltonian_of_outside (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) {z : R2}
    (hz : z ∉ Complex.equivRealProdCLM '' closure sourceCore) (x : M) :
    (relativeData Q F T c).hamiltonian (z, x) = (F T).hamiltonian (z, x) := by
  have h0 : Q.perturbation c (z, x) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz (Q.tsupport_perturbation_subset c h).1)
  rw [relativeData_hamiltonian, h0, mul_zero, sub_zero]

/-- Every exact autonomous collar outside the perturbation band is retained. -/
theorem relativeData_exactOnStripData (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) (P : StripData form) (B : Set ℝ)
    (hF : (F T).ExactOnStripData P B)
    (hB : ∀ s ∈ B, s ≤ 0 ∨ 1 ≤ s) :
    (relativeData Q F T c).ExactOnStripData P B where
  hamiltonian s hs t x := by
    have hz : (s, t) ∉ Complex.equivRealProdCLM '' closure sourceCore := by
      rw [real_closure_sourceCore_eq]
      intro h
      rcases hB s hs with hleft | hright
      · have := h.1.1
        linarith
      · have := h.1.2
        norm_num at this ⊢
        linarith
    rw [relativeData_hamiltonian_of_outside Q F T c hz x]
    exact hF.hamiltonian s hs t x
  complexStructure s hs t x := hF.complexStructure s hs t x

/-- Joint smoothness in neck, original Hilbert parameter, source and target. -/
theorem relativeData_jointSmooth_hamiltonian (F : ℝ → ContinuationData form)
    (hF : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ (F q.1.1).hamiltonian (q.1.2, q.2))) :
    ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦
        (relativeData Q F q.1.1.1 q.1.1.2).hamiltonian (q.1.2, q.2)) := by
  have hparam : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ, ℝ × Λ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦ q.1.1) :=
    contMDiff_fst.fst
  have hT : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦ q.1.1.1) :=
    contDiff_fst.contMDiff.comp hparam
  have hc : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ, Λ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦ q.1.1.2) :=
    contDiff_snd.contMDiff.comp hparam
  have hbase : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦
        (F q.1.1.1).hamiltonian (q.1.2, q.2)) :=
    hF.comp ((hT.prodMk contMDiff_fst.snd).prodMk contMDiff_snd)
  have hpert : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦ Q.perturbation q.1.1.2 (q.1.2, q.2)) :=
    Q.jointSmooth_perturbation.comp
      ((hc.prodMk contMDiff_fst.snd).prodMk contMDiff_snd)
  have hscale : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × M ↦ relativeScale q.1.1.1) :=
    contDiff_relativeScale.contMDiff.comp hT
  exact hbase.sub (hscale.mul hpert)

/-- This is the actual residual variation, with the original map unchanged. -/
theorem relativeData_residual (F : ℝ → ContinuationData form)
    (T : ℝ) (c : Λ) (u : C(ChordInterval × ChordInterval, M)) (z : R2) :
    continuationNativeResidual (relativeData Q F T c) u z =
      continuationNativeResidual (F T) u z +
        relativeScale T • continuationHamiltonianDirection (F T) u (Q.perturbation c) z :=
  continuationNativeResidual_perturbHamiltonian (F T) u (Q.perturbation c) z _

/-- A fixed central parameter leaves no additional Hamiltonian at infinite neck. -/
theorem relativeData_hamiltonian_difference_tendsto_zero
    (F : ℝ → ContinuationData form) (c : Λ) (z : R2) (x : M) :
    Tendsto (fun T : ℝ ↦
      (relativeData Q F T c).hamiltonian (z, x) - (F T).hamiltonian (z, x))
      atTop (𝓝 0) := by
  have h : (fun T : ℝ ↦
      (relativeData Q F T c).hamiltonian (z, x) - (F T).hamiltonian (z, x)) =
      fun T : ℝ ↦ -(relativeScale T * Q.perturbation c (z, x)) := by
    funext T
    rw [relativeData_hamiltonian]
    ring
  rw [h]
  simpa only [zero_mul, neg_zero] using
    (tendsto_relativeScale_zero.mul_const (Q.perturbation c (z, x))).neg

end JainFirst.Pairwise.NativeRelativeContinuation
