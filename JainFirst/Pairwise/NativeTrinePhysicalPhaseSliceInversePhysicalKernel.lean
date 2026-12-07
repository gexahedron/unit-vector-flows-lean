module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalPatch
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseKernelCut
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlopePath
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! No extra physical centre-kernel direction: retain the exact backward
cutoff maps and bound against the two isolated component lines and the
stationary isomorphism. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Y" => StripLp (E := Fibre) 4
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "eL" => I.left_alignment
local notation "eR" => I.right_alignment
local notation "Packet" => TrineGluingNonlinearTubeData
  L.component R.component ψ B eL eR I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius
local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube eL eR B
local notation "LocalPlanes" => trineHeightGluingLocalPlanes L R B
local notation "N" => trineHeightGluingLocalCoefficients L R ψ
local notation "Local" => fun j : Fin 3 ↦ stripJetOperator 0 (LocalPlanes j) 4 (N j)
local notation "shift" => fun ℓ : ℝ ↦ (![ℓ, 0, -ℓ] : Fin 3 → ℝ)

theorem exists_retainedPhaseInverse_threeLocalRights
    (hδ : 0 ≤ δ) (hL : L.directional_radius = δ) (hR : R.directional_radius = δ)
    (hM : (Local 1).IsInvertible) :
    ∃ Q : ∀ i : Fin 3, Y →L[ℝ] StripW1p 0 (LocalPlanes i) 4,
      ∀ i, (Local i).comp (Q i) = ContinuousLinearMap.id ℝ Y := by
  obtain ⟨_, Q₀, hQ₀⟩ := L.directional_inverse (-δ)
    (by simp only [abs_neg, abs_of_nonneg hδ, hL, le_refl])
  obtain ⟨_, Q₂, hQ₂⟩ := R.directional_inverse δ
    (by simp only [abs_of_nonneg hδ, hR, le_refl])
  have hEach (i : Fin 3) : ∃ Q : Y →L[ℝ] StripW1p 0 (LocalPlanes i) 4,
      (Local i).comp Q = ContinuousLinearMap.id ℝ Y := by
    fin_cases i
    · exact ⟨Q₀,hQ₀⟩
    · exact ⟨_,hM.self_comp_inverse⟩
    · exact ⟨Q₂,hQ₂⟩
  choose Q hQ using hEach
  exact ⟨Q,hQ⟩

private theorem retainedPhaseInverse_threeLocal_fredholm
    (hδ : 0 ≤ δ) (hL : L.directional_radius = δ) (hR : R.directional_radius = δ)
    (hM : (Local 1).IsInvertible) (i : Fin 3) : (Local i).IsFredholm := by
  fin_cases i
  · exact (L.directional_inverse (-δ)
      (by simp only [abs_neg, abs_of_nonneg hδ, hL, le_refl])).1
  · exact hM.isFredholm
  · exact (R.directional_inverse δ
      (by simp only [abs_of_nonneg hδ, hR, le_refl])).1

private theorem retainedPhaseInverse_threeLocal_finrank_sum
    (hδ : 0 ≤ δ) (hL : L.directional_radius = δ) (hR : R.directional_radius = δ)
    (hM : (Local 1).IsInvertible) :
    (∑ i, Module.finrank ℝ (Local i).ker) = 2 := by
  have h₀ : Module.finrank ℝ (Local 0).ker = 1 :=
    finrank_ker_originalComponent_directional L hδ hL (-δ) (by simp [abs_of_nonneg hδ])
  have h₂ : Module.finrank ℝ (Local 2).ker = 1 :=
    finrank_ker_originalComponent_directional R hδ hR δ (by simp [abs_of_nonneg hδ])
  have h₁ : Module.finrank ℝ (Local 1).ker = 0 := by
    have hKer : (Local 1).ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr hM.injective
    rw [hKer, finrank_bot]
  rw [Fin.sum_univ_three, h₀, h₁, h₂]

/-- All vectors in the actual whole centre kernel are controlled by the
three true local kernels. The upper bound and finite-dimensionality
refer to the original growing δ derivative, not to an alternate chart. -/
theorem finite_finrank_ker_retainedPhaseInverse_physical
    {ℓ K η : ℝ} (C : Packet ℓ) (W : RetainedPhaseInversePatches L R ψ B I C K η)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hL : L.directional_radius = δ) (hR : R.directional_radius = δ)
    (hM : (Local 1).IsInvertible)
    (Q : ∀ i : Fin 3, Y →L[ℝ] StripW1p 0 (LocalPlanes i) 4)
    (hQ : ∀ i, (Local i).comp (Q i) = ContinuousLinearMap.id ℝ Y)
    (hSmall : (∑ i, K * (‖Q i‖ * η)) ≤ 1 / 2) :
    let Dδ := stripJetOperator δ (Planes ℓ) 4 C.coefficient
    FiniteDimensional ℝ Dδ.ker ∧ Module.finrank ℝ Dδ.ker ≤ 2 := by
  classical
  let M := stripSmoothWeightSpliceSymbol C.coefficient δ
  let D₀ := stripJetOperator 0 (Planes ℓ) 4 M
  let Dδ := stripJetOperator δ (Planes ℓ) 4 C.coefficient
  let G := stripWeightGauge δ 0 (Planes ℓ) 4
  let T := stripWeightTargetGauge (V := Fibre) δ 4
  have hSum :
      (∑ i : Fin 3, ‖nativeFibrePatch 4 (shift ℓ i) (W.patch i)‖ * (‖Q i‖ * η)) ≤ 1 / 2 := by
    refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) hSmall
    exact mul_le_mul_of_nonneg_right
      ((norm_nativeFibrePatch_le 4 (shift ℓ i) (W.patch i)).trans (W.patch_bound i))
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (Q i)) hη)
  obtain ⟨F,hF⟩ := nativeKernel_cut_injective (LocalPlanes) (Planes ℓ) (shift ℓ)
    W.patch W.cut M N Q hQ W.partition (fun _ ↦ η) (fun _ ↦ hη) W.reverse hSum
  have hG := stripJetOperator_smoothWeightSplice_gauge (Planes ℓ) 4 C.coefficient δ C.coefficient_ds
  have hh (x : Dδ.ker) : G x.val ∈ D₀.ker := by
    have he := DFunLike.congr_fun hG x.val
    change D₀ (G x.val) = T (Dδ x.val) at he
    rw [show Dδ x.val = 0 from x.property, map_zero] at he
    exact he
  let F₀ : Dδ.ker →ₗ[ℝ] D₀.ker :=
    ((G.toLinearEquiv.toLinearMap).comp Dδ.ker.subtype).codRestrict D₀.ker hh
  have hF₀ : Injective F₀ := by
    intro x y he
    apply Subtype.ext
    apply G.injective
    exact congrArg Subtype.val he
  let F₁ : Dδ.ker →ₗ[ℝ] (∀ i : Fin 3, (Local i).ker) := F.comp F₀
  have hF₁ : Injective F₁ := hF.comp hF₀
  let : ∀ i, Module.Free ℝ (Local i).ker := fun i ↦ Module.Free.of_divisionRing ℝ (Local i).ker
  let : ∀ i, FiniteDimensional ℝ (Local i).ker :=
    fun i ↦ (retainedPhaseInverse_threeLocal_fredholm L R ψ B hδ hL hR hM i).finite_ker
  have hFin : FiniteDimensional ℝ Dδ.ker :=
    FiniteDimensional.of_injective (V₂ := ∀ i : Fin 3, (Local i).ker) F₁ hF₁
  refine ⟨hFin, (LinearMap.finrank_le_finrank_of_injective hF₁).trans_eq ?_⟩
  rw [Module.finrank_pi_fintype]
  exact retainedPhaseInverse_threeLocal_finrank_sum L R ψ B hδ hL hR hM

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
