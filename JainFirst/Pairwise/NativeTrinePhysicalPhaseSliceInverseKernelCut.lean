module

public import JainFirst.Native.StripAnalysis.StripFibreCutOperator
public import JainFirst.Native.StripAnalysis.FibrePartition
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The reverse native cut rules out any extra whole-strip kernel vector:
if the three local kernel projections of the cut vector vanish, the
true source partition and the reverse commutator force it to vanish.
This operates on the exact unweighted realization of the growing
source, not on enlarged or approximate trace spaces.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ENNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := V) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ι : Type} [Fintype ι]
  (P : ι → Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ V) (a : ι → ℝ)
  (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a i)) Q)
  (C : ∀ i, StripFibreMap Q (shiftedStripPlanes (P i) (a i)))
  (M : Lp (V × V × V →L[ℝ] V) ∞ ν) (N : ι → Lp (V × V × V →L[ℝ] V) ∞ ν)

local notation "WT" => StripW1p 0 Q 4
local notation "W" => fun i ↦ StripW1p 0 (P i) 4
local notation "D" => stripJetOperator 0 Q 4 M
local notation "D₀" => fun i ↦ stripJetOperator 0 (P i) 4 (N i)

/-- The quantitative no-extra-kernel estimate for the actual native
cut/patch maps and original operator symbols. It packages neither a
Fredholm index hypothesis on the whole operator nor a guessed kernel
containment. -/
theorem nativeKernel_cut_injective
    (J : ∀ i, Y →L[ℝ] W i)
    (hJ : ∀ i, (D₀ i).comp (J i) = ContinuousLinearMap.id ℝ Y)
    (hPart : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hReverse : ∀ i, ∀ᵐ z ∂ν,
      ‖(N i (z + (a i, 0))).comp (stripFibreJetField (C i).toFun z) -
        ((C i).toFun z).comp (M z)‖ ≤ ε i)
    (hSmall : (∑ i, ‖nativeFibrePatch 4 (a i) (B i)‖ * (‖J i‖ * ε i)) ≤ 1 / 2) :
    ∃ K : (D).ker →ₗ[ℝ] (∀ i, (D₀ i).ker), Injective K := by
  classical
  let cut (i : ι) := nativeFibreSourceCut 4 (a i) (C i)
  let put (i : ι) := nativeFibrePatch 4 (a i) (B i)
  let op (i : ι) := (D₀ i).comp (cut i)
  let compK (i : ι) := cut i - (J i).comp (op i)
  have hInto (i : ι) (x : WT) : compK i x ∈ (D₀ i).ker := by
    change D₀ i (cut i x - J i (op i x)) = 0
    have hh := DFunLike.congr_fun (hJ i) (op i x)
    change D₀ i (J i (op i x)) = op i x at hh
    rw [map_sub, hh]
    exact sub_self _
  let K (i : ι) : (D).ker →L[ℝ] (D₀ i).ker :=
    ((compK i).codRestrict _ (hInto i)).comp (D).ker.subtypeL
  let F : (D).ker →ₗ[ℝ] (∀ i, (D₀ i).ker) :=
    LinearMap.pi (fun i ↦ (K i).toLinearMap)
  refine ⟨F, ?_⟩
  intro x₀ y₀ hxy
  apply sub_eq_zero.mp
  let x := x₀ - y₀
  have hx : F x = 0 := by
    change F (x₀ - y₀) = 0
    have hMap : F (x₀ - y₀) = F x₀ - F y₀ := map_sub F x₀ y₀
    have hSubtract : F x₀ - F y₀ = 0 := by
      funext i
      apply Subtype.ext
      change (F x₀ i).val - (F y₀ i).val = 0
      exact sub_eq_zero.mpr (congrArg (fun y : ∀ i, (D₀ i).ker ↦ (y i).val) hxy)
    exact hMap.trans hSubtract
  change x = 0
  have hStep (i : ι) : cut i x.val = J i (op i x.val) := by
    have hh := congrArg (fun y : ∀ i, (D₀ i).ker ↦ (y i).val) hx
    change cut i x.val - J i (op i x.val) = 0 at hh
    exact sub_eq_zero.mp hh
  have hParts : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ WT := by
    simp only [put, cut, nativeFibrePatch_comp_sourceCut]
    exact stripFibrePartition_source C B 4 0 le_rfl hPart
  have hSum : x.val = ∑ i, put i (cut i x.val) := by
    have h := DFunLike.congr_fun hParts x.val
    simpa only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using h.symm
  have hLocal (i : ι) : ‖op i x.val‖ ≤ ε i * ‖x.val‖ := by
    let Err := (op i) - (nativeFibreCut 4 (a i) (C i)).comp D
    have hW : ‖Err‖ ≤ ε i :=
      norm_nativeFibre_cutCommutator_le 4 (a i) (C i) M (N i) (hε i) (hReverse i)
    have hEq : Err x.val = op i x.val := by
      change op i x.val - nativeFibreCut 4 (a i) (C i) (D x.val) = op i x.val
      rw [show D x.val = 0 from x.property, map_zero, sub_zero]
    rw [← hEq]
    exact (Err.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hBound : ‖x.val‖ ≤ (1 / 2) * ‖x.val‖ := by
    calc
      ‖x.val‖ = ‖∑ i, put i (cut i x.val)‖ := congrArg norm hSum
      _ ≤ ∑ i, ‖put i (cut i x.val)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖put i‖ * (‖J i‖ * ε i)) * ‖x.val‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hStep i]
        calc
          _ ≤ ‖put i‖ * ‖J i (op i x.val)‖ := (put i).le_opNorm _
          _ ≤ ‖put i‖ * (‖J i‖ * (ε i * ‖x.val‖)) :=
            mul_le_mul_of_nonneg_left
              (((J i).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hLocal i) (ContinuousLinearMap.opNorm_nonneg (J i))))
              (ContinuousLinearMap.opNorm_nonneg (put i))
          _ = _ := by ring
      _ = (∑ i, ‖put i‖ * (‖J i‖ * ε i)) * ‖x.val‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  apply Subtype.ext
  exact norm_eq_zero.mp (le_antisymm (by linarith only [hBound]) (norm_nonneg _))

/-- Once the two actual local end kernels are one-dimensional and the
stationary middle is invertible, this estimate bounds the whole centre
kernel by two, without any gluing-index assumption on it. -/
theorem nativeKernel_finrank_le_local_sum
    [∀ i, Module.Finite ℝ (D₀ i).ker]
    (J : ∀ i, Y →L[ℝ] W i)
    (hJ : ∀ i, (D₀ i).comp (J i) = ContinuousLinearMap.id ℝ Y)
    (hPart : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hReverse : ∀ i, ∀ᵐ z ∂ν,
      ‖(N i (z + (a i, 0))).comp (stripFibreJetField (C i).toFun z) -
        ((C i).toFun z).comp (M z)‖ ≤ ε i)
    (hSmall : (∑ i, ‖nativeFibrePatch 4 (a i) (B i)‖ * (‖J i‖ * ε i)) ≤ 1 / 2) :
    Module.finrank ℝ (D).ker ≤ ∑ i, Module.finrank ℝ (D₀ i).ker := by
  obtain ⟨K,hK⟩ := nativeKernel_cut_injective P Q a B C M N J hJ hPart ε hε hReverse hSmall
  let : ∀ i, Module.Free ℝ (D₀ i).ker := fun i ↦ Module.Free.of_divisionRing ℝ (D₀ i).ker
  exact (LinearMap.finrank_le_finrank_of_injective hK).trans_eq (Module.finrank_pi_fintype ℝ)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
