module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.FibreGaugeIndex

/-! An exact normalized frozen end preserves the original signed
spectral test at every weight in its existing gap. This uses the
actual invertible fibre map and zero frozen defect, not Fredholmness
or an assumed new gap of the normalized equation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => V × V × V
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Jet →L[ℝ] V
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exactly zero frame defect is an invertible operator conjugacy,
including after the same analytic signed weight shift at each end.
The statement applies to the literal completed domains. -/
theorem signedEndOperatorInvertible_iff_of_exactFibreGauge
    (P Q : Planes) (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂ν, ∀ x, B.toFun z (A.toFun z x) = x)
    (hAB : ∀ᵐ z ∂ν, ∀ x, A.toFun z (B.toFun z x) = x)
    (J J' S S' : Point → Endo) (M M' : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ x : Jet, M z x = x.2.1 + J z x.2.2 + S z x.1)
    (hM' : ∀ᵐ z ∂ν, ∀ x : Jet, M' z x = x.2.1 + J' z x.2.2 + S' z x.1)
    (hJ : ∀ᵐ z ∂ν, ∀ x, J' z (A.toFun z x) = A.toFun z (J z x))
    (hC : ∀ᵐ z ∂ν, stripFibreCRCorrection A.toFun J' S S' z = 0)
    (a : ℝ) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible ↔
      (stripJetOperator 0 Q 4 (stripDirectionalSymbol M' a)).IsInvertible := by
  let H : Point → Endo := fun z ↦ S z - a • ContinuousLinearMap.id ℝ V
  let H' : Point → Endo := fun z ↦ S' z - a • ContinuousLinearMap.id ℝ V
  let N := stripDirectionalSymbol M a
  let N' := stripDirectionalSymbol M' a
  let E := A.sourceEquiv B hBA hAB 0 le_rfl 4
  let T := A.targetEquiv B hBA hAB 4
  have hN : ∀ᵐ z ∂ν, ∀ x : Jet, N z x = x.2.1 + J z x.2.2 + H z x.1 := by
    filter_upwards [stripDirectionalSymbol_ae M a,hM] with z h h₀ x
    rw [show N z x = _ from h x,h₀ x]
    simp only [H,sub_apply,smul_apply,ContinuousLinearMap.id_apply]
    abel
  have hN' : ∀ᵐ z ∂ν, ∀ x : Jet, N' z x = x.2.1 + J' z x.2.2 + H' z x.1 := by
    filter_upwards [stripDirectionalSymbol_ae M' a,hM'] with z h h₀ x
    rw [show N' z x = _ from h x,h₀ x]
    simp only [H',sub_apply,smul_apply,ContinuousLinearMap.id_apply]
    abel
  let R := stripFibreCRCorrection A.toFun J' H H'
  have hR : R =ᵐ[ν] (0 : Point → Endo) := by
    filter_upwards [hC] with z hz
    have he : R z = stripFibreCRCorrection A.toFun J' S S' z := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [R,stripFibreCRCorrection,H,H',add_apply,sub_apply,
        ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_sub,map_smul]
      abel
    exact he.trans hz
  have hMem : MemLp R ∞ ν := (memLp_congr_ae hR).2 (memLp_top_const (μ := ν) (0 : Endo))
  have hL : hMem.toLp R = 0 := by
    apply Lp.ext
    exact hMem.coeFn_toLp.trans (hR.trans (Lp.coeFn_zero _ _ _).symm)
  let D := stripJetOperator 0 P 4 N
  let D' := stripJetOperator 0 Q 4 N'
  have hz : (Lp.operatorMultiplication 4 (hMem.toLp R)).comp (stripGrowingValueL 0 P 4) = 0 := by
    rw [hL]
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [Lp.operatorMultiplication_ae (0 : Lp Endo ∞ ν) (stripGrowingValueL 0 P 4 x),
      Lp.coeFn_zero Endo ∞ ν,Lp.coeFn_zero V 4 ν] with z h h₂ h₃
    change ((Lp.operatorMultiplication 4 (0 : Lp Endo ∞ ν)) (stripGrowingValueL 0 P 4 x)) z =
      (0 : Lp V 4 ν) z
    rw [h,h₂,h₃]
    simp only [Pi.zero_apply,zero_apply]
  have heq : D'.comp E.toContinuousLinearMap - T.toContinuousLinearMap.comp D = 0 := by
    have h := stripJetOperator_fibreField_defect 0 P Q 4 A.toFun A.smooth A.jetBound A.valueBound
      A.mapsPlanes J J' H H' N N' hN hN' hJ hMem
    exact h.trans hz
  have hEqual : D'.comp E.toContinuousLinearMap = T.toContinuousLinearMap.comp D := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := DFunLike.congr_fun heq x
    simp only [_root_.sub_apply,zero_apply] at hx
    exact sub_eq_zero.mp hx
  have h := congrArg ContinuousLinearMap.IsInvertible hEqual
  rw [ContinuousLinearMap.isInvertible_comp_equiv,ContinuousLinearMap.isInvertible_equiv_comp] at h
  exact Iff.of_eq h.symm

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.signedEndOperatorInvertible_iff_of_exactFibreGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.signedEndOperatorInvertible_iff_of_exactFibreGauge
