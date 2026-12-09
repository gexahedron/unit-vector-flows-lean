module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseTwoWayPatches
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseKernelCut
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual
import all JainFirst.Native.BlockF2WeightGauge

/-! Upper nullity and forward column bounds on the exact growing
ordinary splice derivative. The gauge is the actual full-jet weight
isomorphism, and the localized kernel map uses both original traces. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis JainFirst.Native.Slice.Block
open TrineAmbient.PhysicalPhaseSlices
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.RightInverse.Retained

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν

variable {R : ℝ} (hR : W.frames.start ≤ R)
local notation "B" => W.restored R hR
local notation "Q" => restoredPlanes B
local notation "M" => stripSmoothWeightSpliceSymbol (spliceCoefficient B) δ

/-- The compact reverse localization really injects the original
weighted kernel into the three accepted local kernels. The bound is
about the derivative at the retained preglued center, before solutions
or slice invertibility are constructed. -/
theorem restoredKernel_bound_of_reverse_cutoffs
    (X : Fin 3 → Planes) (A : Fin 3 → Symbol) (shift : Fin 3 → ℝ)
    (b : ∀ i, StripFibreMap (shiftedStripPlanes (X i) (shift i)) Q)
    (c : ∀ i, StripFibreMap Q (shiftedStripPlanes (X i) (shift i)))
    (J : ∀ i, Y →L[ℝ] StripW1p 0 (X i) 4)
    (hJ : ∀ i, (stripJetOperator 0 (X i) 4 (A i)).comp (J i) = ContinuousLinearMap.id ℝ Y)
    (hD : ∀ i, (stripJetOperator 0 (X i) 4 (A i)).IsFredholm)
    (hDsmall : (∑ i, Module.finrank ℝ (stripJetOperator 0 (X i) 4 (A i)).ker) ≤ 2)
    (hPart : ∀ᵐ z ∂ν, ∀ w : Fibre, ∑ i, (b i).toFun z ((c i).toFun z w) = w)
    (η : ℝ) (hη : 0 ≤ η)
    (hReverse : ∀ i, ∀ᵐ z ∂ν,
      ‖(A i (z + (shift i, 0))).comp (stripFibreJetField (c i).toFun z) -
        ((c i).toFun z).comp (M z)‖ ≤ η)
    (hSmall : (∑ i, ‖nativeFibrePatch 4 (shift i) (b i)‖ * (‖J i‖ * η)) ≤ 1 / 2) :
    FiniteDimensional ℝ (spliceDerivative B).ker ∧ Module.finrank ℝ (spliceDerivative B).ker ≤ 2 := by
  classical
  let L (i : Fin 3) := stripJetOperator 0 (X i) 4 (A i)
  let L₀ := stripJetOperator 0 Q 4 M
  let Lδ := spliceDerivative B
  let S := stripWeightGauge δ 0 Q 4
  let T := stripWeightTargetGauge (V := Fibre) δ 4
  obtain ⟨F,hF⟩ := nativeKernel_cut_injective X Q shift b c M A J hJ hPart
    (fun _ ↦ η) (fun _ ↦ hη) hReverse hSmall
  have hGauge : L₀.comp S.toContinuousLinearMap = T.toContinuousLinearMap.comp Lδ := by
    change L₀.comp S.toContinuousLinearMap = T.toContinuousLinearMap.comp (spliceDerivative B)
    rw [spliceDerivative_eq]
    exact stripJetOperator_smoothWeightSplice_gauge Q 4 (spliceCoefficient B) δ (spliceCoefficient_ds B)
  have hInside (x : Lδ.ker) : S x.val ∈ L₀.ker := by
    have hc := DFunLike.congr_fun hGauge x.val
    change L₀ (S x.val) = T (Lδ x.val) at hc
    rw [show Lδ x.val = 0 from x.property,map_zero] at hc
    exact hc
  let H : Lδ.ker →ₗ[ℝ] L₀.ker :=
    (S.toLinearEquiv.toLinearMap.comp Lδ.ker.subtype).codRestrict L₀.ker hInside
  have hH : Injective H := by
    intro x y he
    apply Subtype.ext
    apply S.injective
    exact congrArg Subtype.val he
  let K : Lδ.ker →ₗ[ℝ] (∀ i : Fin 3, (L i).ker) := F.comp H
  have hK : Injective K := hF.comp hH
  let : ∀ i, Module.Free ℝ (L i).ker := fun i ↦ Module.Free.of_divisionRing ℝ (L i).ker
  let : ∀ i, FiniteDimensional ℝ (L i).ker := fun i ↦ (hD i).finite_ker
  have hFin : FiniteDimensional ℝ Lδ.ker :=
    FiniteDimensional.of_injective (V₂ := ∀ i : Fin 3, (L i).ker) K hK
  refine ⟨hFin,(LinearMap.finrank_le_finrank_of_injective hK).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  exact hDsmall

/-- The patched original signed orbit has a small residual under the
original weighted derivative, not only under a rescaled surrogate. -/
theorem norm_ordinary_patchedMode_residual
    {X : Planes} (A : Symbol) (shift : ℝ)
    (b : StripFibreMap (shiftedStripPlanes X shift) Q)
    (x : StripW1p 0 X 4) (hx : stripJetOperator 0 X 4 A x = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hErr : ∀ᵐ z ∂ν,
      ‖(M z).comp (stripFibreJetField b.toFun z) -
        (b.toFun z).comp (A (z + (shift,0)))‖ ≤ η) :
    ‖spliceDerivative B
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 shift b x))‖ ≤ Real.exp |δ| * (η * ‖x‖) := by
  let T := stripWeightTargetGauge (V := Fibre) δ 4
  let Tb := stripWeightTargetGauge (V := Fibre) (-δ) 4
  let S := stripWeightGauge δ 0 Q 4
  let Sb := stripWeightGauge 0 δ Q 4
  let U := nativeFibrePatch 4 shift b
  let Uout := nativeFibreMerge 4 shift b
  let L₀ := stripJetOperator 0 Q 4 M
  let Lδ := spliceDerivative B
  let L := stripJetOperator 0 X 4 A
  let err := L₀.comp U - Uout.comp L
  have hGauge : L₀.comp S.toContinuousLinearMap = T.toContinuousLinearMap.comp Lδ := by
    change L₀.comp S.toContinuousLinearMap = T.toContinuousLinearMap.comp (spliceDerivative B)
    rw [spliceDerivative_eq]
    exact stripJetOperator_smoothWeightSplice_gauge Q 4 (spliceCoefficient B) δ (spliceCoefficient_ds B)
  have hp : L₀ (S (Sb (U x))) = T (Lδ (Sb (U x))) :=
    DFunLike.congr_fun hGauge (Sb (U x))
  have hs : S (Sb (U x)) = U x := S.apply_symm_apply (U x)
  have ht : Tb (T (Lδ (Sb (U x)))) = Lδ (Sb (U x)) := T.symm_apply_apply _
  have hTrans : Lδ (Sb (U x)) = Tb (L₀ (U x)) :=
    ht.symm.trans ((congrArg (fun y : Y ↦ Tb y) hp.symm).trans
      (congrArg (fun w : StripW1p 0 Q 4 ↦ Tb (L₀ w)) hs))
  have hN : ‖err‖ ≤ η := norm_nativeFibre_spliceCommutator_le 4 shift b M A hη hErr
  have hE : err x = L₀ (U x) := by
    change L₀ (U x) - Uout (L x) = L₀ (U x)
    rw [show L x = 0 from hx,map_zero,sub_zero]
  have hS : ‖L₀ (U x)‖ ≤ η * ‖x‖ :=
    (congrArg norm hE.symm).le.trans ((err.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hN (norm_nonneg _)))
  have hTb : ‖Tb.toContinuousLinearMap‖ ≤ Real.exp |δ| := by
    simpa only [Tb,abs_neg] using norm_stripWeightTargetGauge_le (E := Fibre) (-δ) 4
  change ‖Lδ (Sb (U x))‖ ≤ _
  rw [hTrans]
  exact (Tb.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul hTb hS (norm_nonneg _) (Real.exp_nonneg _))

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.restoredKernel_bound_of_reverse_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.restoredKernel_bound_of_reverse_cutoffs
