module

public import JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! Exact first-jet commutators for the genuine longitudinal cutoffs on
the three physical pieces of an analytic strip splice. -/

public noncomputable section

open Function Set TauCeti

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "value" => (ContinuousLinearMap.fst ℝ V (V × V))

/-- The cutoff contributes precisely its longitudinal derivative times
value transport to the comparison. Both true jet symbols are retained. -/
theorem cutoff_spliceSymbol_commutator
    (B : Point → Endo) (χ : ℝ → ℝ) (z : Point) (A A₀ : Symbol)
    (hB : DifferentiableAt ℝ B z) (hχ : DifferentiableAt ℝ χ z.1)
    (J K : Endo) (hA : ∀ j : Jet, A j = j.2.1+J j.2.2+K j.1) :
    let F := fun w : Point ↦ χ w.1 • B w
    A.comp (stripFibreJetField F z)-(F z).comp A₀ =
      χ z.1 • (A.comp (stripFibreJetField B z)-(B z).comp A₀) +
        deriv χ z.1 • ((B z).comp value) := by
  let D := (χ z.1) • fderiv ℝ B z +
    ((deriv χ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (B z)
  have hDer : fderiv ℝ (fun w : Point ↦ χ w.1 • B w) z = D := by
    exact ((hχ.hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst).smul hB.hasFDerivAt).fderiv
  dsimp only
  apply ContinuousLinearMap.ext
  intro j
  have h₀ : ContinuousLinearMap.fst ℝ ℝ ℝ (1,0) = 1 := rfl
  have h₁ : ContinuousLinearMap.fst ℝ ℝ ℝ (0,1) = 0 := rfl
  have hV : value j = j.1 := rfl
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,hA,stripFibreJetField_apply,hDer,
    D,ContinuousLinearMap.smulRight_apply,smul_add,smul_sub,map_smul,map_add]
  simp [h₀,h₁,hV]
  abel

/-- A uniform derivative bound for the slowly varying cutoff adds a
uniform small error to the genuine local operator comparison. -/
theorem norm_cutoff_spliceSymbol_commutator_le
    (B : Point → Endo) (χ : ℝ → ℝ) (z : Point) (A A₀ : Symbol)
    (hB : DifferentiableAt ℝ B z) (hχ : DifferentiableAt ℝ χ z.1)
    (J K : Endo) (hA : ∀ j : Jet, A j = j.2.1+J j.2.2+K j.1)
    {ε C k : ℝ} (hk : 0 ≤ k) (hχ₀ : |χ z.1| ≤ 1) (hχ₁ : |deriv χ z.1| ≤ k)
    (hNorm : ‖B z‖ ≤ C) (hLocal : ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤ ε) :
    let F := fun w : Point ↦ χ w.1 • B w
    ‖A.comp (stripFibreJetField F z)-(F z).comp A₀‖ ≤ ε+k*C := by
  dsimp only
  rw [cutoff_spliceSymbol_commutator B χ z A A₀ hB hχ J K hA]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ₀).trans hLocal
  · rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul hχ₁ ?_ (norm_nonneg _) hk
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans hNorm

/-- The stationary neck and the whole operator use the identical scalar
weight derivative in the neck. The remaining defect is bounded by the
true transverse coefficient, moving frame and displaced lower order. -/
theorem norm_stationarySpliceSymbol_commutator_le
    (B : Point → Endo) (z : Point) (A A₀ : Symbol) (J J₀ K : Endo) (a : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1+J j.2.2+(K-a • ContinuousLinearMap.id ℝ V) j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1+J₀ j.2.2+(-a • ContinuousLinearMap.id ℝ V) j.1) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤
      (1+‖J‖)*‖fderiv ℝ B z‖+‖K‖*‖B z‖ +
        ‖J-J₀‖*‖B z‖+2*‖J₀‖*‖B z-ContinuousLinearMap.id ℝ V‖ := by
  let C := B z
  let f := fderiv ℝ B z
  have hA₀' : ∀ j : Jet, A₀ j = j.2.1+J₀ j.2.2+(0-a • ContinuousLinearMap.id ℝ V) j.1 := by
    intro j
    rw [zero_sub,← neg_smul]
    exact hA₀ j
  have hComm := norm_spliceSymbol_commutator_le B z A A₀ J J₀
    (K-a • ContinuousLinearMap.id ℝ V) (0-a • ContinuousLinearMap.id ℝ V) hA hA₀'
  have hCancel : f (1,0) + J.comp (f (0,1)) +
      (K-a • ContinuousLinearMap.id ℝ V).comp C - C.comp (0-a • ContinuousLinearMap.id ℝ V) =
      f (1,0) + J.comp (f (0,1)) + K.comp C := by
    have h := scalar_corrected_splice_symbol K (0 : Endo) C a a
    simp only [ContinuousLinearMap.comp_zero,sub_zero,sub_self,zero_smul,add_zero] at h
    change _ + (K-a • ContinuousLinearMap.id ℝ V).comp C - C.comp (0-a • ContinuousLinearMap.id ℝ V) = _
    rw [add_sub_assoc,h]
  have hTrans : J.comp C-C.comp J₀ = (J-J₀).comp C +
      J₀.comp (C-ContinuousLinearMap.id ℝ V) - (C-ContinuousLinearMap.id ℝ V).comp J₀ := by
    simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp]
    abel
  change _ ≤ (1+‖J‖)*‖f‖+‖K‖*‖C‖+‖J-J₀‖*‖C‖+2*‖J₀‖*‖C-ContinuousLinearMap.id ℝ V‖
  change _ ≤ ‖f (1,0)+J.comp (f (0,1))+(K-a • ContinuousLinearMap.id ℝ V).comp C-
    C.comp (0-a • ContinuousLinearMap.id ℝ V)‖ + ‖J.comp C-C.comp J₀‖ at hComm
  rw [hCancel,hTrans] at hComm
  apply hComm.trans
  have hF₁ : ‖f ((1,0) : Point)‖ ≤ ‖f‖ := by simpa using f.le_opNorm (1,0)
  have hF₂ : ‖f ((0,1) : Point)‖ ≤ ‖f‖ := by simpa using f.le_opNorm (0,1)
  have hL := (norm_add_le (f (1,0)+J.comp (f (0,1))) (K.comp C)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hF₁
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hF₂ (norm_nonneg _)))))
      (ContinuousLinearMap.opNorm_comp_le _ _))
  have hR := (norm_sub_le ((J-J₀).comp C+J₀.comp (C-ContinuousLinearMap.id ℝ V))
    ((C-ContinuousLinearMap.id ℝ V).comp J₀)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))) (ContinuousLinearMap.opNorm_comp_le _ _))
  exact (add_le_add hL hR).trans_eq (by ring)

end JainFirst.Native.StripAnalysis
