module

public import JainFirst.Native.StripAnalysis.StripAxialGaugeBounds
public import JainFirst.Native.StripAnalysis.StripMatrixGaugeIndex
import all JainFirst.Floer.Strip

/-! An exact longitudinal matrix change of frame can take different constant values on the two ends. -/

public noncomputable section

open Complex Function Matrix Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Pt" => (ℝ × ℝ)
local notation "Vec" n => (Fin n → ℂ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "Planes" n => (Bool → ℝ → Submodule ℝ (Vec n))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The constant-principal Fredholm index is preserved by a smooth longitudinal
complex gauge constant on each end, on the literal growing weighted completion. -/
theorem fredholm_index_stripConstantPrincipal_of_axialMatrixGauge
    {n : ℕ} (P Q : Planes n) (δ : ℝ) (hδ : 0 ≤ δ)
    (a : ℝ → Mat n) (ha : ContDiff ℝ ∞ a) (hInv : ∀ s, (a s).det ≠ 0)
    (aₗ aᵣ : Mat n) {R : ℝ}
    (hL : ∀ s ≤ -R, a s = aₗ) (hR : ∀ s ≥ R, a s = aᵣ)
    (hPlane : ∀ (b : Bool) (s : ℝ), (P b s).map (stripMatrixOperator (a s)).toLinearMap = Q b s)
    (hFred : (stripConstantPrincipal scalarStripDiagonalPrincipal δ P 4).IsFredholm) :
    (stripConstantPrincipal scalarStripDiagonalPrincipal δ Q 4).IsFredholm ∧
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ Q 4).index =
        (stripConstantPrincipal scalarStripDiagonalPrincipal δ P 4).index := by
  let A (z : Pt) := stripMatrixOperator (a z.1)
  let B (z : Pt) := (A z).inverse
  let J : (Vec n) →L[ℝ] (Vec n) := scalarStripDiagonalPrincipal
  have ha' : ContDiff ℝ ∞ (fun z : Pt ↦ a z.1) := ha.comp contDiff_fst
  have hA : ContDiff ℝ ∞ A := stripMatrixOperator.contDiff.comp ha'
  have hB : ContDiff ℝ ∞ B := contDiff_stripMatrixOperator_inverse ha' (fun z ↦ hInv z.1)
  have hBoth (z : Pt) (v : Vec n) : A z (B z v) = v ∧ B z (A z v) = v := by
    obtain ⟨e, he⟩ := stripMatrixOperator_isInvertible (a z.1) (hInv z.1)
    change e.toContinuousLinearMap = A z at he
    change A z ((A z).inverse v) = v ∧ (A z).inverse (A z v) = v
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨e.apply_symm_apply v, e.symm_apply_apply v⟩
  have hAL (z : Pt) (hz : z.1 ≤ -R) : A z = stripMatrixOperator aₗ :=
    congrArg stripMatrixOperator (hL z.1 hz)
  have hAR (z : Pt) (hz : R ≤ z.1) : A z = stripMatrixOperator aᵣ :=
    congrArg stripMatrixOperator (hR z.1 hz)
  obtain ⟨M, hM, hAm, hAd⟩ := exists_strip_exp_derivative_of_two_plateaux A hA _ _ hAL hAR
  obtain ⟨N, _, hBm, _⟩ := exists_strip_exp_derivative_of_two_plateaux B hB
    (stripMatrixOperator aₗ).inverse (stripMatrixOperator aᵣ).inverse
    (fun z hz ↦ congrArg ContinuousLinearMap.inverse (hAL z hz))
    (fun z hz ↦ congrArg ContinuousLinearMap.inverse (hAR z hz))
  have hMap (b : Bool) (s : ℝ) :
      MapsTo (A (s, if b then 1 else 0)) (P b s) (Q b s) ∧
      MapsTo (B (s, if b then 1 else 0)) (Q b s) (P b s) := by
    let z : Pt := (s, if b then 1 else 0)
    have h : (P b s).map (A z).toLinearMap = Q b s := hPlane b s
    constructor
    · intro v hv
      exact h ▸ Submodule.mem_map_of_mem hv
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp (h.symm ▸ hv)
      change B z v ∈ P b s
      change A z w = v at hwv
      rw [← hwv, (hBoth z w).2]
      exact hw
  have hAj (z : Pt) (v : Vec n) : J (A z v) = A z (J v) := by
    change scalarStripDiagonalPrincipal (A z v) = A z (scalarStripDiagonalPrincipal v)
    simpa only [scalarStripDiagonalPrincipal_apply] using (stripMatrixOperator_complex (a z.1) v).symm
  have hClosed : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  exact fredholm_index_stripConstantPrincipal_of_decayingGauge δ hδ P Q J A B hA hB
    (fun z _ v ↦ (hBoth z v).1) (fun z _ v ↦ (hBoth z v).2) (fun z _ ↦ hAj z)
    (fun s ↦ ⟨(hMap false s).1, (hMap true s).1⟩)
    (fun s ↦ ⟨(hMap false s).2, (hMap true s).2⟩)
    M N (fun z hz ↦ hAm z (hClosed hz)) (fun z hz ↦ hBm z (hClosed hz))
    (κ := 1) (C := M * Real.exp (1 * R)) (by norm_num)
    (mul_nonneg hM (Real.exp_nonneg _)) (fun z hz ↦ hAd 1 zero_le_one z (hClosed hz)) hFred

end JainFirst.Native.StripAnalysis

