module

public import JainFirst.Native.StripAnalysis.StripConstantGaugeIndex
public import JainFirst.Native.StripAnalysis.StripGaugeBounds
public import JainFirst.Native.StripAnalysis.StripMatrixOperators
public import JainFirst.Native.StripAnalysis.StripScalarDiagonalIndex
import all JainFirst.Floer.Strip

/-! A compact longitudinal matrix gauge preserves the actual strip index. -/

public noncomputable section

open Complex Function Matrix Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "Pt" => (ℝ × ℝ)
local notation "Vec" n => (Fin n → ℂ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "Planes" n => (Bool → ℝ → Submodule ℝ (Vec n))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

@[simp] theorem scalarStripDiagonalPrincipal_apply {n : ℕ} (v : Vec n) :
    scalarStripDiagonalPrincipal v = Complex.I • v := by
  funext i
  exact TauCeti.AlmostComplexStructure.ofComplexModule_apply (v i)

/-- The matrix gauge fixes the endpoint spectra and induces compact comparison of
the two literal completed operators in either direction. -/
theorem fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge
    {n : ℕ} (P Q : Planes n) (δ : ℝ) (hδ : 0 ≤ δ)
    (a : Pt → Mat n) (ha : ContDiff ℝ ∞ a) (hInv : ∀ z, (a z).det ≠ 0)
    {R : ℝ} (hEnd : ∀ z, R ≤ |z.1| → a z = 1)
    (hPlane : ∀ (b : Bool) (s : ℝ),
      (P b s).map (stripMatrixOperator (a (s, if b then 1 else 0))).toLinearMap = Q b s) :
    let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ P 4
    let D' := stripConstantPrincipal scalarStripDiagonalPrincipal δ Q 4
    (D.IsFredholm → D'.IsFredholm ∧ D'.index = D.index) ∧
    (D'.IsFredholm → D.IsFredholm ∧ D.index = D'.index) := by
  let A (z : Pt) := stripMatrixOperator (a z)
  let B (z : Pt) := (A z).inverse
  let J : (Vec n) →L[ℝ] (Vec n) := scalarStripDiagonalPrincipal
  have hA : ContDiff ℝ ∞ A := stripMatrixOperator.contDiff.comp ha
  have hB : ContDiff ℝ ∞ B := contDiff_stripMatrixOperator_inverse ha hInv
  have hBoth (z : Pt) (v : Vec n) : A z (B z v) = v ∧ B z (A z v) = v := by
    obtain ⟨e, he⟩ := stripMatrixOperator_isInvertible (a z) (hInv z)
    change e.toContinuousLinearMap = A z at he
    change A z ((A z).inverse v) = v ∧ (A z).inverse (A z v) = v
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨e.apply_symm_apply v, e.symm_apply_apply v⟩
  have hAEnd (z : Pt) (hz : R ≤ |z.1|) : A z = ContinuousLinearMap.id ℝ (Vec n) := by
    change stripMatrixOperator (a z) = _
    rw [hEnd z hz, stripMatrixOperator_one]
  have hBEnd (z : Pt) (hz : R ≤ |z.1|) : B z = ContinuousLinearMap.id ℝ (Vec n) := by
    change (A z).inverse = _
    rw [hAEnd z hz]
    exact ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ (Vec n))
  obtain ⟨M, hM, hAm, hAd⟩ := exists_strip_exp_derivative_of_plateau A hA _ hAEnd
  obtain ⟨N, hN, hBm, hBd⟩ := exists_strip_exp_derivative_of_plateau B hB _ hBEnd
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
    simpa only [scalarStripDiagonalPrincipal_apply] using (stripMatrixOperator_complex (a z) v).symm
  have hBj (z : Pt) (v : Vec n) : J (B z v) = B z (J v) := by
    have hLeft : LeftInverse (B z) (A z) := fun w ↦ (hBoth z w).2
    have hInj := hLeft.injective
    apply hInj
    rw [← hAj, (hBoth z v).1, (hBoth z (J v)).1]
  have hClosed : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  constructor
  · intro h
    exact fredholm_index_stripConstantPrincipal_of_decayingGauge δ hδ P Q J A B hA hB
      (fun z _ v ↦ (hBoth z v).1) (fun z _ v ↦ (hBoth z v).2) (fun z _ ↦ hAj z)
      (fun s ↦ ⟨(hMap false s).1, (hMap true s).1⟩)
      (fun s ↦ ⟨(hMap false s).2, (hMap true s).2⟩)
      M N (fun z hz ↦ hAm z (hClosed hz)) (fun z hz ↦ hBm z (hClosed hz))
      (κ := 1) (C := M * Real.exp (1 * R)) (by norm_num) (by positivity)
      (fun z hz ↦ hAd 1 zero_le_one z (hClosed hz)) h
  · intro h
    exact fredholm_index_stripConstantPrincipal_of_decayingGauge δ hδ Q P J B A hB hA
      (fun z _ v ↦ (hBoth z v).2) (fun z _ v ↦ (hBoth z v).1) (fun z _ ↦ hBj z)
      (fun s ↦ ⟨(hMap false s).2, (hMap true s).2⟩)
      (fun s ↦ ⟨(hMap false s).1, (hMap true s).1⟩)
      N M (fun z hz ↦ hBm z (hClosed hz)) (fun z hz ↦ hAm z (hClosed hz))
      (κ := 1) (C := N * Real.exp (1 * R)) (by norm_num) (by positivity)
      (fun z hz ↦ hBd 1 zero_le_one z (hClosed hz)) h

end JainFirst.Native.StripAnalysis

