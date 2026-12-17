module

public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Invertibility at small signed weights excludes transverse eigenvalues in that same interval. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A transverse eigenmode with growth below the decay of a negative weight gives an
actual nonzero homogeneous solution in the corresponding completed strip space. -/
theorem exists_stripConstantPrincipal_kernel_of_transverseMode
    (J : V →L[ℝ] V) (L U : Submodule ℝ V) {η μ : ℝ} (hη : η < -|μ|)
    (v : ℝ → V) (hv : ContDiff ℝ ∞ v)
    (hL : v 0 ∈ L) (hU : v 1 ∈ U)
    (hNonzero : ∃ t ∈ Ioo (0 : ℝ) 1, v t ≠ 0)
    (hEig : ∀ t ∈ Icc (0 : ℝ) 1, J (deriv v t) = μ • v t) :
    let P : Bool → ℝ → Submodule ℝ V := fun b _ ↦ if b then U else L
    ∃ x : StripW1p η P 4, x ≠ 0 ∧ stripConstantPrincipal J η P 4 x = 0 := by
  let P : Bool → ℝ → Submodule ℝ V := fun b _ ↦ if b then U else L
  let a (s : ℝ) := Real.exp (-μ * s)
  let ξ (z : Point) := a z.1 • v z.2
  have ha : ContDiff ℝ ∞ a :=
    Real.contDiff_exp.comp ((contDiff_const (c := -μ)).mul contDiff_id)
  have hξ : ContDiff ℝ ∞ ξ := (ha.comp contDiff_fst).smul (hv.comp contDiff_snd)
  have hA (s : ℝ) : HasDerivAt a (-μ * a s) s := by
    simpa only [a, id_eq, mul_one, mul_comm] using (((hasDerivAt_id s).const_mul (-μ)).exp)
  have hPartials (z : Point) (hz : z ∈ Floer.closedStrip) :
      fderivWithin ℝ ξ Floer.closedStrip z (1, 0) = (-μ * a z.1) • v z.2 ∧
      fderivWithin ℝ ξ Floer.closedStrip z (0, 1) = a z.1 • deriv v z.2 := by
    have hs := (hA z.1).hasFDerivAt.comp z hasFDerivAt_fst
    have ht := (hv.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd
    have hd := (hs.smul ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip z hz)
    change fderivWithin ℝ ξ Floer.closedStrip z = _ at hd
    rw [hd]
    simp [ContinuousLinearMap.comp_apply]
  have hPlanes (s : ℝ) : ξ (s, 0) ∈ P false s ∧ ξ (s, 1) ∈ P true s :=
    ⟨L.smul_mem (a s) hL, U.smul_mem (a s) hU⟩
  have hc := hv.continuous.norm.add (hv.continuous_deriv (by simp)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ + ‖deriv v t‖ ≤ M :=
    (Real.le_norm_self _).trans ((hB t ht).trans (le_max_right _ _))
  have hAbs (s : ℝ) : a s ≤ Real.exp (|μ| * |s|) := by
    apply Real.exp_le_exp.mpr
    calc
      -μ * s ≤ |(-μ) * s| := le_abs_self _
      _ = |μ| * |s| := by rw [abs_mul, abs_neg]
  let C := (1 + |μ|) * M
  have hMC : M ≤ C := by
    apply le_mul_of_one_le_left hM
    linarith only [abs_nonneg μ]
  have hDC : |μ| * M ≤ C := by
    exact mul_le_mul_of_nonneg_right (by linarith : |μ| ≤ 1 + |μ|) hM
  have hDecay (z : Point) (hz : z ∈ Floer.closedStrip) (_ : 0 ≤ |z.1|) :
      ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤ C * Real.exp (-(-|μ| * |z.1|)) := by
    have h := hBound z.2 hz
    have hv₀ : ‖v z.2‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    have hv₁ : ‖deriv v z.2‖ ≤ M := (le_add_of_nonneg_left (norm_nonneg _)).trans h
    obtain ⟨hs, ht⟩ := hPartials z hz
    rw [hs, ht]
    have ha₀ : 0 ≤ a z.1 := (Real.exp_pos _).le
    simp only [ξ, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀, abs_mul,
      abs_neg, neg_mul, neg_neg]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [mul_comm (a z.1)]
      exact mul_le_mul (hv₀.trans hMC) (hAbs z.1) ha₀ (hM.trans hMC)
    · rw [mul_assoc, mul_comm (a z.1), ← mul_assoc]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left hv₀ (abs_nonneg _)).trans hDC)
        (hAbs z.1) ha₀ (hM.trans hMC)
    · rw [mul_comm (a z.1)]
      exact mul_le_mul (hv₁.trans hMC) (hAbs z.1) ha₀ (hM.trans hMC)
  obtain ⟨x, hx⟩ := exists_stripW1p_of_exp_decay hη P 4 (by norm_num) ξ hξ.contDiffOn hPlanes hDecay
  refine ⟨x, ?_, ?_⟩
  · intro h0
    have hv0 : x.val = (0 : Lp (V × V × V) 4 ν) := congrArg Subtype.val h0
    have hf : (fun z : Point ↦ Real.exp (η * |z.1|) • ξ z) =ᵐ[ν] fun _ ↦ (0 : V) := by
      filter_upwards [hx, Lp.coeFn_zero (V × V × V) 4 ν] with z hz hzero
      exact congrArg Prod.fst (hz.symm.trans (hv0 ▸ hzero))
    have hc : Continuous (fun z : Point ↦ Real.exp (η * |z.1|) • ξ z) :=
      ((continuous_const.mul (continuous_abs.comp continuous_fst)).rexp).smul hξ.continuous
    obtain ⟨t, ht, ht₀⟩ := hNonzero
    have hh := Measure.eqOn_open_of_ae_eq hf (isOpen_Ioo.preimage continuous_snd)
      hc.continuousOn continuousOn_const (show ((0, t) : Point) ∈ Floer.openStrip from ht)
    exact ht₀ (by simpa [ξ, a] using hh)
  · apply Lp.ext
    filter_upwards [stripConstantPrincipal_ae J η P 4 x, hx, Lp.coeFn_zero V 4 ν,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hD hz h0 hopen
    have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hopen
    obtain ⟨hs, ht⟩ := hPartials z hc
    rw [hD, hz, h0]
    simp only [stripJet, Prod.smul_mk]
    rw [map_smul, ← smul_add, hs, ht, map_smul, hEig z.2 hc, smul_smul, ← add_smul,
      mul_comm (a z.1) μ, neg_mul, neg_add_cancel, zero_smul, smul_zero]
    rfl

/-- Every actual transverse eigenmode of an end with invertibility on a symmetric
weight interval lies outside that same interval. -/
theorem le_abs_transverseEigenvalue_of_strip_invertible_weights
    (J : V →L[ℝ] V) (L U : Submodule ℝ V) {ε μ : ℝ}
    (hInv : ∀ η : ℝ, |η| < ε →
      (stripConstantPrincipal J η (fun b _ ↦ if b then U else L) 4).IsInvertible)
    (v : ℝ → V) (hv : ContDiff ℝ ∞ v) (hL : v 0 ∈ L) (hU : v 1 ∈ U)
    (hNonzero : ∃ t ∈ Ioo (0 : ℝ) 1, v t ≠ 0)
    (hEig : ∀ t ∈ Icc (0 : ℝ) 1, J (deriv v t) = μ • v t) :
    ε ≤ |μ| := by
  by_contra! h
  obtain ⟨β, hβ, hβε⟩ := exists_between h
  have hβ₀ := (abs_nonneg μ).trans hβ.le
  obtain ⟨x, hx, hD⟩ := exists_stripConstantPrincipal_kernel_of_transverseMode
    J L U (η := -β) (neg_lt_neg hβ) v hv hL hU hNonzero hEig
  obtain ⟨e, he⟩ := hInv (-β) (by rwa [abs_neg, abs_of_nonneg hβ₀])
  rw [← he, ContinuousLinearEquiv.coe_coe] at hD
  exact hx (e.injective (hD.trans e.map_zero.symm))

end JainFirst.Native.StripAnalysis

