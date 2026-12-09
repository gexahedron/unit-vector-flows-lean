module

public import JainFirst.Native.StripAnalysis.StripScalarCrossingModes
public import JainFirst.Native.StripAnalysis.StripModeSlice
public import JainFirst.Native.BlockF2StripDuality
import all JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Exhaustion of the actual scalar crossing range by its real transverse modes. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (denseRange_of_zero_realInner_annihilator)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "q43" => ENNReal.ofReal (4 / 3)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ q43) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (q43).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

private theorem real_inner_scalarStripModeField_eq (k : ℤ) (g : ℝ → ℝ)
    (η : Point → ℂ) (z : Point) :
    ⟪η z, scalarStripModeField k g z⟫ = g z.1 * scalarStripModeProbe k η z := by
  have hm : conj (scalarStripMode k z.2) =
      Complex.exp (((Real.pi * (k : ℝ) * z.2 : ℝ) : ℂ) * Complex.I) := by
    rw [scalarStripMode, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    simp only [Complex.ofReal_neg, scalarStripModeRate]
    ring
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  change (conj (scalarStripModeField k g z) * η z).re = _
  rw [scalarStripModeField, map_mul, Complex.conj_ofReal, hm, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, scalarStripModeProbe]

/-- The positive scalar crossing has dense range in the original `L⁴`
target at every weight below its actual tail rate. -/
theorem denseRange_scalarStripCrossing {a δ : ℝ} (ha : 0 < a) (hπ : 2 * a ≤ Real.pi)
    (hδ : δ < a) :
    DenseRange (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4) := by
  let D := scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4
  apply denseRange_of_zero_realInner_annihilator (q := q43) (by norm_num) (by norm_num) D
  intro η hAnn
  have hη : MemLp (η : Point → ℂ) q43 ν := Lp.memLp η
  have hw : Continuous (fun s : ℝ ↦ Real.exp (δ * |s|)) :=
    (continuous_const.mul continuous_abs).rexp
  have hProbe (k : ℤ) : scalarStripModeSlice k η =ᵐ[(volume : Measure ℝ)] 0 := by
    let W (s : ℝ) := Real.exp (δ * |s|) * scalarStripModeSlice k η s
    have hLoc := locallyIntegrable_scalarStripModeSlice (show 1 ≤ q43 from Fact.out) hη k
    have hW : LocallyIntegrable W := hLoc.continuous_mul hw
    have hWzero : ∀ᵐ s ∂(volume : Measure ℝ), W s = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hW
      intro g hg hgc
      obtain ⟨x, hx⟩ := exists_scalarStripCrossing_mode_forcing ha hπ hδ k g hg hgc 4 (by norm_num)
      let f (s : ℝ) := g s * Real.exp (δ * |s|)
      have heq : (∫ z, ⟪η z, D x z⟫ ∂ν) = ∫ z, f z.1 * scalarStripModeProbe k η z ∂ν := by
        apply integral_congr_ae
        filter_upwards [hx] with z hz
        change (D x : Point → ℂ) z = Real.exp (δ * |z.1|) • scalarStripModeField k g z at hz
        rw [hz, real_inner_smul_right, real_inner_scalarStripModeField_eq k g (η : Point → ℂ) z]
        ring
      calc
        (∫ s, g s • W s) = ∫ s, f s * scalarStripModeSlice k η s := by
          apply integral_congr_ae
          exact ae_of_all _ fun s ↦ by dsimp only [W, f, smul_eq_mul]; ring
        _ = ∫ z, f z.1 * scalarStripModeProbe k η z ∂ν :=
          (integral_mul_scalarStripModeSlice (p := q43) (q := 4) hη k f (hg.continuous.mul hw)
            hgc.mul_right).symm
        _ = 0 := heq.symm.trans (hAnn x)
    filter_upwards [hWzero] with s hs
    exact (mul_eq_zero.mp hs).resolve_left (Real.exp_ne_zero _)
  apply Lp.ext
  exact (ae_eq_zero_of_scalarStripModeSlice_eq_zero (show 1 ≤ q43 from Fact.out) hη hProbe).trans
    (Lp.coeFn_zero ℂ q43 ν).symm

end JainFirst.Native.StripAnalysis

