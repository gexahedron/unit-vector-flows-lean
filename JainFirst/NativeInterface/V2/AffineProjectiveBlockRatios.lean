module

public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import JainFirst.NativeInterface.V2.AffineRealMarkSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The angular block cutoffs admit smooth projective expressions
in pulled-back disc marks, including exterior marks at the output. -/

open Complex
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

namespace ProjectiveBlock

def numerator (u : ℂ) : ℂ := I * (1 + u)

def denominator (u : ℂ) : ℂ := 1 - u

def radialDiff (w u : ℂ) : ℂ := w * denominator u - numerator u

def markDiff (u v : ℂ) : ℂ := numerator v * denominator u - numerator u * denominator v

/-- The squared width to point-radius ratio. -/
def widthRatio (w u v : ℂ) : ℝ :=
  normSq (markDiff u v) / (normSq (radialDiff w u) * normSq (denominator v))

/-- The squared point-radius to exterior gap ratio, using the block's first mark. -/
def exteriorRatio (w u v : ℂ) : ℝ :=
  normSq (radialDiff w u) * normSq (denominator v) / normSq (markDiff u v)

theorem markDiff_eq (u v : ℂ) : markDiff u v = 2 * I * (v-u) := by
  unfold markDiff numerator denominator
  ring

theorem markDiff_ne {u v : ℂ} (h : u ≠ v) : markDiff u v ≠ 0 := by
  rw [markDiff_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr h.symm)

private theorem denominator_real_ne (x : ℝ) : denominator (realBoundaryPoint x) ≠ 0 :=
  sub_ne_zero.mpr (realBoundaryPoint_ne_one x).symm

private theorem numerator_real (x : ℝ) :
    numerator (realBoundaryPoint x) = (x : ℂ) * denominator (realBoundaryPoint x) := by
  have h := inverseCayley_cayley (z := (x : ℂ)) (by simp)
  exact (div_eq_iff (denominator_real_ne x)).mp h

theorem radialDiff_real (w : ℂ) (x : ℝ) :
    radialDiff w (realBoundaryPoint x) = (w - (x : ℂ)) * denominator (realBoundaryPoint x) := by
  rw [radialDiff,numerator_real,sub_mul]

theorem markDiff_real (x y : ℝ) :
    markDiff (realBoundaryPoint x) (realBoundaryPoint y) =
      (y - x : ℝ) * (denominator (realBoundaryPoint x) * denominator (realBoundaryPoint y)) := by
  rw [markDiff,numerator_real,numerator_real,Complex.ofReal_sub]
  ring

private theorem normSq_real (x : ℝ) : normSq (x : ℂ) = x ^ 2 := by
  rw [normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem normSq_ne {z : ℂ} (hz : z ≠ 0) : normSq z ≠ 0 := by
  rw [normSq_eq_norm_sq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)

theorem widthRatio_real (w : ℂ) (x y : ℝ) (hw : w ≠ (x : ℂ)) :
    widthRatio w (realBoundaryPoint x) (realBoundaryPoint y) =
      (y - x)^2 / normSq (w - (x : ℂ)) := by
  rw [widthRatio,markDiff_real,radialDiff_real,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_mul,normSq_real]
  field_simp [normSq_ne (sub_ne_zero.mpr hw),normSq_ne (denominator_real_ne x),
    normSq_ne (denominator_real_ne y)]

theorem exteriorRatio_real (w : ℂ) (x y : ℝ) (hxy : x ≠ y) :
    exteriorRatio w (realBoundaryPoint x) (realBoundaryPoint y) =
      normSq (w - (x : ℂ)) / (y - x)^2 := by
  rw [exteriorRatio,markDiff_real,radialDiff_real,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_mul,normSq_real]
  field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hxy.symm),normSq_ne (denominator_real_ne x),
    normSq_ne (denominator_real_ne y)]

/-- At an escaped exterior mark the smooth cutoff argument is exactly zero. -/
theorem exteriorRatio_output (w u : ℂ) : exteriorRatio w u 1 = 0 := by
  simp [exteriorRatio,denominator]

theorem contDiff_normSq : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
  have he : (fun w : ℂ ↦ reCLM w * reCLM w + imCLM w * imCLM w) = normSq := by
    funext w
    simp only [normSq_apply,reCLM_apply,imCLM_apply]
  rw [← he]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

private theorem contDiff_radialDiff : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ radialDiff p.1 p.2) := by
  unfold radialDiff denominator numerator
  fun_prop

private theorem contDiff_markDiff : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ markDiff p.1 p.2) := by
  simp only [markDiff_eq]
  fun_prop

private theorem contDiff_denominator : ContDiff ℝ ∞ denominator := by
  unfold denominator
  fun_prop

theorem contDiffAt_widthRatio {p : ℂ × ℂ × ℂ} (h : radialDiff p.1 p.2.1 ≠ 0)
    (hv : p.2.2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ widthRatio q.1 q.2.1 q.2.2) p := by
  have hr : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (radialDiff q.1 q.2.1)) :=
    contDiff_normSq.comp (contDiff_radialDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hm : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (markDiff q.2.1 q.2.2)) :=
    contDiff_normSq.comp (contDiff_markDiff.comp contDiff_snd)
  have hv' : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (denominator q.2.2)) :=
    contDiff_normSq.comp (contDiff_denominator.comp (contDiff_snd.comp contDiff_snd))
  exact hm.contDiffAt.div (hr.mul hv').contDiffAt
    (mul_ne_zero (normSq_ne h) (normSq_ne (sub_ne_zero.mpr hv.symm)))

theorem contDiffAt_exteriorRatio {p : ℂ × ℂ × ℂ} (h : p.2.1 ≠ p.2.2) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ exteriorRatio q.1 q.2.1 q.2.2) p := by
  have hr : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (radialDiff q.1 q.2.1)) :=
    contDiff_normSq.comp (contDiff_radialDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hm : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (markDiff q.2.1 q.2.2)) :=
    contDiff_normSq.comp (contDiff_markDiff.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun q : ℂ × ℂ × ℂ ↦ normSq (denominator q.2.2)) :=
    contDiff_normSq.comp (contDiff_denominator.comp (contDiff_snd.comp contDiff_snd))
  exact (hr.mul hv).contDiffAt.div hm.contDiffAt (normSq_ne (markDiff_ne h))

end ProjectiveBlock

end JainFirst.NativeInterface.V2
