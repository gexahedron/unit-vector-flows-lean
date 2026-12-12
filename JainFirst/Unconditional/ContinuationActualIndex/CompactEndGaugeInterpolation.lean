module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Interpolating the full paths of two based end gauges

The construction keeps every transverse time on both ends.  Its scalar source
clock is auxiliary: it does not change a continuation datum or its parameters.
The paths need smoothness only on the closed transverse interval.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

/-- The auxiliary source clock, constant on both tails. -/
def clock (s : ℝ) : ℝ := Real.smoothTransition s

/-- The transverse time used on the left end path. -/
def leftTime (z : Point) : ℝ := (1 - clock z.1) * z.2

/-- The transverse time used on the right end path. -/
def rightTime (z : Point) : ℝ := clock z.1 * z.2

/-- The plus path acts first, then the minus path. -/
def gauge (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) : E ≃L[ℝ] E :=
  (g true (rightTime z)).trans (g false (leftTime z))

/-- The actual endomorphism field of the interpolating gauge. -/
def map (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) : E →L[ℝ] E :=
  (gauge g z).toContinuousLinearMap

/-- Its literal pointwise inverse, with the opposite composition order. -/
def invMap (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) : E →L[ℝ] E :=
  (gauge g z).symm.toContinuousLinearMap

theorem leftTime_mem (z : Point) (hz : z.2 ∈ Width) : leftTime z ∈ Width := by
  have h0 := Real.smoothTransition.nonneg z.1
  have h1 := Real.smoothTransition.le_one z.1
  have ha : 0 ≤ 1 - clock z.1 := by simpa [clock] using sub_nonneg.mpr h1
  have hb : 1 - clock z.1 ≤ 1 := by dsimp [clock]; linarith
  refine ⟨mul_nonneg ha hz.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left hz.2 ha).trans (by simpa using hb)

theorem rightTime_mem (z : Point) (hz : z.2 ∈ Width) : rightTime z ∈ Width := by
  have h0 : 0 ≤ clock z.1 := Real.smoothTransition.nonneg z.1
  have h1 : clock z.1 ≤ 1 := Real.smoothTransition.le_one z.1
  refine ⟨mul_nonneg h0 hz.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left hz.2 h0).trans (by simpa using h1)

theorem leftTime_contDiff : ContDiff ℝ ∞ leftTime := by
  have hc : ContDiff ℝ ∞ (fun z : Point ↦ clock z.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact (contDiff_const.sub hc).mul contDiff_snd

theorem rightTime_contDiff : ContDiff ℝ ∞ rightTime := by
  have hc : ContDiff ℝ ∞ (fun z : Point ↦ clock z.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact hc.mul contDiff_snd

theorem map_apply (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) (v : E) :
    map g z v = g false (leftTime z) (g true (rightTime z) v) := rfl

theorem invMap_map (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) (v : E) :
    invMap g z (map g z v) = v :=
  (gauge g z).symm_apply_apply v

theorem map_invMap (g : Bool → ℝ → E ≃L[ℝ] E) (z : Point) (v : E) :
    map g z (invMap g z v) = v :=
  (gauge g z).apply_symm_apply v

/-- Full left-end agreement, for every transverse time. -/
theorem gauge_of_nonpos (g : Bool → ℝ → E ≃L[ℝ] E)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ E)
    (s : ℝ) (hs : s ≤ 0) (t : ℝ) : gauge g (s,t) = g false t := by
  ext v
  simp [gauge, leftTime, rightTime, clock, Real.smoothTransition.zero_of_nonpos hs, hzero]

/-- Full right-end agreement, for every transverse time. -/
theorem gauge_of_one_le (g : Bool → ℝ → E ≃L[ℝ] E)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ E)
    (s : ℝ) (hs : 1 ≤ s) (t : ℝ) : gauge g (s,t) = g true t := by
  ext v
  simp [gauge, leftTime, rightTime, clock, Real.smoothTransition.one_of_one_le hs, hzero]

/-- The interpolation is the identity on the complete lower source edge. -/
theorem gauge_at_lower_edge (g : Bool → ℝ → E ≃L[ℝ] E)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ E) (s : ℝ) :
    gauge g (s,0) = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  simp [gauge, leftTime, rightTime, hzero]

/-- Smoothness uses the real closed-strip domain, not an extension of the paths. -/
theorem map_contDiffOn (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width) :
    ContDiffOn ℝ ∞ (map g) {z : Point | z.2 ∈ Width} := by
  have hl := (hg false).comp (leftTime_contDiff.contDiffOn (s := {z : Point | z.2 ∈ Width}))
    (fun z (hz : z.2 ∈ Width) ↦ leftTime_mem z hz)
  have hr := (hg true).comp (rightTime_contDiff.contDiffOn (s := {z : Point | z.2 ∈ Width}))
    (fun z (hz : z.2 ∈ Width) ↦ rightTime_mem z hz)
  change ContDiffOn ℝ ∞
    (fun z : Point ↦ ((g false (leftTime z)).toContinuousLinearMap).comp
      (g true (rightTime z)).toContinuousLinearMap) _
  exact hl.clm_comp hr

/-- The inverse field has the same smoothness on the identical strip. -/
theorem invMap_contDiffOn (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width) :
    ContDiffOn ℝ ∞ (invMap g) {z : Point | z.2 ∈ Width} := by
  have hl := (hg false).comp (leftTime_contDiff.contDiffOn (s := {z : Point | z.2 ∈ Width}))
    (fun z (hz : z.2 ∈ Width) ↦ leftTime_mem z hz)
  have hr := (hg true).comp (rightTime_contDiff.contDiffOn (s := {z : Point | z.2 ∈ Width}))
    (fun z (hz : z.2 ∈ Width) ↦ rightTime_mem z hz)
  change ContDiffOn ℝ ∞
    (fun z : Point ↦ ((g true (rightTime z)).symm.toContinuousLinearMap).comp
      (g false (leftTime z)).symm.toContinuousLinearMap) _
  exact hr.clm_comp hl

/-- Any common preserved form is retained literally by the product gauge. -/
theorem map_preserves {F : Type*} (form : E → E → F)
    (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d t, t ∈ Width → ∀ v w, form (g d t v) (g d t w) = form v w)
    (z : Point) (hz : z.2 ∈ Width) (v w : E) :
    form (map g z v) (map g z w) = form v w := by
  rw [map_apply, map_apply, hg false _ (leftTime_mem z hz), hg true _ (rightTime_mem z hz)]

/-- The inverse preserves that same form, rather than a reselected form. -/
theorem invMap_preserves {F : Type*} (form : E → E → F)
    (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d t, t ∈ Width → ∀ v w, form (g d t v) (g d t w) = form v w)
    (z : Point) (hz : z.2 ∈ Width) (v w : E) :
    form (invMap g z v) (invMap g z w) = form v w := by
  have h := map_preserves form g hg z hz (invMap g z v) (invMap g z w)
  simpa only [map_invMap] using h.symm

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
