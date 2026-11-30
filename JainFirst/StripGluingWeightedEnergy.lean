module

public import JainFirst.Floer.V4.PinnedEnds
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import all JainFirst.Floer.V4.PinnedEnds

/-!
# Finite energy from the pinned growing end weights

The V4 multiplier is `exp (δ |s|)` on both ends. Its inverse belongs to every strip `Lᵖ`
space for positive `δ`. Hölder therefore sends weighted `L⁴` readings to unweighted `L²`
readings on every measurable part of the strip, including half-strip ends. In particular,
their squared norms are integrable. This uses the prescribed weight sign and does not
construct a Fredholm realization or assert elliptic regularity of a weak zero.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open JainFirst.Floer.V4
open scoped ENNReal

namespace JainFirst.StripGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inverse of the pinned growing end multiplier lies in every strip `Lᵖ` space. -/
theorem memLp_inverse_pinnedEndMultiplier {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ × ℝ ↦ (sobolevEndMultiplier δ z)⁻¹) p stripMeasure := by
  rw [stripMeasure_eq_prod]
  simpa only [sobolevEndMultiplier, Real.exp_neg, Function.comp_def] using
    (memLp_exp_neg_mul_abs hδ p).comp_fst (volume.restrict (Icc (0 : ℝ) 1))

/-- Weighted `L⁴` control with the actual V4 growth multiplier implies unweighted `L²`
control on any part of the strip. No finite-volume assumption on that part is used. -/
theorem memLp_two_of_pinned_weight {δ : ℝ} (hδ : 0 < δ) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1) {f : ℝ × ℝ → V}
    (hf : MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) 4 (volume.restrict S)) :
    MemLp f 2 (volume.restrict S) := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hi := (memLp_inverse_pinnedEndMultiplier hδ 4).mono_measure
    (Measure.restrict_mono hS le_rfl)
  have hm : MemLp ((fun z ↦ (sobolevEndMultiplier δ z)⁻¹) •
      (fun z ↦ sobolevEndMultiplier δ z • f z)) 2 (volume.restrict S) := hi.smul hf
  have heq : ((fun z ↦ (sobolevEndMultiplier δ z)⁻¹) •
      (fun z ↦ sobolevEndMultiplier δ z • f z)) = f := by
    funext z
    change (sobolevEndMultiplier δ z)⁻¹ • (sobolevEndMultiplier δ z • f z) = f z
    simp only [smul_smul,
      inv_mul_cancel₀ (sobolevEndMultiplier_pos δ z).ne', one_smul]
  rwa [heq] at hm

/-- The squared norm of a pinned weighted `L⁴` reading is integrable, as required for the
energy of derivatives on an end. -/
theorem integrable_sq_norm_of_pinned_weight {δ : ℝ} (hδ : 0 < δ)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1) {f : ℝ × ℝ → V}
    (hf : MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) 4 (volume.restrict S)) :
    Integrable (fun z ↦ ‖f z‖ ^ 2) (volume.restrict S) :=
  (memLp_two_of_pinned_weight hδ hS hf).integrable_norm_pow two_ne_zero

/-- A measurable density dominated by the square of a pinned weighted reading is
integrable. Uniform frame and metric bounds can be supplied through `hbound`. -/
theorem integrable_density_of_pinned_weight {δ : ℝ} (hδ : 0 < δ)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1) {f : ℝ × ℝ → V}
    (hf : MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) 4 (volume.restrict S))
    {e : ℝ × ℝ → ℝ} (he : AEStronglyMeasurable e (volume.restrict S)) {C : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict S, ‖e z‖ ≤ C * ‖f z‖ ^ 2) :
    Integrable e (volume.restrict S) :=
  ((integrable_sq_norm_of_pinned_weight hδ hS hf).const_mul C).mono' he hbound

end JainFirst.StripGluing
