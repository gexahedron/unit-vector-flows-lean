module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Longitudinal first jets from two derivatives on the closed strip

The horizontal derivative ignores a smooth function of strip time.
Its own first derivative is bounded by the norm of the genuine second
derivative within the original closed strip.
-/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

/-- The genuine longitudinal derivative, with a closed-strip domain. -/
@[expose] def stripLongitudinal (f : Point → V) (z : Point) : V :=
  fderivWithin ℝ f closedStrip z ds

theorem norm_stripLongitudinal_le_firstJet (f : Point → V) {z : Point} (hz : z ∈ closedStrip) :
    ‖stripLongitudinal f z‖ ≤ ‖iteratedFDerivWithin ℝ 1 f closedStrip z‖ := by
  rw [norm_iteratedFDerivWithin_one f (uniqueDiffOn_closedStrip z hz)]
  exact (by simpa [stripLongitudinal, Prod.norm_def] using (fderivWithin ℝ f closedStrip z).le_opNorm ds)

/-- The derivative of the longitudinal derivative is controlled by the
true second derivative in the same closed-strip norm. -/
theorem norm_fderivWithin_stripLongitudinal_le_secondJet
    {f : Point → V} (hf : ContDiffOn ℝ 2 f closedStrip) {z : Point} (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ (stripLongitudinal f) closedStrip z‖ ≤ ‖iteratedFDerivWithin ℝ 2 f closedStrip z‖ := by
  let D := fderivWithin ℝ f closedStrip
  let D' := fderivWithin ℝ D closedStrip z
  have hD : DifferentiableWithinAt ℝ D closedStrip z :=
    ((hf.fderivWithin (m := 1) uniqueDiffOn_closedStrip (by norm_num)).differentiableOn one_ne_zero) z hz
  have hsum := (hD.hasFDerivWithinAt.clm_apply
    (hasFDerivAt_const ds z).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)
  change fderivWithin ℝ (stripLongitudinal f) closedStrip z = _ at hsum
  rw [ContinuousLinearMap.comp_zero, zero_add] at hsum
  have hNorm : ‖D'‖ = ‖iteratedFDerivWithin ℝ 2 f closedStrip z‖ :=
    (norm_iteratedFDerivWithin_one D (uniqueDiffOn_closedStrip z hz)).symm.trans
      (norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_closedStrip hz)
  rw [hsum, ← hNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D')
  intro a
  have h : ‖D' a ds‖ ≤ ‖D' a‖ := by simpa [Prod.norm_def] using (D' a).le_opNorm ds
  exact h.trans (D'.le_opNorm a)

/-- A smooth time-only term has zero longitudinal derivative, including
at the two original boundary lines. -/
theorem stripLongitudinal_sub_snd_eq (f : Point → V) (g : ℝ → V)
    (hf : DifferentiableOn ℝ f closedStrip) (hg : DifferentiableOn ℝ g (Icc (0 : ℝ) 1)) :
    EqOn (stripLongitudinal (fun z ↦ f z - g z.2)) (stripLongitudinal f) closedStrip := by
  intro z hz
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D := fderivWithin ℝ g (Icc (0 : ℝ) 1) z.2
  have hG : HasFDerivWithinAt (g ∘ Prod.snd) (D.comp L) closedStrip z :=
    (hg z.2 hz).hasFDerivWithinAt.comp z hasFDerivAt_snd.hasFDerivWithinAt (fun _ h ↦ h)
  have hD := ((hf z hz).hasFDerivWithinAt.sub hG).fderivWithin (uniqueDiffOn_closedStrip z hz)
  change stripLongitudinal (fun z ↦ f z - g z.2) z = _
  unfold stripLongitudinal
  rw [show fderivWithin ℝ (fun z ↦ f z - g z.2) closedStrip z =
    fderivWithin ℝ f closedStrip z - D.comp L from hD]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, L]
  rw [show (ContinuousLinearMap.snd ℝ ℝ ℝ) ds = 0 from rfl, map_zero, sub_zero]

/-- The two horizontal coordinate values bound the norm of a linear map
on the cylinder's actual product norm. -/
theorem norm_plane_linearMap_le_directions (D : Point →L[ℝ] V) :
    ‖D‖ ≤ ‖D ds‖ + ‖D dt‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have h : z.1 • ds + z.2 • dt = z := by ext <;> simp
  have h₀ : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₁ : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  calc
    ‖D z‖ = ‖D (z.1 • ds + z.2 • dt)‖ := congrArg (fun a : Point ↦ ‖D a‖) h.symm
    _ = ‖z.1 • D ds + z.2 • D dt‖ := by rw [map_add, map_smul, map_smul]
    _ ≤ ‖z.1‖ * ‖D ds‖ + ‖z.2‖ * ‖D dt‖ := by
      simpa only [norm_smul] using norm_add_le (z.1 • D ds) (z.2 • D dt)
    _ ≤ ‖z‖ * ‖D ds‖ + ‖z‖ * ‖D dt‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    _ = (‖D ds‖ + ‖D dt‖) * ‖z‖ := by ring

/-- Bound the native unweighted first jet by the field norm and the
operator norm of its within-strip derivative. -/
theorem norm_strip_unweightedJet_le (f : Point → V) (z : Point) :
    ‖(f z, fderivWithin ℝ f closedStrip z ds, fderivWithin ℝ f closedStrip z dt)‖ ≤
      ‖f z‖ + ‖fderivWithin ℝ f closedStrip z‖ := by
  let D := fderivWithin ℝ f closedStrip z
  have h₀ : ‖D ds‖ ≤ ‖D‖ := by simpa [Prod.norm_def] using D.le_opNorm ds
  have h₁ : ‖D dt‖ ≤ ‖D‖ := by simpa [Prod.norm_def] using D.le_opNorm dt
  simp only [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    ((max_le h₀ h₁).trans (le_add_of_nonneg_left (norm_nonneg _)))

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual product rule bounds the first derivative of a linear
reader applied to a longitudinal vector. -/
theorem norm_fderivWithin_closedStrip_clm_apply_le
    {R : Point → V →L[ℝ] W} {g : Point → V} {z : Point} (hz : z ∈ closedStrip)
    (hR : DifferentiableWithinAt ℝ R closedStrip z) (hg : DifferentiableWithinAt ℝ g closedStrip z) :
    ‖fderivWithin ℝ (fun w ↦ R w (g w)) closedStrip z‖ ≤
      ‖R z‖ * ‖fderivWithin ℝ g closedStrip z‖ +
        ‖fderivWithin ℝ R closedStrip z‖ * ‖g z‖ := by
  let D := fderivWithin ℝ g closedStrip z
  let A := fderivWithin ℝ R closedStrip z
  rw [(hR.hasFDerivWithinAt.clm_apply hg.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖R z (D a) + A a (g z)‖ ≤ (‖R z‖ * ‖D‖ + ‖A‖ * ‖g z‖) * ‖a‖
  calc
    _ ≤ ‖R z (D a)‖ + ‖A a (g z)‖ := norm_add_le _ _
    _ ≤ ‖R z‖ * (‖D‖ * ‖a‖) + (‖A‖ * ‖a‖) * ‖g z‖ :=
      add_le_add (((R z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (D.le_opNorm a) (norm_nonneg _)))
        (((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm a) (norm_nonneg _)))
    _ = _ := by ring

end JainFirst.Native.StripAnalysis

