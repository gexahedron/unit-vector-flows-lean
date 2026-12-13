module

public import JainFirst.Unconditional.MovingHomotopyLevels.Footprint
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all JainFirst.StripCompactnessRescaling

/-!
# Original quarter-ball mass bounded by the true radius-two footprint

PRIVATE SOURCE ONLY; compiler and both literal Std3 guards are UNRUN.
Public project pin: 987f220b4b91eb3f6b2aa2e629ee999781914e74.
Mathlib pin: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The disc is the original Complex radius-two footprint read in real
coordinates. The physical source has the original product norm and
Lebesgue measure. Only longitudinal translations occur. No target
density, equation, datum, chart, clock or source norm is substituted.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingQuarterBallMass

open JainFirst.Floer
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "R2" => ℝ × ℝ
local notation "L" => Complex.equivRealProdCLM

/-- The actual physical quarter-ball clipped to the strip lies in the
original radius-two disc shifted only to its longitudinal coordinate. -/
theorem original_quarterBall_subset_shifted_disc (z : R2) :
    relativeBall z (1/4) ⊆ shiftedContinuationWindow z.1 disc := by
  intro q hq
  let y : R2 := q - (z.1,0)
  have hre : ((L).symm y).re = q.1 - z.1 := by
    simp [Complex.equivRealProdCLM_symm_apply,y]
  have him : ((L).symm y).im = q.2 := by
    simp [Complex.equivRealProdCLM_symm_apply,y]
  have hd := mem_ball.1 hq.1
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hd
  have hy : |q.2| ≤ 1 := by
    rw [abs_of_nonneg hq.2.1]
    exact hq.2.2
  have hnorm : ‖(L).symm y‖ ≤ (2 : ℝ) := by
    calc
      _ ≤ |((L).symm y).re| + |((L).symm y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |q.1-z.1| + |q.2| := by rw [hre,him]
      _ ≤ 2 := by linarith [hd.1]
  refine ⟨y,?_,?_⟩
  · refine ⟨(L).symm y,?_,ContinuousLinearEquiv.apply_symm_apply L y⟩
    constructor
    · have hqRail : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1,hq.2.2⟩
      simpa only [StripCompactness.complexStrip, Set.mem_ofPred_eq, him] using hqRail
    · simpa only [mem_closedBall,dist_zero_right] using hnorm
  · exact sub_add_cancel q (z.1,0)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M}
  {input output : ℕ → C(ChordInterval, M)}

/-- Original native density on the clipped quarter-ball is bounded by
the authentic footprint mass at a + z.1, in literal physical volume. -/
theorem original_quarterBall_mass_le_shifted_native_footprint
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    (n : ℕ) (a : ℝ) (z : R2) :
    (∫ q in relativeBall z (1/4),
      continuationDensity (D n) (u n).map (q + (a,0))) ≤
      mass u n (a + z.1) := by
  have hS : shiftedContinuationWindow a (relativeBall z (1/4)) ⊆
      shiftedContinuationWindow (a+z.1) disc := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,he⟩ := original_quarterBall_subset_shifted_disc z hq
    refine ⟨r,hr,?_⟩
    rw [← he]
    ext <;> simp; ring
  have hBig : MeasurableSet (shiftedContinuationWindow (a+z.1) disc) :=
    shiftedContinuationWindow_measurable _ disc_compact.measurableSet
  have hBigS : shiftedContinuationWindow (a+z.1) disc ⊆ closedStrip :=
    shiftedContinuationWindow_subset_closedStrip _ disc_strip
  have hInt := (continuationDensity_integrable_closed (u n)).mono_set hBigS
  have hPos : 0 ≤ᵐ[volume.restrict (shiftedContinuationWindow (a+z.1) disc)]
      continuationDensity (D n) (u n).map := by
    refine (ae_restrict_iff' hBig).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hBigS] with q hq hqBig
    exact (u n).density_nonneg (hq hqBig)
  calc
    _ = ∫ q in shiftedContinuationWindow a (relativeBall z (1/4)),
        continuationDensity (D n) (u n).map q :=
      shiftedContinuationWindow_integral (u n) a _
    _ ≤ ∫ q in shiftedContinuationWindow (a+z.1) disc,
        continuationDensity (D n) (u n).map q :=
      setIntegral_mono_set hInt hPos (Eventually.of_forall hS)
    _ = mass u n (a+z.1) := by
      simpa only [mass] using
        (shiftedContinuationWindow_integral (u n) (a+z.1) disc).symm

end JainFirst.Private.OriginalMovingQuarterBallMass

/-- info: 'JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_subset_shifted_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_subset_shifted_disc

/-- info: 'JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_mass_le_shifted_native_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_mass_le_shifted_native_footprint
