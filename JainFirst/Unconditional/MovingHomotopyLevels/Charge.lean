module

public import JainFirst.Unconditional.MovingHomotopyLevels.Mass
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Concentration gives an immediate charge. Without concentration a positive limit energy charges some bounded window by monotone exhaustion. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

theorem shifted_finite
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)) (c : ℕ → ℝ)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c n,0))) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn e W := by
  let f (n : ℕ) (q : R2) := continuationDensity (D n) (u n).map (q + (c n,0))
  have hi (n : ℕ) : IntegrableOn (f n) W :=
    ((continuationShift_measurePreserving (c n)).integrableOn_image
      (Homeomorph.addRight (c n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u n)).mono_set
        (shiftedContinuationWindow_subset_closedStrip (c n) hWS))
  have hpos (n : ℕ) : 0 ≤ᵐ[volume.restrict W] f n := by
    refine (ae_restrict_iff' hW).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
    have hh : q.2 ∈ Ioo (0 : ℝ) 1 := hq hqW
    apply (u n).density_nonneg
    change q.2 + 0 ∈ Ioo (0 : ℝ) 1
    simpa only [add_zero] using hh
  have hePos : 0 ≤ᵐ[volume.restrict W] e := by
    filter_upwards [hlim, ae_all_iff.2 hpos] with q hq hn
    exact ge_of_tendsto hq (Eventually.of_forall hn)
  have hfMass (n : ℕ) : (∫⁻ q in W, ENNReal.ofReal (f n q)) =
      ENNReal.ofReal (∫ q in shiftedContinuationWindow (c n) W,
        continuationDensity (D n) (u n).map q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hpos n)]
    exact congrArg ENNReal.ofReal (shiftedContinuationWindow_integral (u n) (c n) W)
  have hFatou : (∫⁻ q in W, ENNReal.ofReal (e q)) ≤
      liminf (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q)) atTop := by
    calc
      _ = ∫⁻ q in W, liminf (fun n ↦ ENNReal.ofReal (f n q)) atTop := lintegral_congr_ae (by
        filter_upwards [hlim] with q hq
        exact (ENNReal.tendsto_ofReal hq).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable)
  have hUpper : liminf (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q)) atTop ≤
      ENNReal.ofReal B := by
    refine liminf_le_of_frequently_le' ((hB.mono fun n hn ↦ ?_).frequently)
    rw [hfMass n]
    exact ENNReal.ofReal_le_ofReal ((continuation_window_energy_le (u n)
      (shiftedContinuationWindow_subset_closedStrip (c n) hWS)).trans hn)
  have he := (lintegral_ofReal_ne_top_iff_integrable
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).aestronglyMeasurable) hlim)
    hePos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFatou.trans hUpper))
  exact he

theorem pay_concentration (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {χ δ : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ} {z : R2} (hχ : χ ≤ δ)
    (hConc : ∀ᶠ n in atTop, δ ≤ ∫ q in relativeBall z 1,
      continuationDensity (D (σ n)) (u (σ n)).map (q + (a n,0))) :
    Pays u χ σ a := by
  let W := relativeBall z 1
  refine ⟨W,|z.1|+1,measurableSet_ball.inter
    (isClosed_Icc.preimage continuous_snd).measurableSet,inter_subset_right,?_,?_⟩
  · intro q hq
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    calc |q.1| = |(q.1 - z.1) + z.1| := by rw [sub_add_cancel]
      _ ≤ |q.1 - z.1| + |z.1| := abs_add_le _ _
      _ ≤ |z.1| + 1 := by linarith [hd.1]
  exact hConc.mono fun _ h ↦ hχ.trans h

theorem pay_energy (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {ρ : R2 → ℝ} (hρ : IntegrableOn ρ closedStrip)
    {η : ℝ} (hEnergy : η < ∫ z in closedStrip, ρ z)
    (hMass : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      Tendsto (fun n ↦ ∫ q in W, continuationDensity (D (σ n)) (u (σ n)).map (q+(a n,0)))
        atTop (𝓝 (∫ z in W, ρ z))) :
    Pays u η σ a := by
  let R (n : ℕ) := (n : ℝ) + 1
  let W (n : ℕ) := Icc (-R n) (R n) ×ˢ Icc (0 : ℝ) 1
  have hw (n : ℕ) : W n ⊆ closedStrip := fun _ h ↦ h.2
  have hW : (⋃ n, W n) = closedStrip := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hw n hn
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
      have h := abs_le.1 (hn.le.trans (le_add_of_nonneg_right zero_le_one) : |z.1| ≤ R n)
      exact mem_iUnion.2 ⟨n,h,hz⟩
  have hMono : Monotone W := by
    intro m n hmn
    have hmn' : R m ≤ R n := add_le_add_left (Nat.cast_le.2 hmn) _
    exact prod_mono (Icc_subset_Icc (neg_le_neg hmn') hmn') Subset.rfl
  have hT : Tendsto (fun n ↦ ∫ z in W n, ρ z) atTop (𝓝 (∫ z in closedStrip, ρ z)) := by
    have h := tendsto_setIntegral_of_monotone
      (fun _ ↦ measurableSet_Icc.prod measurableSet_Icc) hMono (hW.symm ▸ hρ)
    rwa [hW] at h
  obtain ⟨n, hn⟩ := (hT.eventually (lt_mem_nhds hEnergy)).exists
  have hK : IsCompact (W n) := isCompact_Icc.prod isCompact_Icc
  refine ⟨W n,R n,hK.measurableSet,hw n,fun _ h ↦ abs_le.2 h.1,?_⟩
  exact ((hMass (W n) hK (hw n)).eventually (lt_mem_nhds hn)).mono fun _ h ↦ h.le


end JainFirst.Unconditional.MovingHomotopyLevels
