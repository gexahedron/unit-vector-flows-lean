module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Normalizing one autonomous end of a continuation breaking

The original end phase supplies a continuous small return in the compact-open
topology on the physical strip.  The return changes only the end centre.  It
does not translate the central continuation map or choose another end strip.

The negative and positive formulas retain the signs of the original physical
readbacks, and preserve convergence to the same autonomous representative.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)

variable {M : Type} [TopologicalSpace M]

/-- Physical translation in the original end-position sign convention. -/
def physicalTranslate (q : ℝ) (m : C(Point, M)) : C(Point, M) :=
  ⟨fun z ↦ m (z - (q, 0)), m.continuous.comp (continuous_id.sub continuous_const)⟩

@[simp] theorem physicalTranslate_apply (q : ℝ) (m : C(Point, M)) (z : Point) :
    physicalTranslate q m z = m (z - (q, 0)) := rfl

@[simp] theorem physicalTranslate_zero (m : C(Point, M)) : physicalTranslate 0 m = m := by
  ext z
  change m (z - (0 : Point)) = m z
  rw [sub_zero]

@[simp] theorem physicalTranslate_add (q r : ℝ) (m : C(Point, M)) :
    physicalTranslate q (physicalTranslate r m) = physicalTranslate (q + r) m := by
  ext z
  change m ((z - (q, 0)) - (r, 0)) = m (z - (q + r, 0))
  congr 1
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Physical translation is jointly continuous for compact-open maps. -/
theorem continuous_physicalTranslate :
    Continuous (fun p : ℝ × C(Point, M) ↦ physicalTranslate p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    (continuous_snd.sub (continuous_fst.fst.prodMk continuous_const)))

/-- A vanishing end-centre adjustment preserves the given physical profile. -/
theorem tendsto_physicalTranslate_of_small_shift
    {u : C(Point, M)} {m : ℕ → C(Point, M)} {q : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n ↦ physicalTranslate (q n) (m n)) atTop (𝓝 u) := by
  have h := continuous_physicalTranslate.continuousAt.tendsto.comp (hq.prodMk_nhds hm)
  simpa only [Function.comp_def, physicalTranslate_zero] using h

/-- A continuous return for the supplied phase and its original representative.
This is the analytic input; neither normalized necks nor a different phase are
included in it. -/
def HasContinuousPhaseReturn (u : C(Point, M))
    (domain : Set C(Point, M)) (phase : C(Point, M) → ℝ) : Prop :=
  ∃ U : Set C(Point, M), IsOpen U ∧ u ∈ U ∧
    ∃ shift : C(Point, M) → ℝ, ContinuousOn shift U ∧
      shift (u) = 0 ∧
      ∀ m ∈ U, physicalTranslate (shift m) m ∈ domain ∧
        phase (physicalTranslate (shift m) m) = 0

/-- The same continuous return gives shifts tending to zero for the given
sequence of physical profiles. -/
theorem exists_small_phase_returns
    {u : C(Point, M)} {domain : Set C(Point, M)} {phase : C(Point, M) → ℝ}
    (hReturn : HasContinuousPhaseReturn u domain phase)
    {m : ℕ → C(Point, M)}
    (hm : Tendsto m atTop (𝓝 (u))) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, physicalTranslate (q n) (m n) ∈ domain ∧
        phase (physicalTranslate (q n) (m n)) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (q n) (m n)) atTop
        (𝓝 (u)) := by
  obtain ⟨U, hU, huU, shift, hs, hs0, hRoot⟩ := hReturn
  let q : ℕ → ℝ := shift ∘ m
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [hs0] using
      (hs.continuousAt (hU.mem_nhds huU)).tendsto.comp hm
  refine ⟨q, hq, (hm.eventually (hU.mem_nhds huU)).mono (fun n hn ↦ hRoot (m n) hn), ?_⟩
  have h := continuous_physicalTranslate.continuousAt.tendsto.comp (hq.prodMk_nhds hm)
  simpa only [Function.comp_def, physicalTranslate_zero] using h

/-- Negative-end normalization.  The new neck reads the unchanged source map
at `s - R`, and differs from the magnitude of the given end centre by a
quantity tending to zero. -/
theorem exists_negative_normalized_necks_of_small_returns
    (w : ℕ → C(Point, M)) (u : C(Point, M)) (a : ℕ → ℝ)
    {domain : Set C(Point, M)} {phase : C(Point, M) → ℝ}
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hRoot : ∀ᶠ n in atTop,
      physicalTranslate (q n) (physicalTranslate (-a n) (w n)) ∈ domain ∧
      phase (physicalTranslate (q n) (physicalTranslate (-a n) (w n))) = 0)
    (ha : Tendsto a atTop atBot)
    (hProfile : Tendsto (fun n ↦ physicalTranslate (-a n) (w n)) atTop
      (𝓝 (u))) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧ physicalTranslate (R n) (w n) ∈ domain ∧
        phase (physicalTranslate (R n) (w n)) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (R n) (w n)) atTop
        (𝓝 (u)) := by
  have hNew := tendsto_physicalTranslate_of_small_shift hProfile hq
  let R (n : ℕ) := q n - a n
  have hR : Tendsto R atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [ha.eventually (eventually_le_atBot (-b - 1)),
      hq.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n han hqn
    dsimp [R]
    linarith
  have hError : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) := by
    apply hq.congr'
    filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ))] with n hn
    simp only [R, abs_of_nonpos hn]
    ring
  have hRead (n : ℕ) :
      physicalTranslate (q n) (physicalTranslate (-a n) (w n)) =
        physicalTranslate (R n) (w n) := by
    rw [physicalTranslate_add]
    congr 1
  refine ⟨R, hR, hError, ?_, ?_⟩
  · filter_upwards [hRoot, hR.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hpos
    exact ⟨hpos, hRead n ▸ hn⟩
  · simpa only [hRead] using hNew

/-- Positive-end normalization.  The new neck reads the unchanged source map
at `s + R`; the original autonomous representative and phase are retained. -/
theorem exists_positive_normalized_necks_of_small_returns
    (w : ℕ → C(Point, M)) (u : C(Point, M)) (a : ℕ → ℝ)
    {domain : Set C(Point, M)} {phase : C(Point, M) → ℝ}
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hRoot : ∀ᶠ n in atTop,
      physicalTranslate (q n) (physicalTranslate (-a n) (w n)) ∈ domain ∧
      phase (physicalTranslate (q n) (physicalTranslate (-a n) (w n))) = 0)
    (ha : Tendsto a atTop atTop)
    (hProfile : Tendsto (fun n ↦ physicalTranslate (-a n) (w n)) atTop
      (𝓝 (u))) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧ physicalTranslate (-R n) (w n) ∈ domain ∧
        phase (physicalTranslate (-R n) (w n)) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (-R n) (w n)) atTop
        (𝓝 (u)) := by
  have hNew := tendsto_physicalTranslate_of_small_shift hProfile hq
  let R (n : ℕ) := a n - q n
  have hR : Tendsto R atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [ha.eventually (eventually_ge_atTop (b + 1)),
      hq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n han hqn
    dsimp [R]
    linarith
  have hError : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) := by
    have hnq : Tendsto (fun n ↦ -q n) atTop (𝓝 0) := by
      simpa only [neg_zero] using hq.neg
    apply hnq.congr'
    filter_upwards [ha.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    simp only [R, abs_of_nonneg hn]
    ring
  have hRead (n : ℕ) :
      physicalTranslate (q n) (physicalTranslate (-a n) (w n)) =
        physicalTranslate (-R n) (w n) := by
    rw [physicalTranslate_add]
    congr 1
    dsimp [R]
    ring
  refine ⟨R, hR, hError, ?_, ?_⟩
  · filter_upwards [hRoot, hR.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hpos
    exact ⟨hpos, hRead n ▸ hn⟩
  · simpa only [hRead] using hNew

/-- The negative-end result applied to a continuous return for the same phase. -/
theorem exists_negative_normalized_necks
    (w : ℕ → C(Point, M)) (u : C(Point, M)) (a : ℕ → ℝ)
    {domain : Set C(Point, M)} {phase : C(Point, M) → ℝ}
    (hReturn : HasContinuousPhaseReturn u domain phase)
    (ha : Tendsto a atTop atBot)
    (hProfile : Tendsto (fun n ↦ physicalTranslate (-a n) (w n)) atTop (𝓝 u)) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧ physicalTranslate (R n) (w n) ∈ domain ∧
        phase (physicalTranslate (R n) (w n)) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (R n) (w n)) atTop (𝓝 u) := by
  obtain ⟨q, hq, hRoot, _⟩ := exists_small_phase_returns hReturn hProfile
  exact exists_negative_normalized_necks_of_small_returns w u a q hq hRoot ha hProfile

/-- The positive-end result applied to a continuous return for the same phase. -/
theorem exists_positive_normalized_necks
    (w : ℕ → C(Point, M)) (u : C(Point, M)) (a : ℕ → ℝ)
    {domain : Set C(Point, M)} {phase : C(Point, M) → ℝ}
    (hReturn : HasContinuousPhaseReturn u domain phase)
    (ha : Tendsto a atTop atTop)
    (hProfile : Tendsto (fun n ↦ physicalTranslate (-a n) (w n)) atTop (𝓝 u)) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < R n ∧ physicalTranslate (-R n) (w n) ∈ domain ∧
        phase (physicalTranslate (-R n) (w n)) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (-R n) (w n)) atTop (𝓝 u) := by
  obtain ⟨q, hq, hRoot, _⟩ := exists_small_phase_returns hReturn hProfile
  exact exists_positive_normalized_necks_of_small_returns w u a q hq hRoot ha hProfile

end JainFirst.Unconditional.ContinuationPhaseNormalization
