module

public import JainFirst.Unconditional.MovingEndInverse.Vanishing
import all JainFirst.StripCompactnessRescaling

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! No positive charge can persist in an escaping window or a shrinking relative ball after the whole energy has been accounted for. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

open JainFirst.Unconditional.FixedContinuationFiniteness
variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {X : Layer form}

local notation "saw" => Seen (x := fun _ ↦ i) (y := fun _ ↦ o)
local notation "paid" => Pays (high := fun _ _ ↦ U) (x := fun _ ↦ i) (y := fun _ ↦ o)

theorem no_far_payment (ha : ∀ n, a n = 0) (h : (saw) u σ a Z X.strip)
    (hE : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 X.strip.energy))
    {b : ℕ → ℝ} (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
    {χ : ℝ} (hχ : 0 < χ) (hp : (paid) u χ σ b) : False := by
  obtain ⟨P,R,hm,hw,hr,hp⟩ := hp
  let W := fun n ↦ shiftedContinuationWindow (b n) P
  have hoff (q : R2) : ∀ᶠ n in atTop, q ∉ W n := by
    filter_upwards [hb.eventually (eventually_gt_atTop (|q.1| + R))] with n hn
    rintro ⟨p,hp',rfl⟩
    change |p.1 + b n| + R < |b n| at hn
    have hh := hr p hp'
    have h' := abs_sub (p.1 + b n) p.1
    rw [add_sub_cancel_left] at h'
    linarith
  have hc := principal_vanishing u (X := X) ha h hE W
    (fun n ↦ shiftedContinuationWindow_measurable _ hm)
    (fun n ↦ shiftedContinuationWindow_subset_closedStrip _ hw)
    (Eventually.of_forall hoff)
  obtain ⟨n,h₁,h₂⟩ := (hp.and (hc.eventually (gt_mem_nhds hχ))).exists
  rw [shiftedContinuationWindow_integral] at h₁
  exact h₂.not_ge h₁

theorem clear_principal (ha : ∀ n, a n = 0) {δ : ℝ} (hδ : 0 < δ)
    (h : Recorded u δ σ a X)
    (hE : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 X.strip.energy)) :
    (saw) u σ a ∅ X.strip := by
  classical
  obtain ⟨Z,hZ,hp⟩ := h
  suffices Z = ∅ by rwa [← this]
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro z hz
  let r := fun j : ℕ ↦ 1 / ((j : ℝ) + 1)
  let P := fun (n j : ℕ) ↦ δ ≤ ∫ q in relativeBall z (r j),
    continuationDensity (D (σ n)) (u (σ n)).map q
  have he (j) : ∀ᶠ n in atTop, P n j := by
    simpa only [P,ha,Prod.mk_zero_zero,add_zero] using hp z hz (r j) (by unfold r; positivity)
  let k := fun n ↦ Nat.findGreatest (P n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j ↦ ?_
    filter_upwards [he j, eventually_ge_atTop j] with n hn hj
    exact le_of_not_gt (fun hl ↦ Nat.findGreatest_is_greatest hl hj hn)
  have hc : ∀ᶠ n in atTop, P n (k n) := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
    exact Nat.findGreatest_of_ne_zero (P := P n) (n := n) rfl hn.ne'
  let W := fun n ↦ relativeBall z (r (k n))
  have hr : Tendsto (fun n ↦ r (k n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have heq : ∀ᵐ q : R2 ∂volume, q ∉ ({z} : Set R2) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  have hoff : ∀ᵐ q ∂volume, ∀ᶠ n in atTop, q ∉ W n := by
    filter_upwards [heq] with q hq
    have hne : q ≠ z := hq
    filter_upwards [hr.eventually (gt_mem_nhds (dist_pos.mpr hne))] with n hn
    exact fun h ↦ hn.not_ge (mem_ball.mp h.1).le
  have hw := principal_vanishing u (X := X) ha hZ hE W
    (fun _ ↦ measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet)
    (fun _ _ h ↦ h.2) hoff
  obtain ⟨n,h₁,h₂⟩ := (hc.and (hw.eventually (gt_mem_nhds hδ))).exists
  exact h₂.not_ge h₁


end JainFirst.Unconditional.MovingEndInverse
