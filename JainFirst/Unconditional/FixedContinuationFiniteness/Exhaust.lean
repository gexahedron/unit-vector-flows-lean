module

public import JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass
import Mathlib.Data.Nat.Find
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.DiskThreshold
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing

/-! Once all energy belongs to the central level, neither a puncture on it nor an escaping level can keep a fixed positive mass. The diagonal radii use the actual subsequence. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)

theorem no_escaping_level (hf : form.IsNondegenerate) (hχ : 0 < χ)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy))
    (i : Fin (N+1)) : i = S.zeroIndex := by
  by_contra hi
  let L := C.level ⟨i,hi⟩
  let W := fun n ↦ shiftedContinuationWindow (S.centre i n) L.Q
  have hp := L.profile.window_charge
  have hesc : Tendsto (fun n ↦ |S.centre i n|) atTop atTop := by
    have hh := (F.separated (S.order i) (S.order S.zeroIndex)
      (S.order.injective.ne hi)).comp S.strict.tendsto_atTop
    change Tendsto (fun n ↦ |S.centre i n - S.centre S.zeroIndex n|) atTop atTop at hh
    simpa only [S.literal_zero,sub_zero] using hh
  have hoff (q : Point) : ∀ᶠ n in atTop, q ∉ W n := by
    filter_upwards [hesc.eventually (eventually_gt_atTop (|q.1| + L.R))] with n hn
    rintro ⟨p,hp',rfl⟩
    change |p.1 + S.centre i n| + L.R < |S.centre i n| at hn
    have hh := hp.bounded_longitudinal p hp'
    have h := abs_sub (p.1 + S.centre i n) p.1
    rw [add_sub_cancel_left] at h
    linarith
  have h := vanishing_charge C hf hE W
    (fun n ↦ shiftedContinuationWindow_measurable _ hp.measurable)
    (fun n ↦ shiftedContinuationWindow_subset_closedStrip _ hp.closed_strip)
    (Eventually.of_forall hoff)
  obtain ⟨n,h₁,h₂⟩ := (hp.charge.and (h.eventually (gt_mem_nhds hχ))).exists
  exact h₂.not_ge h₁

theorem no_central_punctures (hf : form.IsNondegenerate) (hδ : 0 < δc)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy)) :
    Zc = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro z hz
  let r := fun j : ℕ ↦ 1 / ((j : ℝ) + 1)
  let P := fun (n j : ℕ) ↦ δc ≤ ∫ q in relativeContinuationDisk z (r j),
    continuationDensity D (u (S.subsequence n)).map q
  have he (j) : ∀ᶠ n in atTop, P n j :=
    C.central.level.2.2.1 z hz (r j) (by unfold r; positivity)
  let k := fun n ↦ Nat.findGreatest (P n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j ↦ ?_
    filter_upwards [he j, eventually_ge_atTop j] with n hn hj
    exact le_of_not_gt (fun hl ↦ Nat.findGreatest_is_greatest hl hj hn)
  have hc : ∀ᶠ n in atTop, P n (k n) := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
    exact Nat.findGreatest_of_ne_zero (P := P n) (n := n) rfl hn.ne'
  let W := fun n ↦ relativeContinuationDisk z (r (k n))
  have hr : Tendsto (fun n ↦ r (k n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  let L := Complex.equivRealProdCLM
  have heq : ∀ᵐ q : Point ∂volume, q ∉ ({L z} : Set Point) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  have hoff : ∀ᵐ q ∂volume, ∀ᶠ n in atTop, q ∉ W n := by
    filter_upwards [heq] with q hq
    have hne : L.symm q ≠ z := fun e ↦ hq (L.symm_apply_eq.mp e)
    filter_upwards [hr.eventually (gt_mem_nhds (dist_pos.mpr hne))] with n hn
    exact fun h ↦ hn.not_ge (mem_ball.mp h.1).le
  have h := vanishing_charge C hf hE W
    (fun n ↦ relativeContinuationDisk_measurable _ _)
    (fun _ _ h ↦ h.2) hoff
  obtain ⟨n,h₁,h₂⟩ := (hc.and (h.eventually (gt_mem_nhds hδ))).exists
  exact h₂.not_ge h₁

end JainFirst.Unconditional.FixedContinuationFiniteness
