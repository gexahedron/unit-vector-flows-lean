module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.StripEndConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extend the actual cut-off marked coordinate to the same native compact
strip. The mark is retained literally on each end and on the middle-time
line. -/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue JainFirst.NativeInterface.V2


set_option autoImplicit false

local notation "Square" => (ChordInterval × ChordInterval)

private theorem discFaceStripParameter_strictMono : StrictMono stripParameter := by
  have h : StrictMono stripEndHomeomorph := by
    refine stripEndHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_ stripEndHomeomorph.injective
    rw [stripEndHomeomorph_bot, stripEndHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripEndHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

theorem discCoordinate_eq_one_at_middle_time (upper : Bool) (node ε s : ℝ) :
    discCoordinate upper node ε (s, 1/2) = 1 := by
  have hFar : (1 : ℝ) / 4 ≤ ‖sideCoordinate upper node (s, 1/2)‖ := by
    have h := Complex.abs_im_le_norm (sideCoordinate upper node (s, 1/2))
    rw [sideCoordinate_im] at h
    cases upper <;> norm_num at h ⊢ <;> linarith only [h]
  exact cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
    (insertionCutoff_eq_zero hFar)

/-- A continuous compactified chart into the actual closed disc, with
literal readout and exact marked tails. This is used to construct the
actual certified frame on the same compact strip. -/
theorem exists_compactified_actual_discCoordinate (upper : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : C(Square, ℂ), (∀ q, ξ q ∈ closedDisc) ∧
      (∀ s : ℝ, ∀ t : ChordInterval, ξ (stripParameter s, t) = discCoordinate upper node ε (s, t)) ∧
      (∀ t : ChordInterval, ξ (chordStart, t) = 1 ∧ ξ (chordFinish, t) = 1) ∧
      (∀ (positive : Bool) (q : Square),
        (if positive then stripParameter (node + 1/4) ≤ q.1 else q.1 ≤ stripParameter (node - 1/4)) →
        ξ q = 1) := by
  let u := discCoordinate upper node ε
  have hC : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) 1) :=
    (discCoordinate_contDiffOn upper node hε).continuousOn.mono (fun _ hp ↦ hp.2)
  have hMinus : TendstoUniformlyOn (fun s t ↦ u (s,t)) (fun _ ↦ (1 : ℂ)) atBot (Icc (0 : ℝ) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    filter_upwards [eventually_le_atBot (node - 1/4)] with s hs t _
    have hfar : 1/4 ≤ |s - node| := by
      rw [abs_of_nonpos (by linarith : s - node ≤ 0)]
      linarith
    change dist 1 (discCoordinate upper node ε (s,t)) < η
    rw [discCoordinate_eq_one_of_far upper node ε hfar, dist_self]
    exact hη
  have hPlus : TendstoUniformlyOn (fun s t ↦ u (s,t)) (fun _ ↦ (1 : ℂ)) atTop (Icc (0 : ℝ) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    filter_upwards [eventually_ge_atTop (node + 1/4)] with s hs t _
    have hfar : 1/4 ≤ |s - node| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ s - node)]
      linarith
    change dist 1 (discCoordinate upper node ε (s,t)) < η
    rw [discCoordinate_eq_one_of_far upper node ε hfar, dist_self]
    exact hη
  obtain ⟨Z, hZ, hBot, hTop⟩ := exists_continuous_stripCompactification hC hMinus hPlus
  let ξ : C(Square, ℂ) := ⟨fun q ↦ Z (stripEndHomeomorph.symm q.1, q.2),
    Z.continuous.comp ((stripEndHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hf (s : ℝ) (t : ChordInterval) :
      ξ (stripParameter s, t) = discCoordinate upper node ε (s, t) := by
    change Z (stripEndHomeomorph.symm (stripParameter s), t) = _
    rw [stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm, hZ]
  have hb (t : ChordInterval) : ξ (chordStart,t) = 1 := by
    change Z (stripEndHomeomorph.symm chordStart,t) = 1
    rw [stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm, hBot]
  have ht (t : ChordInterval) : ξ (chordFinish,t) = 1 := by
    change Z (stripEndHomeomorph.symm chordFinish,t) = 1
    rw [stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm, hTop]
  have hOne : (1 : ℂ) ∈ closedDisc := by simp [closedDisc]
  refine ⟨ξ, ?_, hf, (fun t ↦ ⟨hb t, ht t⟩), ?_⟩
  · rintro ⟨s,t⟩
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => rwa [stripEndHomeomorph_bot, hb]
    | top => rwa [stripEndHomeomorph_top, ht]
    | coe s =>
        rw [stripEndHomeomorph_coe, hf, closedDisc, mem_closedBall_zero_iff]
        exact discCoordinate_norm_le_one upper node hε t.property
  · rintro side ⟨s,t⟩
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => exact fun _ ↦ by rw [stripEndHomeomorph_bot, hb]
    | top => exact fun _ ↦ by rw [stripEndHomeomorph_top, ht]
    | coe z =>
        rw [stripEndHomeomorph_coe, hf]
        intro hside
        apply discCoordinate_eq_one_of_far
        cases side
        · have hzP : stripParameter z ≤ stripParameter (node - 1/4) := hside
          have hz := discFaceStripParameter_strictMono.le_iff_le.mp hzP
          rw [abs_of_nonpos (by linarith : z - node ≤ 0)]
          linarith
        · have hzP : stripParameter (node + 1/4) ≤ stripParameter z := hside
          have hz := discFaceStripParameter_strictMono.le_iff_le.mp hzP
          rw [abs_of_nonneg (by linarith : 0 ≤ z - node)]
          linarith

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_compactified_actual_discCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_compactified_actual_discCoordinate
