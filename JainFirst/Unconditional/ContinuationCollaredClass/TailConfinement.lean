module

public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry
public import JainFirst.Pairwise.ContinuationChartCaps
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# Entire-tail control in the same retained endpoint charts

Continuous native compactification controls every physical slice in each
complete tail of the same original strip.  In particular it controls all
interpolating cuts between two sufficiently late members of any already
retained exhausting cut sequences, not only the discrete retained slices.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}

/-- The given centred output chart controls every transverse point on one
complete negative physical tail. -/
theorem exists_output_tail_in_retained_chart
    (u : ContinuationStrip D lower upper input output)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (hend : ∀ t, output t = output chordStart) :
    ∃ A : ℝ, ∀ s ≤ A, ∀ t ∈ Width,
      stripMap u.map (s, t) ∈ ψminus.source ∧
        ‖ψminus (stripMap u.map (s, t))‖ < Gminus.radius := by
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    (u.eventually_chart_small_atOutput ψminus Gminus.center_mem
      Gminus.center_eq_zero hend (half_pos Gminus.radius_pos))
  refine ⟨A, fun s hs t ht ↦ ?_⟩
  exact ⟨(hA s hs t ht).1,
    (hA s hs t ht).2.trans_lt (half_lt_self Gminus.radius_pos)⟩

/-- The same original input chart controls every transverse point on one
complete positive physical tail. -/
theorem exists_input_tail_in_retained_chart
    (u : ContinuationStrip D lower upper input output)
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hend : ∀ t, input t = input chordStart) :
    ∃ B : ℝ, ∀ s, B ≤ s → ∀ t ∈ Width,
      stripMap u.map (s, t) ∈ ψplus.source ∧
        ‖ψplus (stripMap u.map (s, t))‖ < Gplus.radius := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (u.eventually_chart_small_atInput ψplus Gplus.center_mem
      Gplus.center_eq_zero hend (half_pos Gplus.radius_pos))
  refine ⟨B, fun s hs t ht ↦ ?_⟩
  exact ⟨(hB s hs t ht).1,
    (hB s hs t ht).2.trans_lt (half_lt_self Gplus.radius_pos)⟩

/-- Interpolation stays in a closed negative half-line. -/
theorem interpolated_cut_le {a b A τ : ℝ}
    (ha : a ≤ A) (hb : b ≤ A) (hτ : τ ∈ Width) :
    (1 - τ) * a + τ * b ≤ A := by
  calc
    (1 - τ) * a + τ * b ≤ (1 - τ) * A + τ * A :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hτ.2))
        (mul_le_mul_of_nonneg_left hb hτ.1)
    _ = A := by ring

/-- Interpolation stays in a closed positive half-line. -/
theorem le_interpolated_cut {a b B τ : ℝ}
    (ha : B ≤ a) (hb : B ≤ b) (hτ : τ ∈ Width) :
    B ≤ (1 - τ) * a + τ * b := by
  calc
    B = (1 - τ) * B + τ * B := by ring
    _ ≤ (1 - τ) * a + τ * b :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hτ.2))
        (mul_le_mul_of_nonneg_left hb hτ.1)

/-- Every intervening cut between late retained slices stays in the same
negative and positive chart-controlled tails.  The cap sequences are inputs;
this statement does not replace them by a new extraction. -/
theorem exists_late_interpolated_cuts_in_retained_charts
    (u : ContinuationStrip D lower upper input output)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart)
    (a b : ℕ → ℝ) (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ τ ∈ Width, ∀ t ∈ Width,
      (stripMap u.map ((1 - τ) * a j + τ * a k, t) ∈ ψminus.source ∧
        ‖ψminus (stripMap u.map ((1 - τ) * a j + τ * a k, t))‖ < Gminus.radius) ∧
      (stripMap u.map ((1 - τ) * b j + τ * b k, t) ∈ ψplus.source ∧
        ‖ψplus (stripMap u.map ((1 - τ) * b j + τ * b k, t))‖ < Gplus.radius) := by
  obtain ⟨A, hA⟩ := exists_output_tail_in_retained_chart u Gminus hendMinus
  obtain ⟨B, hB⟩ := exists_input_tail_in_retained_chart u Gplus hendPlus
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ha.eventually (eventually_le_atBot A)).and
      (hb.eventually (eventually_ge_atTop B)))
  refine ⟨N, fun j hj k hk τ hτ t ht ↦ ?_⟩
  exact ⟨hA _ (interpolated_cut_le (hN j hj).1 (hN k hk).1 hτ) t ht,
    hB _ (le_interpolated_cut (hN j hj).2 (hN k hk).2 hτ) t ht⟩

end JainFirst.Unconditional.ContinuationCollaredClass
