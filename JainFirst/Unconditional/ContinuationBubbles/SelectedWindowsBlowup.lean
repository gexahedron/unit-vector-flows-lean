module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindows
public import JainFirst.Unconditional.ContinuationBubbles.RescalingConcentration
import all JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-! Gradient blow-up on the exact retained concentrating sequence,
including the translated physical windows of signed autonomous ends. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Generic
variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

def selectedBubbleWindowGradient (e : M → V)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (n : ℕ) (x : R2) : ℝ :=
  ‖fderivWithin ℝ (e ∘ selectedBubbleWindowMap u σ a n) closedStrip x‖

/-- The original positive physical mass forces the gradients of the
actual shifted maps to diverge on a strict refinement. A density-jet
comparison available only eventually, as on an autonomous end, suffices. -/
theorem NativeSelectedBubbleWindows.exists_embedded_gradient_blowup
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {δ : ℝ} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) {q : R2} (hq : q ∈ Z) {e : M → V}
    {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hBound : ∀ᶠ n in atTop, ∀ x ∈ closedBall q 1 ∩ openStrip,
      continuationDensity D (u (σ n)).map (x + (a n,0)) ≤
        C * (selectedBubbleWindowGradient e u σ a n x *
          (selectedBubbleWindowGradient e u σ a n x + A))) :
    ∃ (τ : ℕ → ℕ) (x : ℕ → R2), StrictMono τ ∧ (∀ n, x n ∈ openStrip) ∧
      Tendsto x atTop (𝓝 q) ∧
      Tendsto (fun n ↦ selectedBubbleWindowGradient e u (σ ∘ τ) (a ∘ τ) n (x n)) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hBound
  let ρ (n : ℕ) := n + N
  have hρ : StrictMono ρ := fun _ _ hij ↦ Nat.add_lt_add_right hij N
  let Ω := closedBall q 1 ∩ openStrip
  let ρE (n : ℕ) (x : R2) := continuationDensity D (u (σ (ρ n))).map (x + (a (ρ n),0))
  let g (n : ℕ) (x : R2) := selectedBubbleWindowGradient e u σ a (ρ n) x
  have hge (F : ℝ) : ∃ F', ∀ n x, x ∈ Ω → g n x ≤ F → ρE n x ≤ F' := by
    refine ⟨C * (max F 0 * (max F 0 + A)),fun n x hx hg ↦ ?_⟩
    have hF := hg.trans (le_max_left F (0 : ℝ))
    refine (hN _ (Nat.le_add_left N n) x hx).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hF (add_le_add hF (le_refl A)) (by dsimp [g,selectedBubbleWindowGradient]; positivity)
        (le_max_right _ _)) hC.le
  have hΩ : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hmass (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop,
      δ ≤ ∫ x in ball q r ∩ Ω, ρE n x := by
    filter_upwards [hρ.tendsto_atTop.eventually
      (h.persistent_mass q hq (min r 1) (lt_min hr one_pos))] with n hn
    have hI : IntegrableOn (ρE n) (ball q r ∩ Ω) :=
      shifted_native_density_integrableOn (u (σ (ρ n))) (a (ρ n))
        (fun _ hx ↦ Ioo_subset_Icc_self hx.2.2)
    refine hn.trans (setIntegral_mono_set hI ?_ ?_)
    · exact ae_restrict_of_forall_mem (measurableSet_ball.inter
        (isClosed_closedBall.measurableSet.inter hΩ.measurableSet))
        (fun x hx ↦ (u (σ (ρ n))).density_nonneg
          (show x + (a (ρ n),0) ∈ openStrip by simpa [Floer.openStrip,Prod.add_def] using hx.2.2))
    · exact Eventually.of_forall fun x hx ↦
        ⟨ball_subset_ball (min_le_left _ _) hx.1,
          ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx.1),hx.2⟩
  have hzero : (volume : Measure R2) {q} = 0 := by
    have he : ({q} : Set R2) = {q.1} ×ˢ {q.2} := by ext x; simp [Prod.ext_iff]
    rw [he,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  obtain ⟨τ,hτ,x,hx,hlim,hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := g) h.threshold_pos hzero ⟨1,one_pos,measure_ball_lt_top.ne⟩ hge hmass
  exact ⟨ρ ∘ τ,x,hρ.comp hτ,fun n ↦ (hx n).2,hlim,hblow⟩

end Generic

end JainFirst.Unconditional.ContinuationBubbles


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_embedded_gradient_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_embedded_gradient_blowup
