module

public import JainFirst.Unconditional.CompactCompositionError.Central
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! Read the two exponential tails in the same retained chord-flow chart, at one rate above the original weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.Unconditional.ContinuationEndJets
variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

  [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]

theorem unperturbed_decay {F G : ContinuationData form}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {δ : ℝ} (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hF : F.ExactOnStripData P (Ici 1)) (hG : G.ExactOnStripData P (Iic 0))
    {x : HamiltonianChord P L₀ L₁} {a b : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (u : ContinuationStrip F (fun _ ↦ L₀) (fun _ ↦ L₁) x.val a)
    (v : ContinuationStrip G (fun _ ↦ L₀) (fun _ ↦ L₁) b x.val) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ), ∀ᶠ T in atTop,
      ∀ z ∈ openStrip, |z.1| ≤ 1 →
      ∀ D : ContinuationData form, D.ExactOnStripData P {z.1} →
      ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap (splice C u.map v.map T) z)
        (continuationNativeResidual D (splice C u.map v.map T) z))‖ ≤
          B * Real.exp (-(rate * T)) := by
  obtain ⟨r, hr, hδr, h⟩ := hRate false (s₀ := 1) hF
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u x rfl
  obtain ⟨q, hq, hδq, k⟩ := hRate true (s₀ := 0) hG
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v x rfl
  let rate := min r q
  have hrate : 0 < rate := lt_min hr hq
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u hrate
    (endJetsAt_mono_rate h (min_le_left _ _))
  obtain ⟨Bv, hBv, hv⟩ := coordinate_endJets C i x.property.2.2.1 v hrate
    (endJetsAt_mono_rate k (min_le_right _ _))
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            (Bu + Bv) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bv) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hv' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight v.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight v.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight v.map) closedStrip (s, t)‖ ≤
            (Bu + Bv) * Real.exp (rate * s) := by
    filter_upwards [hv, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bv * Real.exp (-rate * |s|) ≤ (Bu + Bv) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  exact ⟨rate, hrate, lt_min hδr hδq, central_bound C u.map v.map i u.smooth v.smooth
    u.atInput v.atOutput hrate (add_pos hBu hBv) hu' hv'⟩

end JainFirst.Unconditional.CompactCompositionError
