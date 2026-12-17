module

public import JainFirst.Floer.HamiltonianBreakConfinement
public import JainFirst.Floer.StripBreakPhysicalCuts
public import JainFirst.Floer.StripBreakCutClass
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# Actual two-level strip classes from inverse-flow slice widths

Use the genuine asymptotic endpoints to anchor the exterior necks. The
positive cut in the left translated body anchors the middle neck, because
the cut travels out that body's incoming end. This converts the single
moving-frame width estimate on the complement of the two bodies into the
physical cut comparison and consequent integral class equality.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "CI" => ChordInterval

/-- The three complementary necks in the actual compact length coordinate. -/
def twoLevelNeckSet (a b R : ℝ) : Set CI :=
  Iic (stripParameter (a - R)) ∪
    Icc (stripParameter (a + R)) (stripParameter (b - R)) ∪
      Ici (stripParameter (b + R))

variable {E H M X F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M} {D : StripData form}
  {L₀ L₁ : Set M} {input middle output : HamiltonianChord D L₀ L₁} {p : Filter X}

/-- On actual strips, ordered translated body comparisons and vanishing
moving-frame slice widths on the necks suffice for the exact cut controls.
There is no physical neck closeness or limiting chord at a finite cut among
the hypotheses. -/
theorem Strip.eventually_twoLevelCutControl_of_inverse_flow_width
    (hω : form.IsNondegenerate) (hc₀ : IsCompact L₀) (hc₁ : IsClosed L₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (w : X → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (a b R : X → ℝ) (hR : Tendsto R p atTop)
    (horder : ∀ᶠ n in p, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + a n), t)) (u.map (stripParameter s, t)) < ε)
    (hBodyR : ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + b n), t)) (v.map (stripParameter s, t)) < ε)
    (hWidth : ∀ δ > 0, ∀ᶠ n in p, ∀ s ∈ twoLevelNeckSet (a n) (b n) (R n), ∀ t : CI,
      dist (chordFlow D t.val 0 ((w n).map (s, t))) ((w n).map (s, chordStart)) < δ) :
    ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε) := by
  let A (n : X) := stripParameter (a n + R n)
  let B (n : X) := stripParameter (b n - R n)
  have hc : Continuous (fun r : CI ↦ u.map (r, chordStart)) :=
    u.map.continuous.comp (continuous_id.prodMk continuous_const)
  have hLim : Tendsto (fun n ↦ u.map (stripParameter (R n), chordStart)) p
      (𝓝 (middle.val chordStart)) := by
    have H := hc.continuousAt.tendsto.comp (stripParameter_tendsto_atTop.comp hR)
    simpa only [Function.comp_def, u.atInput] using H
  have hAnchor : Tendsto (fun n ↦ (w n).map (A n, chordStart)) p (𝓝 (middle.val chordStart)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hPos : ∀ᶠ n in p, 0 ≤ R n := hR.eventually (eventually_ge_atTop 0)
    filter_upwards [hPos, hBodyL (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 hLim (ε / 2) (half_pos hε)] with n hn hb hl
    have hRmem : R n ∈ Icc (-R n) (R n) := ⟨by linarith, le_rfl⟩
    have h := hb (R n) hRmem chordStart
    rw [add_comm (R n)] at h
    exact (dist_triangle _ (u.map (stripParameter (R n), chordStart)) _).trans_lt
      (by linarith only [h, hl])
  have hNeck := hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    hω hc₀ hc₁ hDisc middle w (fun n ↦ Icc (A n) (B n)) A
    (horder.mono fun n hn ↦ ⟨isPreconnected_Icc, left_mem_Icc.2 (stripParameter_strictMono.monotone hn)⟩)
    hAnchor
    (fun δ hδ ↦ (hWidth δ hδ).mono fun n hn s hs ↦ hn s (Or.inl (Or.inr hs)))
  obtain ⟨hExtL, hExtR⟩ := hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    hω hc₀ hc₁ hDisc w (fun n ↦ stripParameter (a n - R n)) (fun n ↦ stripParameter (b n + R n))
    (fun δ hδ ↦ (hWidth δ hδ).mono fun n hn s hs ↦ hn s (Or.inl (Or.inl hs)))
    (fun δ hδ ↦ (hWidth δ hδ).mono fun n hn s hs ↦ hn s (Or.inr hs))
  exact JainFirst.Floer.Strip.eventually_twoLevelCutControl_of_physical_windows w u v a b R hR horder
    hBodyL hBodyR
    (fun ε hε ↦ (hExtL ε hε).mono fun n hn s hs ↦ hn _ (stripParameter_strictMono.monotone hs))
    (fun ε hε ↦ (hExtR ε hε).mono fun n hn s hs ↦ hn _ (stripParameter_strictMono.monotone hs))
    (fun ε hε ↦ (hNeck ε hε).mono fun n hn s hs ↦ hn _
      ⟨stripParameter_strictMono.monotone hs.1, stripParameter_strictMono.monotone hs.2⟩)

end JainFirst.Floer.V4
