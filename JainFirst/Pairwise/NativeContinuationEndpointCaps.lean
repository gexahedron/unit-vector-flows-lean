module

public import JainFirst.Pairwise.ContinuationChartCaps
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
import all JainFirst.Floer.ContinuationCore
import all JainFirst.StripCapsChart

/-!
# Actual radial endpoint caps for moving continuation strips

The boundary conditions may move in the middle of the strip. Only their
literal constant end collars are used to cap exhausting slices. The charts
are the already retained zero-Hamiltonian end-rate witnesses, including
their two original linearized boundary labels. Finite physical energy
constructs the cuts and proves vanishing cap area.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "T" => Icc (0 : ℝ) 1
local notation "Point" => ℝ × ℝ
local notation "IR" => 𝓘(ℝ, Point)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Geometric readbacks of one actual smooth cap. Its attaching side uses
the same transverse flattening as the strip-window construction. -/
structure RadialEndpointCapAt (cap : Point → M) (x : M) (slice : ℝ → M)
    (L₀ L₁ : Set M) : Prop where
  smooth : ContMDiff IR I ∞ cap
  centre : ∀ t, cap (0, t) = x
  attaching : ∀ t, cap (1, t) = slice (Real.smoothTransition t)
  lower : ∀ r, cap (r, 0) ∈ L₀
  upper : ∀ r, cap (r, 1) ∈ L₁

/-- The native radial contraction realizes every cap clause inside its
original centered chart and original boundary planes. -/
theorem radialEndpointCapAt_stripChartCap
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {u : Point → M} {a r : ℝ} {x : M} {L₀ L₁ : Set M}
    {Q₀ Q₁ : Submodule ℝ V}
    (hu : ContMDiffOn IR I ∞ u ((univ : Set ℝ) ×ˢ T))
    (hx : x ∈ ψ.source) (hcentre : ψ x = 0)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hball : ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r)
    (hL₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hL₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (hlo : u (a, 0) ∈ L₀) (hhi : u (a, 1) ∈ L₁) :
    RadialEndpointCapAt (I := I) (stripChartCap ψ u a) x (fun t ↦ u (a, t)) L₀ L₁ := by
  exact ⟨contMDiff_stripChartCap ψ hu hψ hball hsmall,
    stripChartCap_zero ψ hx hcentre u a,
    stripChartCap_one ψ hψ,
    stripChartCap_bottom_mem ψ hL₀ hψ hlo hball hsmall,
    stripChartCap_top_mem ψ hL₁ hψ hhi hball hsmall⟩

section ActualContinuation

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {Nminus Nplus Nupper : Type} {n : ℕ}
  {jminus : Nminus → M} {jplus : Nplus → M} {jupper : Nupper → M}
  {pminus : Nminus} {pplus : Nplus} {qminus qplus : Nupper}
  {Dminus Dplus : StripData form}

/-- Complete endpoint-cap conclusion at two fixed charts. The centers and
both labels are read directly from the original full continuation data. -/
def ContinuationStrip.EndpointCapsAtCharts
    (u : ContinuationStrip D lower upper input output)
    (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      M (BoundaryCoordinates n) ∞) (cutMinus cutPlus : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
    (∀ k, a k ≤ cutMinus ∧ cutPlus ≤ b k ∧ a k < b k) ∧
    (∀ k, RadialEndpointCapAt (I := I) (stripChartCap ψminus (stripMap u.map) (a k))
      (output chordStart) (fun t ↦ stripMap u.map (a k, t))
      (lower chordStart) (upper chordStart)) ∧
    (∀ k, RadialEndpointCapAt (I := I) (stripChartCap ψplus (stripMap u.map) (b k))
      (input chordStart) (fun t ↦ stripMap u.map (b k, t))
      (lower chordFinish) (upper chordFinish)) ∧
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψminus (stripMap u.map) (a k)) z)
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψplus (stripMap u.map) (b k)) z)
      atTop (𝓝 0)

omit [I.Boundaryless] in
/-- On the original moving-boundary strip, the retained endpoint charts
produce smooth labelled caps along two exhausting cut sequences. Every
boundary readback and both vanishing-area limits concern those same caps.
No decay estimate for the solution or cap-area convergence is assumed. -/
theorem ContinuationStrip.exists_radialEndpointCaps
    (u : ContinuationStrip D lower upper input output)
    (hω : form.IsNondegenerate)
    (Wminus : ZeroHEndRateWitness n Dminus jminus jupper true pminus qminus)
    (Wplus : ZeroHEndRateWitness n Dplus jplus jupper false pplus qplus)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice Dminus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice Dplus s)
    (hendMinus : ∀ t, output t = jminus pminus)
    (hendPlus : ∀ t, input t = jplus pplus)
    (hlowerMinus : ∀ᶠ s in atBot, lower (stripParameter s) = range jminus)
    (hlowerPlus : ∀ᶠ s in atTop, lower (stripParameter s) = range jplus)
    (hupper : ∀ c, upper c = range jupper) (cutMinus cutPlus : ℝ) :
    ∃ a b : ℕ → ℝ,
      Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      (∀ k, a k ≤ cutMinus ∧ cutPlus ≤ b k ∧ a k < b k) ∧
      (∀ k, RadialEndpointCapAt (I := I) (stripChartCap Wminus.ψ (stripMap u.map) (a k))
        (jminus pminus) (fun t ↦ stripMap u.map (a k, t)) (range jminus) (range jupper)) ∧
      (∀ k, RadialEndpointCapAt (I := I) (stripChartCap Wplus.ψ (stripMap u.map) (b k))
        (jplus pplus) (fun t ↦ stripMap u.map (b k, t)) (range jplus) (range jupper)) ∧
      Tendsto (fun k ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap Wminus.ψ (stripMap u.map) (a k)) z)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap Wplus.ψ (stripMap u.map) (b k)) z)
        atTop (𝓝 0) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, _, hareaMinus, hareaPlus⟩ :=
    u.exists_vanishing_end_chartCaps hω Dminus Dplus hdataMinus hdataPlus
      Wminus.ψ Wplus.ψ Wminus.hx Wplus.hx Wminus.hcenter Wplus.hcenter
      hendMinus hendPlus Wminus.hψ Wplus.hψ
  have hm := u.eventually_chart_small_atOutput Wminus.ψ Wminus.hx Wminus.hcenter
    hendMinus (half_pos Wminus.hr)
  have hp := u.eventually_chart_small_atInput Wplus.ψ Wplus.hx Wplus.hcenter
    hendPlus (half_pos Wplus.hr)
  have hevent : ∀ᶠ k in atTop,
      (∀ t ∈ T, stripMap u.map (a₀ k, t) ∈ Wminus.ψ.source ∧
        ‖Wminus.ψ (stripMap u.map (a₀ k, t))‖ < Wminus.r) ∧
      (∀ t ∈ T, stripMap u.map (b₀ k, t) ∈ Wplus.ψ.source ∧
        ‖Wplus.ψ (stripMap u.map (b₀ k, t))‖ < Wplus.r) ∧
      lower (stripParameter (a₀ k)) = range jminus ∧
      lower (stripParameter (b₀ k)) = range jplus ∧
      a₀ k ≤ cutMinus ∧ cutPlus ≤ b₀ k ∧ a₀ k < b₀ k := by
    filter_upwards [ha₀.eventually hm, hb₀.eventually hp,
      ha₀.eventually hlowerMinus, hb₀.eventually hlowerPlus,
      ha₀.eventually (eventually_le_atBot (min cutMinus (-1))),
      hb₀.eventually (eventually_ge_atTop (max cutPlus 1))] with k hmk hpk hlmk hlpk hak hbk
    refine ⟨?_, ?_, hlmk, hlpk, hak.trans (min_le_left _ _),
      (le_max_left _ _).trans hbk, ?_⟩
    · intro t ht
      exact ⟨(hmk t ht).1, (hmk t ht).2.trans_lt (half_lt_self Wminus.hr)⟩
    · intro t ht
      exact ⟨(hpk t ht).1, (hpk t ht).2.trans_lt (half_lt_self Wplus.hr)⟩
    · have hneg := hak.trans (min_le_right _ _)
      have hpos := (le_max_right _ _).trans hbk
      linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let a : ℕ → ℝ := fun k ↦ a₀ (k + N)
  let b : ℕ → ℝ := fun k ↦ b₀ (k + N)
  have hgood (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  have hu : ContMDiffOn IR I ∞ (stripMap u.map) ((univ : Set ℝ) ×ˢ T) :=
    u.smooth.mono (fun _ hz ↦ hz.2)
  have hi (s : ℝ) : stripMap u.map (s, 1) ∈ range jupper := by
    have h := u.atUpper (stripParameter s)
    rw [hupper] at h
    simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using h
  refine ⟨a, b, ha₀.comp (tendsto_add_atTop_nat N),
    hb₀.comp (tendsto_add_atTop_nat N), fun k ↦ (hgood k).2.2.2.2, ?_, ?_,
    hareaMinus.comp (tendsto_add_atTop_nat N), hareaPlus.comp (tendsto_add_atTop_nat N)⟩
  · intro k
    have hlo : stripMap u.map (a k, 0) ∈ range jminus := by
      have h := u.atLower (stripParameter (a k))
      rw [(hgood k).2.2.1] at h
      simpa only [stripMap, chordParameter, projIcc_left, chordStart] using h
    exact radialEndpointCapAt_stripChartCap Wminus.ψ hu Wminus.hx Wminus.hcenter
      (fun t ht ↦ ((hgood k).1 t ht).1) Wminus.hball
      (fun t ht ↦ ((hgood k).1 t ht).2) Wminus.hside₀ Wminus.hside₁ hlo (hi (a k))
  · intro k
    have hlo : stripMap u.map (b k, 0) ∈ range jplus := by
      have h := u.atLower (stripParameter (b k))
      rw [(hgood k).2.2.2.1] at h
      simpa only [stripMap, chordParameter, projIcc_left, chordStart] using h
    exact radialEndpointCapAt_stripChartCap Wplus.ψ hu Wplus.hx Wplus.hcenter
      (fun t ht ↦ ((hgood k).2.1 t ht).1) Wplus.hball
      (fun t ht ↦ ((hgood k).2.1 t ht).2) Wplus.hside₀ Wplus.hside₁ hlo (hi (b k))

omit [I.Boundaryless] in
/-- Retype the constructed caps by the literal original endpoint labels and
the literal original full-chord values. -/
theorem ContinuationStrip.endpointCapsAtCharts_of_witnesses
    (u : ContinuationStrip D lower upper input output)
    (hω : form.IsNondegenerate)
    (Wminus : ZeroHEndRateWitness n Dminus jminus jupper true pminus qminus)
    (Wplus : ZeroHEndRateWitness n Dplus jplus jupper false pplus qplus)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice Dminus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice Dplus s)
    (hendMinus : ∀ t, output t = jminus pminus)
    (hendPlus : ∀ t, input t = jplus pplus)
    (hlowerMinus : ∀ᶠ s in atBot, lower (stripParameter s) = range jminus)
    (hlowerPlus : ∀ᶠ s in atTop, lower (stripParameter s) = range jplus)
    (hlowerMinusEnd : lower chordStart = range jminus)
    (hlowerPlusEnd : lower chordFinish = range jplus)
    (hupper : ∀ c, upper c = range jupper) (cutMinus cutPlus : ℝ) :
    u.EndpointCapsAtCharts Wminus.ψ Wplus.ψ cutMinus cutPlus := by
  simpa only [ContinuationStrip.EndpointCapsAtCharts, hendMinus chordStart,
    hendPlus chordStart, hlowerMinusEnd, hlowerPlusEnd, hupper] using
    u.exists_radialEndpointCaps hω Wminus Wplus hdataMinus hdataPlus
      hendMinus hendPlus hlowerMinus hlowerPlus hupper cutMinus cutPlus

end ActualContinuation

end JainFirst.Floer
