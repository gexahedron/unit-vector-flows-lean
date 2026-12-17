module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# CLOSE-strip, unbroken case: native convergence gives chart convergence

For pair data with `PairRegularityAcceptance`, every point of the native translation quotient
`StripModuli input output` lies in the target of a realized sliced native chart whose
`quotientChart` is an open partial homeomorphism from the sliced zero set (topology of the
weighted completion `StripW1p δ planes p`) onto an open subset of `StripModuli` (native quotient
topology of the compactified maps). Hence:

* `exists_stripChart_tendsto_sliceZero`: for every nonstationary strip `u` there is a realized
  chart `c` and a sliced chart zero `b₀` representing `u`, and every family of nonstationary
  strips whose moduli points converge to that of `u` is eventually represented, up to
  longitudinal translation, by sliced chart zeros `b a` converging to `b₀` in the weighted
  `W^{1,p}_δ` norm of the chart.
* `exists_stripChart_tendsto_sliceZero_of_tendsto_map`: the same for strips whose compactified
  maps converge uniformly to that of `u` (the topology of `Strip`).

No uniform exponential decay and no elliptic estimate is used here: both are already part of
the accepted chart (for the selected relative pairs it was built through the Fredholm value
estimate `JainFirst.Analysis.exists_isEmbedding_value_on_small_zeroSet` and the per-strip
exponential decay of `ChordDecayAcceptance`).
-/

public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Close

open JainFirst.NativeInterface JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁}

/-- The native quotient map of nonstationary strips is continuous for the topology of the
compactified maps. -/
theorem continuous_stripPoint :
    Continuous (stripPoint A input output) :=
  continuous_quotient_mk'

/-- Equal native moduli points are related by a longitudinal translation of the compactified
maps. -/
theorem exists_translate_of_stripPoint_eq {u v : {u : Strip input output // u.Nonstationary}}
    (h : stripPoint A input output u = stripPoint A input output v) :
    ∃ τ : ℝ, ∀ (s : ℝ) (t : Floer.ChordInterval),
      u.val.map (Floer.stripParameter s, t) = v.val.map (Floer.stripParameter (s + τ), t) :=
  Quotient.exact h

/-- **CLOSE-strip (unbroken).** Under `PairRegularityAcceptance`, every nonstationary strip `u`
has a realized sliced chart `c` and a chart zero `b₀` representing `u`, such that every family
of nonstationary strips `w a` whose native moduli points converge to that of `u` along a filter
is eventually represented, up to longitudinal translation, by chart zeros `b a` that converge to
`b₀` in the weighted completion `StripW1p δ c.planes p`; the represented native strips have
compactified maps `c.map (b a)`. -/
theorem exists_stripChart_tendsto_sliceZero (hform : form.IsNondegenerate)
    {lower upper : BraneData I M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    {φ : ℝ → M → M} {gap : Chord A L₀ L₁ → ℝ}
    (hacc : PairRegularityAcceptance A hform lower upper p δ φ gap)
    (u : {u : Strip input output // u.Nonstationary}) :
    ∃ c : StripChart A input output p δ, c.Realized A input output lower upper ∧
      ∃ b₀ : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
        stripPoint A input output (c.represent b₀) = stripPoint A input output u ∧
        ∀ {α : Type} (l : Filter α) (w : α → {u : Strip input output // u.Nonstationary}),
          Tendsto (fun a ↦ stripPoint A input output (w a)) l
            (𝓝 (stripPoint A input output u)) →
          ∃ b : α → {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
            Tendsto (fun a ↦ (b a).val.val) l (𝓝 b₀.val.val) ∧
            ∀ᶠ a in l, stripPoint A input output (c.represent (b a)) =
                stripPoint A input output (w a) ∧
              (c.represent (b a)).val.map = c.map (b a).val.val ∧
              ∃ τ : ℝ, ∀ (s : ℝ) (t : Floer.ChordInterval),
                c.map (b a).val.val (Floer.stripParameter s, t) =
                  (w a).val.map (Floer.stripParameter (s + τ), t) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hCharts, -⟩ := hacc
  obtain ⟨c, hc, hu⟩ := hCharts input output (stripPoint A input output u)
  obtain ⟨hSec, hMap, hSource, hApply, hIdx⟩ := hc
  let Q := c.quotientChart
  let Local := {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0}
  -- Lift a target point to a local sliced zero.
  have hlift : ∀ q ∈ Q.target, (Q.symm q).val.val ∈ c.region := by
    intro q hq
    have h := Q.map_target hq
    rw [hSource] at h
    exact h
  let lift (q : StripModuli input output) (hq : q ∈ Q.target) : Local :=
    ⟨(Q.symm q).val, hlift q hq, (Q.symm q).property⟩
  have hliftApply (q : StripModuli input output) (hq : q ∈ Q.target) :
      stripPoint A input output (c.represent (lift q hq)) = q := by
    rw [← hApply (lift q hq)]
    exact Q.right_inv hq
  let b₀ : Local := lift (stripPoint A input output u) hu
  refine ⟨c, ⟨hSec, hMap, hSource, hApply, hIdx⟩, b₀, hliftApply _ hu, ?_⟩
  · intro α l w hw
    let b : α → Local := fun a ↦
      if h : stripPoint A input output (w a) ∈ Q.target then lift _ h else b₀
    have hev : ∀ᶠ a in l, stripPoint A input output (w a) ∈ Q.target :=
      hw (Q.open_target.mem_nhds hu)
    refine ⟨b, ?_, ?_⟩
    · -- convergence in the weighted completion, from continuity of the inverse chart
      have hsymm : Tendsto (fun a ↦ Q.symm (stripPoint A input output (w a))) l
          (𝓝 (Q.symm (stripPoint A input output u))) :=
        (Q.continuousAt_symm hu).tendsto.comp hw
      have hval : Tendsto (fun a ↦ (Q.symm (stripPoint A input output (w a))).val.val) l
          (𝓝 (Q.symm (stripPoint A input output u)).val.val) :=
        ((continuous_subtype_val.comp continuous_subtype_val).tendsto _).comp hsymm
      refine hval.congr' ?_
      filter_upwards [hev] with a ha
      simp only [b, dite_eq_left ha]
      rfl
    · filter_upwards [hev] with a ha
      have hba : b a = lift _ ha := dite_eq_left ha
      have hpt : stripPoint A input output (c.represent (b a)) =
          stripPoint A input output (w a) := by
        rw [hba]
        exact hliftApply _ ha
      refine ⟨hpt, hMap (b a), ?_⟩
      obtain ⟨τ, hτ⟩ := exists_translate_of_stripPoint_eq A hpt
      exact ⟨τ, fun s t ↦ (congrFun (congrArg DFunLike.coe (hMap (b a))) _).symm.trans
        (hτ s t)⟩

/-- **CLOSE-strip (unbroken), uniform convergence form.** The same conclusion for families of
nonstationary strips whose compactified maps converge uniformly to that of `u`. -/
theorem exists_stripChart_tendsto_sliceZero_of_tendsto_map (hform : form.IsNondegenerate)
    {lower upper : BraneData I M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    {φ : ℝ → M → M} {gap : Chord A L₀ L₁ → ℝ}
    (hacc : PairRegularityAcceptance A hform lower upper p δ φ gap)
    (u : {u : Strip input output // u.Nonstationary}) :
    ∃ c : StripChart A input output p δ, c.Realized A input output lower upper ∧
      ∃ b₀ : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
        stripPoint A input output (c.represent b₀) = stripPoint A input output u ∧
        ∀ {α : Type} (l : Filter α) (w : α → {u : Strip input output // u.Nonstationary}),
          Tendsto (fun a ↦ (w a).val.map) l (𝓝 u.val.map) →
          ∃ b : α → {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
            Tendsto (fun a ↦ (b a).val.val) l (𝓝 b₀.val.val) ∧
            ∀ᶠ a in l, stripPoint A input output (c.represent (b a)) =
                stripPoint A input output (w a) ∧
              (c.represent (b a)).val.map = c.map (b a).val.val ∧
              ∃ τ : ℝ, ∀ (s : ℝ) (t : Floer.ChordInterval),
                c.map (b a).val.val (Floer.stripParameter s, t) =
                  (w a).val.map (Floer.stripParameter (s + τ), t) := by
  obtain ⟨c, hc, b₀, hb₀, hconv⟩ := exists_stripChart_tendsto_sliceZero A hform hacc u
  refine ⟨c, hc, b₀, hb₀, fun l w hw ↦ hconv l w ?_⟩
  have hw' : Tendsto w l (𝓝 u) := by
    have hind : IsInducing (fun v : {u : Strip input output // u.Nonstationary} ↦ v.val.map) :=
      (IsInducing.induced (fun v : Strip input output ↦ v.map)).comp
        (IsInducing.subtypeVal (t := {v : Strip input output | v.Nonstationary}))
    rw [hind.tendsto_nhds_iff]
    exact hw
  exact ((continuous_stripPoint A).tendsto u).comp hw'

end JainFirst.Unconditional.Polygon.Close
