module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Central
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Density
public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison
import all JainFirst.Floer.StripCore

/-!
# Uniqueness in the original continuation fibre and its breaking carrier

The carrier fixes both complete outer chords. It remembers the complete middle
chord, the actual untranslated continuation strip, and exactly the original
translation quotient of the nonstationary autonomous strip. The proof applies
to all such native strips, hence also to the required index-one fibre and its
allowed index-zero/index-one breakings. No extraction, regularity, collar or
finite-count conclusion is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {Am Ap : StripData form}
  {Lm₀ Lm₁ Lp₀ Lp₁ : Set M}

/-- A negative end breaking retains its full intermediate chord and its
actual continuation strip. Only the autonomous factor is quotiented. -/
def NegativeBoundary (D : ContinuationData form)
    (lower upper : ChordInterval → Set M) (input : C(ChordInterval, M))
    (output : HamiltonianChord Am Lm₀ Lm₁) :=
  Σ middle : HamiltonianChord Am Lm₀ Lm₁,
    ContinuationStrip D lower upper input middle.val × StripModuli middle output

/-- A positive end breaking uses the same convention and the other
original endpoint datum. The continuation component remains untranslated. -/
def PositiveBoundary (D : ContinuationData form)
    (lower upper : ChordInterval → Set M) (input : HamiltonianChord Ap Lp₀ Lp₁)
    (output : C(ChordInterval, M)) :=
  Σ middle : HamiltonianChord Ap Lp₀ Lp₁,
    ContinuationStrip D lower upper middle.val output × StripModuli input middle

/-- The native interior and the two genuine nonstationary end carriers. -/
def NativeLimit (D : ContinuationData form) (lower upper : ChordInterval → Set M)
    (input : HamiltonianChord Ap Lp₀ Lp₁) (output : HamiltonianChord Am Lm₀ Lm₁) :=
  ContinuationStrip D lower upper input.val output.val ⊕
    (NegativeBoundary D lower upper input.val output ⊕
      PositiveBoundary D lower upper input output.val)

variable {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : HamiltonianChord Ap Lp₀ Lp₁} {output : HamiltonianChord Am Lm₀ Lm₁}

/-- The original negative breaking convergence: fixed central component,
one escaping autonomous representative, all closed-strip jets, and the exact
sum of the original physical energies. Stationary redundant levels are absent
because the existing native strip quotient uses nonstationary representatives. -/
def NegativeConverges
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (b : NegativeBoundary D lower upper input.val output) : Prop :=
  ∃ (u : {s : Strip Am b.1 output // s.Nonstationary}) (a : ℕ → ℝ),
    stripPoint Am b.1 output u = b.2.2 ∧
    Tendsto a atTop atBot ∧
    SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) b.2.1.map ∧
    SmoothReading (I := I) (fun n ↦ (w n).map) a u.val.map ∧
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (b.2.1.energy + u.val.energy))

/-- The positive breaking uses the same original full-energy convention. -/
def PositiveConverges
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (b : PositiveBoundary D lower upper input output.val) : Prop :=
  ∃ (u : {s : Strip Ap input b.1 // s.Nonstationary}) (a : ℕ → ℝ),
    stripPoint Ap input b.1 u = b.2.2 ∧
    Tendsto a atTop atTop ∧
    SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) b.2.1.map ∧
    SmoothReading (I := I) (fun n ↦ (w n).map) a u.val.map ∧
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (b.2.1.energy + u.val.energy))

/-- Interior convergence is exactly convergence of the native compactified
maps. It carries no extra energy or derivative premise. -/
def NativeConverges
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (b : NativeLimit D lower upper input output) : Prop :=
  match b with
  | .inl v => Tendsto (fun n ↦ (w n).map) atTop (𝓝 v.map)
  | .inr (.inl v) => NegativeConverges w v
  | .inr (.inr v) => PositiveConverges w v

variable [FiniteDimensional ℝ E]

/-- Two negative broken readings identify the same full middle chord,
literal continuation component and original autonomous quotient point. -/
theorem negative_limit_unique (hω : form.IsNondegenerate)
    {c : ℝ} (hExact : D.ExactOnStripData Am (Iic c))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    {b d : NegativeBoundary D lower upper input.val output}
    (hb : NegativeConverges w b) (hd : NegativeConverges w d) : b = d := by
  rcases b with ⟨x, centre, q⟩
  rcases d with ⟨y, centre', r⟩
  rcases hb with ⟨u,a,hu,ha,hc,hua,he⟩
  rcases hd with ⟨v,b,hv,hb,hc',hvb,_⟩
  have hm := central_map_unique (fun n ↦ (w n).map) centre.map centre'.map hc.values hc'.values
  have hxy : x = y := Subtype.ext (central_full_ends_eq centre centre' hm).2
  cases hxy
  have hcc : centre = centre' := continuation_eq_of_map_eq centre centre' hm
  cases hcc
  have hA := negative_end_densityReading hω w u.val a hua.firstJetReading hExact ha
  have hB := negative_end_densityReading hω w v.val b hvb.firstJetReading hExact hb
  have hC := central_densityReading hω w centre hc.firstJetReading
  have haAbs : Tendsto (fun n ↦ |a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ neg_le_abs (a n)) (tendsto_neg_atBot_atTop.comp ha)
  have hbAbs : Tendsto (fun n ↦ |b n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ neg_le_abs (b n)) (tendsto_neg_atBot_atTop.comp hb)
  obtain ⟨R,hR⟩ := exists_frequently_bounded_native_end_centres
    w centre u.val v.val a b haAbs hbAbs hC hA hB he v.property
  have hq := stripPoint_eq_of_frequently_bounded_centres
    (fun n ↦ (w n).map) u v a b R hR hua.values hvb.values
  have hqr : q = r := hu.symm.trans (hq.symm.trans hv)
  cases hqr
  rfl

/-- The same uniqueness holds on the original positive breaking carrier. -/
theorem positive_limit_unique (hω : form.IsNondegenerate)
    {c : ℝ} (hExact : D.ExactOnStripData Ap (Ici c))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    {b d : PositiveBoundary D lower upper input output.val}
    (hb : PositiveConverges w b) (hd : PositiveConverges w d) : b = d := by
  rcases b with ⟨x, centre, q⟩
  rcases d with ⟨y, centre', r⟩
  rcases hb with ⟨u,a,hu,ha,hc,hua,he⟩
  rcases hd with ⟨v,b,hv,hb,hc',hvb,_⟩
  have hm := central_map_unique (fun n ↦ (w n).map) centre.map centre'.map hc.values hc'.values
  have hxy : x = y := Subtype.ext (central_full_ends_eq centre centre' hm).1
  cases hxy
  have hcc : centre = centre' := continuation_eq_of_map_eq centre centre' hm
  cases hcc
  have hA := positive_end_densityReading hω w u.val a hua.firstJetReading hExact ha
  have hB := positive_end_densityReading hω w v.val b hvb.firstJetReading hExact hb
  have hC := central_densityReading hω w centre hc.firstJetReading
  have haAbs : Tendsto (fun n ↦ |a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_abs_self (a n)) ha
  have hbAbs : Tendsto (fun n ↦ |b n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_abs_self (b n)) hb
  obtain ⟨R,hR⟩ := exists_frequently_bounded_native_end_centres
    w centre u.val v.val a b haAbs hbAbs hC hA hB he v.property
  have hq := stripPoint_eq_of_frequently_bounded_centres
    (fun n ↦ (w n).map) u v a b R hR hua.values hvb.values
  have hqr : q = r := hu.symm.trans (hq.symm.trans hv)
  cases hqr
  rfl

/-- Opposite broken limits cannot share the same sequence: they would
spend one nonstationary end's positive energy twice in disjoint windows. -/
theorem not_negative_and_positive_limits (hω : form.IsNondegenerate)
    {cm cp : ℝ} (hm : D.ExactOnStripData Am (Iic cm))
    (hp : D.ExactOnStripData Ap (Ici cp))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    {b : NegativeBoundary D lower upper input.val output}
    {d : PositiveBoundary D lower upper input output.val}
    (hb : NegativeConverges w b) (hd : PositiveConverges w d) : False := by
  rcases hb with ⟨u,a,_,ha,hc,hua,he⟩
  rcases hd with ⟨v,b',_,hb',_,hvb,_⟩
  have hA := negative_end_densityReading hω w u.val a hua.firstJetReading hm ha
  have hB := positive_end_densityReading hω w v.val b' hvb.firstJetReading hp hb'
  have hC := central_densityReading hω w b.2.1 hc.firstJetReading
  have haAbs : Tendsto (fun n ↦ |a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ neg_le_abs (a n)) (tendsto_neg_atBot_atTop.comp ha)
  have hbAbs : Tendsto (fun n ↦ |b' n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_abs_self (b' n)) hb'
  exact not_frequently_bounded_of_opposite_centres a b' ha hb'
    (exists_frequently_bounded_native_end_centres
      w b.2.1 u.val v.val a b' haAbs hbAbs hC hA hB he v.property)

/-- All nine ordered interior/negative/positive cases of the original
native uniqueness statement, for every full outer chord pair. -/
theorem native_limit_unique (hω : form.IsNondegenerate)
    {cm cp : ℝ} (hm : D.ExactOnStripData Am (Iic cm))
    (hp : D.ExactOnStripData Ap (Ici cp))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    {b d : NativeLimit D lower upper input output}
    (hb : NativeConverges w b) (hd : NativeConverges w d) : b = d := by
  rcases b with b | (b | b) <;> rcases d with d | (d | d)
  · exact congrArg Sum.inl (continuation_eq_of_map_eq b d (tendsto_nhds_unique hb hd))
  · rcases hd with ⟨u,a,_,ha,_,hEnd,_⟩
    exact (not_interior_and_negative_reading (fun n ↦ (w n).map) b.map u.val a ha
      hb hEnd.values u.property).elim
  · rcases hd with ⟨u,a,_,ha,_,hEnd,_⟩
    exact (not_interior_and_positive_reading (fun n ↦ (w n).map) b.map u.val a ha
      hb hEnd.values u.property).elim
  · rcases hb with ⟨u,a,_,ha,_,hEnd,_⟩
    exact (not_interior_and_negative_reading (fun n ↦ (w n).map) d.map u.val a ha
      hd hEnd.values u.property).elim
  · exact congrArg (fun q ↦ Sum.inr (Sum.inl q)) (negative_limit_unique hω hm w hb hd)
  · exact (not_negative_and_positive_limits hω hm hp w hb hd).elim
  · rcases hb with ⟨u,a,_,ha,_,hEnd,_⟩
    exact (not_interior_and_positive_reading (fun n ↦ (w n).map) d.map u.val a ha
      hd hEnd.values u.property).elim
  · exact (not_negative_and_positive_limits hω hm hp w hd hb).elim
  · exact congrArg (fun q ↦ Sum.inr (Sum.inr q)) (positive_limit_unique hω hp w hb hd)

/-- Direct restriction to any original native index-one fibre. The index
is the caller's retained index; no index or solution is selected anew. -/
theorem native_indexOne_limit_unique (hω : form.IsNondegenerate)
    {cm cp : ℝ} (hm : D.ExactOnStripData Am (Iic cm))
    (hp : D.ExactOnStripData Ap (Ici cp))
    (index : ContinuationStrip D lower upper input.val output.val → ℤ)
    (w : ℕ → {u : ContinuationStrip D lower upper input.val output.val // index u = 1})
    {b d : NativeLimit D lower upper input output}
    (hb : NativeConverges (fun n ↦ (w n).val) b)
    (hd : NativeConverges (fun n ↦ (w n).val) d) : b = d :=
  native_limit_unique hω hm hp (fun n ↦ (w n).val) hb hd

end JainFirst.Unconditional.ContinuationLimitUniqueness
