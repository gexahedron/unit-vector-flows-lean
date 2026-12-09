module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeContinuity
public import JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube
import all JainFirst.Native.SliceStationaryStrips

/-!
# The original native map and full equation on one source ball

Continuity of the canonical physical background controls the original compact
feature maps by density of the finite strip. Together with the actual source
gauges, it therefore gives native compactified-map continuity on every common
regional source ball. The final conclusion retains precisely the same ball
on which the full nonlinear equation and its state derivative are uniformly
continuous in the neck parameter. It also retains continuity of the actual
physical jet background and the original offset for regional consumers.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.Slice.Block (denseRange_stripParameter)
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {Q E H M Amb F : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}

section Family

variable
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))

omit [TopologicalSpace Q] in
/-- The original compact feature maps, including the two complete chord
faces, are controlled by their actual canonical physical jet backgrounds. -/
theorem dist_features_le_dist_equationJetBackground (q r : Q) :
    dist (W q).features (W r).features ≤
      dist (equationJetBackground W q) (equationJetBackground W r) := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  let S : Set Square := {z | dist ((W q).features z) ((W r).features z) ≤
    dist (equationJetBackground W q) (equationJetBackground W r)}
  have hS : IsClosed S :=
    isClosed_le ((W q).features.continuous.dist (W r).features.continuous) continuous_const
  have hRange : range e ⊆ S := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    change dist ((W q).features (stripParameter s,t))
      ((W r).features (stripParameter s,t)) ≤ _
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have hValue (p : Q) : (equationJetBackground W p (s,(t : ℝ))).1 =
        (W p).features (stripParameter s,t) := by
      rw [equationJetBackground_apply, backgroundClamp_eq t.property]
      change stripMap (W p).features (s,(t : ℝ)) = _
      simp only [stripMap, ht]
    rw [← hValue q, ← hValue r]
    exact (le_max_left _ _).trans
      (BoundedContinuousFunction.dist_coe_le_dist
        (f := equationJetBackground W q) (g := equationJetBackground W r) (s,(t : ℝ)))
  exact (ContinuousMap.dist_le dist_nonneg).2
    (fun z ↦ closure_minimal hRange hS (he z))

/-- Compactified feature continuity is a consequence of physical jet
continuity, and need not be supplied independently. -/
theorem continuous_features_of_equationJetBackground
    (hBackground : Continuous (equationJetBackground W)) :
    Continuous (fun q ↦ (W q).features) := by
  apply continuous_iff_continuousAt.2
  intro q
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun r ↦ dist_features_le_dist_equationJetBackground W r q)
    (tendsto_iff_dist_tendsto_zero.1 hBackground.continuousAt)

variable {q₀ : Q} (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) q₀)

/-- The same original compactified native map under the genuine source
equivalence. Its target retains the native compact-open topology. -/
def gaugeNativeMap (hδ : 0 ≤ δ) (q : G.neighborhood)
    (x : StripW1p δ (W q₀).planes 4) : C(Square, M) :=
  (W q.val).tube.map ((G.gauge q).sourceEquiv δ hδ 4 x)

/-- Native-map continuity for every completed state in a common source
ball. Both source equivalence and inverse are the original weighted ones. -/
theorem continuousOn_gaugeNativeMap (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground W))
    (N : Set G.neighborhood) (ρ : ℝ)
    (hRegion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (W q₀).planes 4) ρ) (W q.val).tube.region) :
    ContinuousOn (fun p ↦ gaugeNativeMap W G hδ p.1 p.2)
      (N ×ˢ closedBall (0 : StripW1p δ (W q₀).planes 4) ρ) := by
  let W' := fun q : G.neighborhood ↦ W q.val
  let g := fun q : G.neighborhood ↦ ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap
  have hFeatures : Continuous (fun q : G.neighborhood ↦ (W' q).features) :=
    (continuous_features_of_equationJetBackground W hBackground).comp continuous_subtype_val
  have hValue : Continuous (equationValueReader W' g) :=
    continuous_actualSourceGaugeValues G (W q₀).tube hδ (fun q ↦ (W q.val).tube)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_familyNativeMap W' g hFeatures hValue
    (fun p : N ×ˢ closedBall (0 : StripW1p δ (W q₀).planes 4) ρ ↦ p.val.1)
    (continuous_fst.comp continuous_subtype_val)
    (fun p ↦ p.val.2) (continuous_snd.comp continuous_subtype_val)
    (fun p ↦ hRegion p.val.1 p.property.1 p.property.2)

/-- Continuity of the actual physical jet background and original offset,
together with the original native map and complete C1 equation on exactly one
fixed closed ball of the base weighted source. The coefficient certificates
remain available for this same family at arbitrary regional states. -/
def HasLocalGaugeNativeC1 (hδ : 0 ≤ δ) : Prop :=
  Continuous (equationJetBackground W) ∧
  Continuous (fun q ↦ (W q).offset) ∧
  ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G.neighborhood), IsOpen N ∧
    (⟨q₀, G.base_mem⟩ : G.neighborhood) ∈ N ∧
    (∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (W q₀).planes 4) ρ) (W q.val).tube.region) ∧
    (∀ q ∈ N, ∀ x ∈ closedBall (0 : StripW1p δ (W q₀).planes 4) ρ,
      ContDiffAt ℝ ∞ (gaugePulledSection W G hδ q) x) ∧
    UniformStateC1OnClosedBall (gaugePulledSection W G hδ) N ρ ∧
    ContinuousOn (fun p ↦ gaugeNativeMap W G hδ p.1 p.2)
      (N ×ˢ closedBall (0 : StripW1p δ (W q₀).planes 4) ρ)

/-- The physical feature producer and actual source gauges give both
native-map continuity and full equation C1 continuity on the same local ball. -/
theorem hasLocalGaugeNativeC1 (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground W))
    (hOffset : Continuous (fun q ↦ (W q).offset)) :
    HasLocalGaugeNativeC1 W G hδ := by
  refine ⟨hBackground, hOffset, ?_⟩
  obtain ⟨ρ, hρ, N, hN, hq₀, hRegion, hSmooth, hC1⟩ :=
    hasLocalGaugeEquationC1 W G hδ hBackground hOffset
  exact ⟨ρ, hρ, N, hN, hq₀, hRegion, hSmooth, hC1,
    continuousOn_gaugeNativeMap W G hδ hBackground N ρ hRegion⟩

end Family

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The negative breaking: original offset and reader continuity are
derived, and the same closed ball supports the entire contract conclusion. -/
theorem negative_hasLocalGaugeNativeC1
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    {a : Ici T.start}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a)
    (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  hasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ hBackground
    (continuous_negativeRetainedOffset T hBackground)

/-- The positive breaking retains its own original completed section
and compactified native tube, with the same full nonlinear conclusion. -/
theorem positive_hasLocalGaugeNativeC1
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    {a : Ici T.start}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a)
    (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  hasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ hBackground
    (continuous_positiveRetainedOffset T hBackground)

end Breakings

end JainFirst.Unconditional.ContinuationEquationContinuity
