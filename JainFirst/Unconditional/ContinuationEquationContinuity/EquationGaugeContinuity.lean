module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset

/-!
# Uniform C1 continuity in the actual continuation source gauges

The operator-norm continuity of the genuine value and weighted raw-jet readers
comes from the original source gauges. The canonical physical background
supplies its own coefficient-domain and representative identities. For either
breaking sign, the original offset is continuous by its actual local compact
support. These reductions leave the geometric physical-jet producer explicit.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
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
  {q₀ : Q} (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) q₀)

/-- The literal original nonlinear equation on the fixed base source,
under the actual source equivalence. The target identification is the identity
of the same original full-strip L4 fibre. -/
def gaugePulledSection (hδ : 0 ≤ δ) (q : G.neighborhood)
    (x : StripW1p δ (W q₀).planes 4) : StripLp (E := E) 4 :=
  (W q.val).sectionMap ((G.gauge q).sourceEquiv δ hδ 4 x)

/-- The source identification is the identity at the reference neck. -/
theorem gaugeSource_base (hδ : 0 ≤ δ) :
    (G.gauge ⟨q₀, G.base_mem⟩).sourceEquiv δ hδ 4 =
      ContinuousLinearEquiv.refl ℝ (StripW1p δ (W q₀).planes 4) :=
  G.sourceEquiv_base δ hδ 4

/-- The base equation is exactly the original retained section. -/
theorem gaugePulledSection_base (hδ : 0 ≤ δ) :
    gaugePulledSection W G hδ ⟨q₀, G.base_mem⟩ = (W q₀).sectionMap := by
  funext x
  change (W q₀).sectionMap ((G.gauge ⟨q₀, G.base_mem⟩).sourceEquiv δ hδ 4 x) = _
  rw [gaugeSource_base W G hδ]
  rfl

/-- A precise local C1 conclusion retaining one fixed closed source
ball, the original coordinate regions, the original nonlinear section and its
full state derivative. This is a conclusion package, never an input premise. -/
def HasLocalGaugeEquationC1 (hδ : 0 ≤ δ) : Prop :=
  ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G.neighborhood), IsOpen N ∧
    (⟨q₀, G.base_mem⟩ : G.neighborhood) ∈ N ∧
    (∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (W q₀).planes 4) ρ) (W q.val).tube.region) ∧
    (∀ q ∈ N, ∀ x ∈ closedBall (0 : StripW1p δ (W q₀).planes 4) ρ,
      ContDiffAt ℝ ∞ (gaugePulledSection W G hδ q) x) ∧
    UniformStateC1OnClosedBall (gaugePulledSection W G hδ) N ρ

/-- Actual source-gauge fields supply both reader continuities. The
faithful physical representative supplies the exact full nonlinear model;
its arbitrary off-strip predecessor is never required to be continuous. -/
theorem hasLocalGaugeEquationC1 (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground W))
    (hOffset : Continuous (fun q ↦ (W q).offset)) :
    HasLocalGaugeEquationC1 W G hδ := by
  let W' := fun q : G.neighborhood ↦ W q.val
  let g := fun q : G.neighborhood ↦ ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap
  have hValue : Continuous (equationValueReader W' g) :=
    continuous_actualSourceGaugeValues G (W q₀).tube hδ (fun q ↦ (W q.val).tube)
  have hRaw : Continuous (equationRawReader W' g) :=
    continuous_actualSourceGaugeRaw G hδ
  have hBg : Continuous (equationJetBackground W') := hBackground.comp continuous_subtype_val
  have hOff : Continuous (fun q : G.neighborhood ↦ (W' q).offset) :=
    hOffset.comp continuous_subtype_val
  have h := exists_uniformC1_pulledSection_withBackground W' g (equationJetBackground W')
    (equationJetBackground_mem_domain W')
    (fun q _ hz ↦ equationJetBackground_closedStrip W' q (Ioo_subset_Icc_self hz))
    hBg hValue hRaw hOff ⟨q₀, G.base_mem⟩
  exact h

end Family

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- For a negative breaking, neither offset continuity nor either
reader continuity is an extra assumption. They follow from the physical
support and the genuine source-gauge family. -/
theorem negative_hasLocalGaugeEquationC1
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    {a : Ici T.start}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a)
    (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    HasLocalGaugeEquationC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  hasLocalGaugeEquationC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ hBackground
    (continuous_negativeRetainedOffset T hBackground)

/-- The positive breaking uses its own original residual and the same
full nonlinear C1 conclusion on a fixed closed base-source ball. -/
theorem positive_hasLocalGaugeEquationC1
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    {a : Ici T.start}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a)
    (hδ : 0 ≤ δ)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    HasLocalGaugeEquationC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  hasLocalGaugeEquationC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ hBackground
    (continuous_positiveRetainedOffset T hBackground)

end Breakings

end JainFirst.Unconditional.ContinuationEquationContinuity
