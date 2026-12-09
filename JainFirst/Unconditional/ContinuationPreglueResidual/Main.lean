module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Moving
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Preglue residual decay at the original paper weight

The original endpoint-rate suppliers give one common rate above the original
weight for the two pieces. Their original full-chord jets give first-jet decay
in the exact retained chord-flow chart. The physical splice estimate and the
uniform frame/readout estimate therefore bound the value at zero of the same
retained nonlinear section.

The final statement covers every member of every one of the nine original
`PaperContinuation` constructors and every admissible retained frame family.
It also specializes to the already published `retainedPaperFrames` choice.
There is no new rate, coordinate-tail, physical-residual, or frame estimate
among the hypotheses of either final paper theorem.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

section Generic

variable {E H M V A F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {δ : ℝ} {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

/-- Positive exponential decay of the actual value at zero of one fixed
retained family. Both constants are chosen before the neck length and the
same estimate holds for every proof that the neck is admissible. -/
def ResidualDecay {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily i F K δ lower upper lowerBrane upperBrane input output preglue) :
    Prop :=
  ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
    ‖(T.frames R hR).sectionMap 0‖ ≤ C * Real.exp (-(κ * R))

/-- Every original negative family has residual decay at its unchanged
weight, using only the original endpoint supplier and exact collar. -/
theorem negative_residual_of_original_weight
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ResidualDecay T.toBreakingFrameFamily := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨hκ, C₀, hC₀, hbound⟩ :=
    negative_retained_residual_exp T hδ hgap (add_pos hBu hBw) hu' hw'
  exact ⟨(rate - δ) / 2, hκ, C₀, hC₀, hbound⟩

/-- Every original positive family has residual decay at the same
unchanged weight, using the other original exact endpoint collar. -/
theorem positive_residual_of_original_weight
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ResidualDecay T.toBreakingFrameFamily := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨hκ, C₀, hC₀, hbound⟩ :=
    positive_retained_residual_exp T hδ hgap (add_pos hBu hBw) hw' hu'
  exact ⟨(rate - δ) / 2, hκ, C₀, hC₀, hbound⟩

end Generic

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactResidualJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs and all matched pairs, about the exact sections of one
given original compact family. -/
def CompactResidualBounds
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u, ResidualDecay (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ output x y w u, ResidualDecay (T.positive output x y w u).toBreakingFrameFamily)

/-- The two original endpoint suppliers and exact collars discharge
every residual bound for any retained compact family. -/
theorem compactResidualBounds [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hRate : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    CompactResidualBounds T := by
  constructor
  · intro input x y w u
    exact negative_residual_of_original_weight
      (T.negative input x y w u).toNegativeBreakingFrames hδ hRate.1 hm
  · intro output x y w u
    exact positive_residual_of_original_weight
      (T.positive output x y w u).toPositiveBreakingFrames hδ hRate.2 hp

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance movingResidualBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingResidualBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingResidualFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingResidualFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingResidualJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingResidualJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs and all matched pairs for one given original moving
family, with its fixed forward/backward choice and original weight. -/
def MovingResidualBounds
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u, ResidualDecay (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ output x y w u, ResidualDecay (T.positive output x y w u).toBreakingFrameFamily)

/-- The same argument applies to every admissible moving family; target
compactness and continuity of the per-neck choices are not hypotheses. -/
theorem movingResidualBounds [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hRate : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    MovingResidualBounds T := by
  constructor
  · intro input x y w u
    exact negative_residual_of_original_weight
      (T.negative input x y w u).toNegativeBreakingFrames hδ hRate.1 hm
  · intro output x y w u
    exact positive_residual_of_original_weight
      (T.positive output x y w u).toPositiveBreakingFrames hδ hRate.2 hp

end Moving

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

local instance residualMainTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance residualMainTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The original residual-decay contract for all nine stored problems.
Each branch quantifies every member of its original family and bounds the
actual sections of the supplied retained frames, without reselection. -/
def PaperResidualBounds (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactResidualBounds (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingResidualBounds (T c)

/-- **Action `continuation-maps--breaking-preglue-error`.** Every member
of every original paper continuation family, both signs and every matched
breaking, has exponentially small residual in the actual retained `StripLp 4`
norm. The weight is the supplied original packet weight; the coordinates,
full end paths, physical boundary tracks, preglues, tube frames and restored
nonlinear sections are all the original ones. The statement holds for every
admissible retained family, including a later neck-continuous choice. -/
theorem paperResidualBounds (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperResidualBounds hQ W ordinaryAxes F aL δ problem T := by
  have hδ : 0 ≤ δ := hWeight.1.1.1.le
  have hRate := paperRateSuppliers hQ W ordinaryAxes F aL hWeight problem
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactPhysical i Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactFinal i Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactResidualBounds (T b) hδ hRate
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingResidualBounds (T c) hδ hRate
        (movingNegativeExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_negative c)
          forward s Kf.lower_negative_collar)
        (movingPositiveExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_positive c)
          forward s Kf.lower_positive_collar)

/-- The residual theorem for the very same `retainedPaperFrames` choice
already used by the original paper consumers, at the same retained weight. -/
theorem retainedPaperResidualBounds (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperResidualBounds hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperResidualBounds hQ W ordinaryAxes F aL hWeight problem _

end Paper

end JainFirst.Unconditional.ContinuationPreglueResidual
