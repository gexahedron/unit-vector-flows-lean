module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback

/-!
# Native C0 continuity of the actual compact physical phase

For either breaking sign, the native-map continuity on the original
source ball forces operator-norm continuity of the actual alignment.
The same source gauge then gives dual-norm continuity of the physical
phase functional on the entire supplied native neighborhood.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] assemblyJetProper
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {Dart : Type} [Fintype Dart]
  {form : SmoothTwoForm (sphereProductModel Dart) (Dart → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (Dart → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel Dart) (Dart → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (Dart → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

local notation "Fibre" => (Dart → EuclideanSpace ℝ (Fin 2))

section Negative

variable {input : C(ChordInterval, Dart → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  {T : NegativeCompactFrames lowerBrane upperBrane δ C w u}

namespace NegativeCompactPhase

variable (F : NegativeCompactPhase T)

/-- The literal native C0 contract on the same source ball gives
norm-continuity of the actual negative alignment on its entire
neighborhood of the original compact family. -/
theorem continuousOn_comparison_of_native
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (N : Set G.neighborhood) (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
      (T.frames q.val (F.start_le.trans q.val.property)).tube.region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood ×
          StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
        (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
          ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)) :
    ContinuousOn (fun q : G.neighborhood ↦
      (F.comparison q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
  have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hreference : negativeEndPoint F.neck F.phase.anchor ∈ openStrip := by
    exact F.phase.anchor_mem.2
  have hpoint : Continuous (fun R : Ici F.neck ↦
      negativeEndPoint R F.phase.anchor) :=
    (continuous_const.sub continuous_subtype_val).prodMk continuous_const
  apply JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_alignment_of_native
    (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube)
    G hδ (T.frames F.neck F.start_le).tube F.phase.chart
    F.phase.chart_source F.phase.chart_graph
    (negativeEndPoint F.neck F.phase.anchor) hreference
    (fun R : Ici F.neck ↦ negativeEndPoint R F.phase.anchor) hpoint
    (fun R ↦ negativeEndPoint_closed R hz₀) F.comparison
    (fun R ↦ (T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm)
    ?_ N ?_ ρ hρ hregion hnative
  · intro R v hv
    have hRlarge := F.width_neck.trans R.property
    simpa only [comparison] using
      negative_end_tube_comparison T hNatural R F.neck
        (F.start_le.trans R.property) F.start_le
        F.phase.anchor F.phase.anchor hz₀ hz₀
        (componentPhaseWindow_negative_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2 v hv
  · intro q _hq
    exact F.phase.anchor_mem.2

/-- The actual scalar phase covector, pulled back by the equation's
same weighted source gauge, varies continuously in dual norm on the
same native C0 neighborhood. The original source ball is retained,
and no feature-continuity hypothesis is added. -/
theorem continuousOn_pulled_functional_of_native
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (N : Set G.neighborhood) (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
      (T.frames q.val (F.start_le.trans q.val.property)).tube.region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood ×
          StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
        (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
          ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)) :
    ContinuousOn (fun q : G.neighborhood ↦
      (F.functional hδ q.val).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N :=
  F.phase.continuousOn_pulled_functional G hδ
    (fun q ↦ (q.val : ℝ)) N (continuous_subtype_val.comp continuous_subtype_val).continuousOn
    (fun q ↦ F.comparison q.val)
    (F.continuousOn_comparison_of_native hNatural G hδ N ρ hρ hregion hnative)


/-- The same supplied native C0 contract provides an open phase
neighbourhood and preserves its full original C0 and source-ball
clauses. The dual phase covector uses its very same source gauge. -/
theorem exists_native_phase_neighborhood
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (hNative : HasLocalGaugeNativeC0
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube) G hδ) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G.neighborhood), IsOpen N ∧
      (⟨R₀, G.base_mem⟩ : G.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
        (T.frames q.val (F.start_le.trans q.val.property)).tube.region) ∧
      ContinuousOn
        (fun p : G.neighborhood ×
            StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
          (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
            ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ) ∧
      ContinuousOn (fun q : G.neighborhood ↦
        (F.functional hδ q.val).comp
          ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N := by
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, hnative⟩ := hNative
  exact ⟨ρ, hρ, N, hN, hbase, hregion, hnative,
    F.continuousOn_pulled_functional_of_native hNatural G hδ N ρ hρ hregion hnative⟩

/-- Raise only the neck threshold. The original equation gauge on
the original ray is pulled back literally, keeping its source ball,
native maps and C0 neighbourhood while adding dual phase continuity.
No replacement equation gauge or frame family is chosen. -/
theorem exists_original_gauge_phase_neighborhood
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes)
      (neckRayInclusion F.start_le R₀))
    (hδ : 0 ≤ δ)
    (hNative : HasLocalGaugeNativeC0
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) G hδ) :
    let G' := G.pullbackParameters (neckRayInclusion F.start_le)
      (continuous_neckRayInclusion F.start_le) R₀
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G'.neighborhood), IsOpen N ∧
      (⟨R₀, G'.base_mem⟩ : G'.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G'.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
        (T.frames q.val (F.start_le.trans q.val.property)).tube.region) ∧
      ContinuousOn
        (fun p : G'.neighborhood ×
            StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
          (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
            ((G'.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ) ∧
      ContinuousOn (fun q : G'.neighborhood ↦
        (F.functional hδ q.val).comp
          ((G'.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N := by
  let G' := G.pullbackParameters (neckRayInclusion F.start_le)
    (continuous_neckRayInclusion F.start_le) R₀
  have h' : HasLocalGaugeNativeC0
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube) G' hδ :=
    HasLocalGaugeNativeC0.pullbackParameters
      (neckRayInclusion F.start_le) (continuous_neckRayInclusion F.start_le) R₀ G
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ hNative
  exact F.exists_native_phase_neighborhood hNatural G' hδ h'

end NegativeCompactPhase

end Negative

section Positive

variable {output : C(ChordInterval, Dart → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}

namespace PositiveCompactPhase

variable (F : PositiveCompactPhase T)

/-- The literal native C0 contract on the same source ball gives
norm-continuity of the actual positive alignment on its entire
neighborhood of the original compact family. -/
theorem continuousOn_comparison_of_native
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (N : Set G.neighborhood) (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
      (T.frames q.val (F.start_le.trans q.val.property)).tube.region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood ×
          StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
        (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
          ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)) :
    ContinuousOn (fun q : G.neighborhood ↦
      (F.comparison q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
  have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hreference : positiveEndPoint F.neck F.phase.anchor ∈ openStrip := by
    exact F.phase.anchor_mem.2
  have hpoint : Continuous (fun R : Ici F.neck ↦
      positiveEndPoint R F.phase.anchor) :=
    (continuous_const.add continuous_subtype_val).prodMk continuous_const
  apply JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_alignment_of_native
    (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube)
    G hδ (T.frames F.neck F.start_le).tube F.phase.chart
    F.phase.chart_source F.phase.chart_graph
    (positiveEndPoint F.neck F.phase.anchor) hreference
    (fun R : Ici F.neck ↦ positiveEndPoint R F.phase.anchor) hpoint
    (fun R ↦ positiveEndPoint_closed R hz₀) F.comparison
    (fun R ↦ (T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm)
    ?_ N ?_ ρ hρ hregion hnative
  · intro R v hv
    have hRlarge := F.width_neck.trans R.property
    simpa only [comparison] using
      positive_end_tube_comparison T hNatural R F.neck
        (F.start_le.trans R.property) F.start_le
        F.phase.anchor F.phase.anchor hz₀ hz₀
        (componentPhaseWindow_positive_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2 v hv
  · intro q _hq
    exact F.phase.anchor_mem.2

/-- The actual scalar phase covector, pulled back by the equation's
same weighted source gauge, varies continuously in dual norm on the
same native C0 neighborhood. The original source ball is retained,
and no feature-continuity hypothesis is added. -/
theorem continuousOn_pulled_functional_of_native
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (N : Set G.neighborhood) (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
      (T.frames q.val (F.start_le.trans q.val.property)).tube.region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood ×
          StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
        (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
          ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall
        (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)) :
    ContinuousOn (fun q : G.neighborhood ↦
      (F.functional hδ q.val).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N :=
  F.phase.continuousOn_pulled_functional G hδ
    (fun q ↦ -(q.val : ℝ)) N (continuous_subtype_val.comp continuous_subtype_val).neg.continuousOn
    (fun q ↦ F.comparison q.val)
    (F.continuousOn_comparison_of_native hNatural G hδ N ρ hρ hregion hnative)


/-- The same supplied native C0 contract provides an open phase
neighbourhood and preserves its full original C0 and source-ball
clauses. The dual phase covector uses its very same source gauge. -/
theorem exists_native_phase_neighborhood
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ)
    (hNative : HasLocalGaugeNativeC0
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube) G hδ) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G.neighborhood), IsOpen N ∧
      (⟨R₀, G.base_mem⟩ : G.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
        (T.frames q.val (F.start_le.trans q.val.property)).tube.region) ∧
      ContinuousOn
        (fun p : G.neighborhood ×
            StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
          (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
            ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ) ∧
      ContinuousOn (fun q : G.neighborhood ↦
        (F.functional hδ q.val).comp
          ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N := by
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, hnative⟩ := hNative
  exact ⟨ρ, hρ, N, hN, hbase, hregion, hnative,
    F.continuousOn_pulled_functional_of_native hNatural G hδ N ρ hρ hregion hnative⟩

/-- Raise only the neck threshold. The original equation gauge on
the original ray is pulled back literally, keeping its source ball,
native maps and C0 neighbourhood while adding dual phase continuity.
No replacement equation gauge or frame family is chosen. -/
theorem exists_original_gauge_phase_neighborhood
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes)
      (neckRayInclusion F.start_le R₀))
    (hδ : 0 ≤ δ)
    (hNative : HasLocalGaugeNativeC0
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) G hδ) :
    let G' := G.pullbackParameters (neckRayInclusion F.start_le)
      (continuous_neckRayInclusion F.start_le) R₀
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G'.neighborhood), IsOpen N ∧
      (⟨R₀, G'.base_mem⟩ : G'.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G'.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ)
        (T.frames q.val (F.start_le.trans q.val.property)).tube.region) ∧
      ContinuousOn
        (fun p : G'.neighborhood ×
            StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4 ↦
          (T.frames p.1.val (F.start_le.trans p.1.val.property)).tube.map
            ((G'.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (T.frames R₀ (F.start_le.trans R₀.property)).planes 4) ρ) ∧
      ContinuousOn (fun q : G'.neighborhood ↦
        (F.functional hδ q.val).comp
          ((G'.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N := by
  let G' := G.pullbackParameters (neckRayInclusion F.start_le)
    (continuous_neckRayInclusion F.start_le) R₀
  have h' : HasLocalGaugeNativeC0
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).tube) G' hδ :=
    HasLocalGaugeNativeC0.pullbackParameters
      (neckRayInclusion F.start_le) (continuous_neckRayInclusion F.start_le) R₀ G
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ hNative
  exact F.exists_native_phase_neighborhood hNatural G' hδ h'

end PositiveCompactPhase

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

