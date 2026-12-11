module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase

/-!
# Physical phases on the original moving continuation families

For either moving direction and either breaking sign, one reference neck
of the given retained family fixes the physical phase. Its pullback is
exactly the constructed nonzero continuous linear functional on every
state in each later original coordinate region. The kernel is closed of
codimension one. Any given continuous weighted source gauge on the later
ray gives norm continuity of the pulled-back functional.

The family, source spaces, endpoint paths, physical tubes and full radii
are the original ones. Only the neck threshold is raised.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- One actual reference phase inside the given negative moving family. -/
structure NegativeMovingPhase where
  neck : ℝ
  start_le : T.start ≤ neck
  phase : OriginalReferencePhase u (T.frames neck start_le).tube neck
  window_neck : 2 * (phase.width + 1) ≤ neck

/-- The nonstationary original component supplies the fixed physical
phase of the same given moving family. -/
theorem nonempty_negativeMovingPhase (hu : u.Nonstationary) :
    Nonempty (NegativeMovingPhase T) := by
  obtain ⟨B, hB, z₀, hz₀, _hn, R₀, hR₀, hlarge, χ, J, hχsource, hχgraph,
    hJS, _hJnonneg, hJone, hJsmooth, _hJcompact, hcentre⟩ :=
    exists_negative_moving_physical_reference T hu
  let p : OriginalReferencePhase u (T.frames R₀ hR₀).tube R₀ :=
    { width := B
      width_pos := hB
      anchor := z₀
      anchor_mem := hz₀
      test := J
      test_support := hJS
      chart := χ
      chart_source := by
        simpa only [(T.frames R₀ hR₀).tube_radius] using hχsource
      chart_graph := hχgraph
      centre := by
        intro z hz
        simpa only [negativeEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
      normalized := by
        have hshift : (fun z : Point ↦ z - (R₀, 0)) = negativeEndPoint R₀ :=
          funext (negativeEndPoint_eq_sub R₀)
        rw [← hshift] at hJone
        exact hJone
      physical_covector_smooth := by
        simpa only [negativeEndPoint_eq_sub] using hJsmooth }
  exact ⟨{ neck := R₀, start_le := hR₀, phase := p, window_neck := hlarge }⟩

namespace NegativeMovingPhase

variable {T} (F : NegativeMovingPhase T)

/-- The given current fibre is compared with the fixed reference fibre. -/
def alignment (R : Ici F.neck) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  negativeMovingEndComparison T R F.neck (F.start_le.trans R.property) F.start_le
    F.phase.anchor

/-- The actual scalar functional on the original weighted source. -/
def functional (hδ : 0 ≤ δ) (R : Ici F.neck) :
    StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 →L[ℝ] ℝ :=
  F.phase.functional hδ R (F.alignment R)

theorem functional_nonzero (hδ : 0 ≤ δ) (R : Ici F.neck) :
    F.functional hδ R ≠ 0 :=
  F.phase.functional_nonzero hδ R (F.alignment R)

theorem functional_surjective (hδ : 0 ≤ δ) (R : Ici F.neck) :
    Surjective (F.functional hδ R) :=
  sourceFunctional_surjective F.phase.test hδ R
    (F.alignment R).toContinuousLinearEquiv F.phase.normalized

/-- The zero-phase slice is a closed codimension-one subspace in
the original completed weighted source. -/
theorem kernel_closed_codim_one (hδ : 0 ≤ δ) (R : Ici F.neck) :
    IsClosed ((F.functional hδ R).ker :
      Set (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)) ∧
      Module.finrank ℝ
        (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 ⧸
          (F.functional hδ R).ker) = 1 :=
  F.phase.kernel_closed_codim_one hδ R (F.alignment R)

/-- Exact physical phase pullback on every state of the entire original
current tube region, without reducing its fibre radius. -/
theorem pullback
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hδ : 0 ≤ δ) (R : Ici F.neck)
    (x : StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)
    (hx : x ∈ (T.frames R (F.start_le.trans R.property)).tube.region) :
    shiftedPhysicalMap R ((T.frames R (F.start_le.trans R.property)).tube.map x) ∈
        F.phase.domain ∧
      F.phase.phase
          (shiftedPhysicalMap R ((T.frames R (F.start_le.trans R.property)).tube.map x)) =
        F.functional hδ R x := by
  refine F.phase.pullback hδ (T.frames R (F.start_le.trans R.property)).tube R
    (F.alignment R) ?_ ?_ x hx
  · exact (T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm
  · intro z hz v hv
    have hz₀ : F.phase.anchor ∈ Floer.closedStrip :=
      Ioo_subset_Icc_self F.phase.anchor_mem.2
    have hz' : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
    have hRlarge := F.window_neck.trans R.property
    simpa only [negativeEndPoint_eq_sub, alignment] using
      negative_moving_end_tube_comparison T hNatural R F.neck
        (F.start_le.trans R.property) F.start_le F.phase.anchor z hz₀ hz'
        (componentPhaseWindow_negative_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau F.window_neck F.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau hRlarge hz).2
        (componentPhaseWindow_negative_plateau F.window_neck hz).2 v hv

/-- Operator-norm continuity of the same original full-fibre alignment. -/
theorem continuous_alignment
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features)) :
    Continuous (fun R : Ici F.neck ↦
      (F.alignment R).toContinuousLinearEquiv.toContinuousLinearMap) :=
  continuous_negativeMovingEndComparison T hNatural hFeatures
    F.neck F.start_le F.neck F.start_le F.phase.anchor
    (Ioo_subset_Icc_self F.phase.anchor_mem.2)
    (componentPhaseWindow_negative_plateau F.window_neck F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau F.window_neck F.phase.anchor_mem).2

/-- Norm continuity after any given original continuous weighted source
gauge. This includes the equation's own gauge restricted to this ray. -/
theorem continuous_pulled_functional
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ) :
    Continuous (fun q : G.neighborhood ↦
      (F.functional hδ q.val).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  F.phase.continuous_pulled_functional G hδ
    (fun q ↦ (q.val : ℝ)) (continuous_subtype_val.comp continuous_subtype_val)
    (fun q ↦ F.alignment q.val)
    ((F.continuous_alignment hNatural hFeatures).comp continuous_subtype_val)

end NegativeMovingPhase

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- One actual reference phase inside the given positive moving family. -/
structure PositiveMovingPhase where
  neck : ℝ
  start_le : T.start ≤ neck
  phase : OriginalReferencePhase u (T.frames neck start_le).tube (-neck)
  window_neck : 2 * (phase.width + 1) ≤ neck

/-- The nonstationary original component supplies the fixed physical
phase of the same given moving family. -/
theorem nonempty_positiveMovingPhase (hu : u.Nonstationary) :
    Nonempty (PositiveMovingPhase T) := by
  obtain ⟨B, hB, z₀, hz₀, _hn, R₀, hR₀, hlarge, χ, J, hχsource, hχgraph,
    hJS, _hJnonneg, hJone, hJsmooth, _hJcompact, hcentre⟩ :=
    exists_positive_moving_physical_reference T hu
  let p : OriginalReferencePhase u (T.frames R₀ hR₀).tube (-R₀) :=
    { width := B
      width_pos := hB
      anchor := z₀
      anchor_mem := hz₀
      test := J
      test_support := hJS
      chart := χ
      chart_source := by
        simpa only [(T.frames R₀ hR₀).tube_radius] using hχsource
      chart_graph := hχgraph
      centre := by
        intro z hz
        simpa only [positiveEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
      normalized := by
        have hshift : (fun z : Point ↦ z - (-R₀, 0)) = positiveEndPoint R₀ :=
          funext (positiveEndPoint_eq_sub R₀)
        rw [← hshift] at hJone
        exact hJone
      physical_covector_smooth := by
        simpa only [positiveEndPoint_eq_sub] using hJsmooth }
  exact ⟨{ neck := R₀, start_le := hR₀, phase := p, window_neck := hlarge }⟩

namespace PositiveMovingPhase

variable {T} (F : PositiveMovingPhase T)

/-- The given current fibre is compared with the fixed reference fibre. -/
def alignment (R : Ici F.neck) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  positiveMovingEndComparison T R F.neck (F.start_le.trans R.property) F.start_le
    F.phase.anchor

/-- The actual scalar functional on the original weighted source. -/
def functional (hδ : 0 ≤ δ) (R : Ici F.neck) :
    StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 →L[ℝ] ℝ :=
  F.phase.functional hδ (-R.val) (F.alignment R)

theorem functional_nonzero (hδ : 0 ≤ δ) (R : Ici F.neck) :
    F.functional hδ R ≠ 0 :=
  F.phase.functional_nonzero hδ (-R.val) (F.alignment R)

theorem functional_surjective (hδ : 0 ≤ δ) (R : Ici F.neck) :
    Surjective (F.functional hδ R) :=
  sourceFunctional_surjective F.phase.test hδ (-R.val)
    (F.alignment R).toContinuousLinearEquiv F.phase.normalized

/-- The zero-phase slice is a closed codimension-one subspace in
the original completed weighted source. -/
theorem kernel_closed_codim_one (hδ : 0 ≤ δ) (R : Ici F.neck) :
    IsClosed ((F.functional hδ R).ker :
      Set (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)) ∧
      Module.finrank ℝ
        (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 ⧸
          (F.functional hδ R).ker) = 1 :=
  F.phase.kernel_closed_codim_one hδ (-R.val) (F.alignment R)

/-- Exact physical phase pullback on every state of the entire original
current tube region, without reducing its fibre radius. -/
theorem pullback
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hδ : 0 ≤ δ) (R : Ici F.neck)
    (x : StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)
    (hx : x ∈ (T.frames R (F.start_le.trans R.property)).tube.region) :
    shiftedPhysicalMap (-R.val) ((T.frames R (F.start_le.trans R.property)).tube.map x) ∈
        F.phase.domain ∧
      F.phase.phase
          (shiftedPhysicalMap (-R.val) ((T.frames R (F.start_le.trans R.property)).tube.map x)) =
        F.functional hδ R x := by
  refine F.phase.pullback hδ (T.frames R (F.start_le.trans R.property)).tube (-R.val)
    (F.alignment R) ?_ ?_ x hx
  · exact (T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm
  · intro z hz v hv
    have hz₀ : F.phase.anchor ∈ Floer.closedStrip :=
      Ioo_subset_Icc_self F.phase.anchor_mem.2
    have hz' : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
    have hRlarge := F.window_neck.trans R.property
    simpa only [positiveEndPoint_eq_sub, alignment] using
      positive_moving_end_tube_comparison T hNatural R F.neck
        (F.start_le.trans R.property) F.start_le F.phase.anchor z hz₀ hz'
        (componentPhaseWindow_positive_plateau hRlarge F.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau F.window_neck F.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau hRlarge hz).2
        (componentPhaseWindow_positive_plateau F.window_neck hz).2 v hv

/-- Operator-norm continuity of the same original full-fibre alignment. -/
theorem continuous_alignment
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features)) :
    Continuous (fun R : Ici F.neck ↦
      (F.alignment R).toContinuousLinearEquiv.toContinuousLinearMap) :=
  continuous_positiveMovingEndComparison T hNatural hFeatures
    F.neck F.start_le F.neck F.start_le F.phase.anchor
    (Ioo_subset_Icc_self F.phase.anchor_mem.2)
    (componentPhaseWindow_positive_plateau F.window_neck F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau F.window_neck F.phase.anchor_mem).2

/-- Norm continuity after any given original continuous weighted source
gauge. This includes the equation's own gauge restricted to this ray. -/
theorem continuous_pulled_functional
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    {R₀ : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) R₀)
    (hδ : 0 ≤ δ) :
    Continuous (fun q : G.neighborhood ↦
      (F.functional hδ q.val).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  F.phase.continuous_pulled_functional G hδ
    (fun q ↦ -(q.val : ℝ)) (continuous_subtype_val.comp continuous_subtype_val).neg
    (fun q ↦ F.alignment q.val)
    ((F.continuous_alignment hNatural hFeatures).comp continuous_subtype_val)

end PositiveMovingPhase

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

