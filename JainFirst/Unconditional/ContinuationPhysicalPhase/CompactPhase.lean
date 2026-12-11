module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity

/-!
# The original physical one-phase slices for compact continuation breakings

A single reference neck fixes the actual normalized smooth physical phase.
At every later neck its pullback is nonzero on the original weighted source,
with a closed kernel of codimension one. Continuity holds through any supplied
continuous weighted source gauge, hence through the equation's same gauge.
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
  (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- Fixed physical phase data from the same retained negative family.
The threshold and the reference neck coincide; only thresholds increase. -/
structure NegativeCompactPhase where
  neck : ℝ
  start_le : T.start ≤ neck
  phase : OriginalReferencePhase u (T.frames neck start_le).tube neck
  width_neck : 2 * (phase.width + 1) ≤ neck

/-- Every originally allowed nonstationary negative end admits one
fixed normalized smooth physical phase with the original tube radius. -/
theorem nonempty_negativeCompactPhase (hu : u.Nonstationary) :
    Nonempty (NegativeCompactPhase T) := by
  obtain ⟨B, hB, z₀, hz₀, _, R₀, hR₀, hlarge, χ, J,
    hsource, hgraph, hJS, _, hnorm, hsmooth, _, hcentre⟩ :=
    exists_negative_compact_physical_reference T hu
  let phase : OriginalReferencePhase u (T.frames R₀ hR₀).tube R₀ := {
    width := B
    width_pos := hB
    anchor := z₀
    anchor_mem := hz₀
    test := J
    test_support := hJS
    chart := χ
    chart_source := by simpa only [(T.frames R₀ hR₀).tube_radius] using hsource
    chart_graph := hgraph
    centre := by
      intro z hz
      simpa only [negativeEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
    normalized := by
      have hshift : (fun z : Point ↦ z - (R₀, 0)) = negativeEndPoint R₀ := by
        funext z
        exact negativeEndPoint_eq_sub R₀ z
      rw [← hshift] at hnorm
      exact hnorm
    physical_covector_smooth := by simpa only [negativeEndPoint_eq_sub] using hsmooth }
  exact ⟨{ neck := R₀, start_le := hR₀, phase := phase, width_neck := hlarge }⟩

namespace NegativeCompactPhase

variable {T} (F : NegativeCompactPhase T)

/-- The literal original-fibre isometry determined by the fixed anchor. -/
def comparison (R : Ici F.neck) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  negativeEndComparison T R F.neck (F.start_le.trans R.property) F.start_le F.phase.anchor

/-- The nonzero covector on the retained original source at this neck. -/
def functional (hδ : 0 ≤ δ) (R : Ici F.neck) :
    StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 →L[ℝ] ℝ :=
  F.phase.functional hδ R.val (F.comparison R)

theorem functional_ne_zero (hδ : 0 ≤ δ) (R : Ici F.neck) :
    F.functional hδ R ≠ 0 :=
  F.phase.functional_nonzero hδ R.val (F.comparison R)

/-- The phase-zero source is the kernel of this exact physical functional. -/
def slice (hδ : 0 ≤ δ) (R : Ici F.neck) :
    Submodule ℝ (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4) :=
  (F.functional hδ R).ker

theorem slice_closed_codim_one (hδ : 0 ≤ δ) (R : Ici F.neck) :
    IsClosed (F.slice hδ R :
      Set (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)) ∧
      Module.finrank ℝ
        (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 ⧸
          F.slice hδ R) = 1 :=
  F.phase.kernel_closed_codim_one hδ R.val (F.comparison R)

/-- The fixed physical phase agrees exactly with its linear functional
on every original regional state, with the original negative shift. -/
theorem pullback
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hδ : 0 ≤ δ) (R : Ici F.neck)
    (ξ : StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)
    (hξ : ξ ∈ (T.frames R (F.start_le.trans R.property)).tube.region) :
    shiftedPhysicalMap R.val ((T.frames R (F.start_le.trans R.property)).tube.map ξ) ∈
        F.phase.domain ∧
      F.phase.phase
        (shiftedPhysicalMap R.val ((T.frames R (F.start_le.trans R.property)).tube.map ξ)) =
        F.functional hδ R ξ := by
  apply F.phase.pullback hδ (T.frames R (F.start_le.trans R.property)).tube
    R.val (F.comparison R)
    ((T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm) ?_ ξ hξ
  intro z hz v hv
  have hlarge := F.width_neck.trans R.property
  simpa only [negativeEndPoint_eq_sub, comparison] using
    negative_end_tube_comparison T hNatural R F.neck
      (F.start_le.trans R.property) F.start_le F.phase.anchor z
      (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
      (componentPhaseWindow_negative_plateau hlarge F.phase.anchor_mem).2
      (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2
      (componentPhaseWindow_negative_plateau hlarge hz).2
      (componentPhaseWindow_negative_plateau F.width_neck hz).2 v hv

/-- Norm-continuity is derived for this exact isometry, without a new
alignment-continuity hypothesis or a changed source. -/
theorem continuous_comparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features)) :
    Continuous (fun R : Ici F.neck ↦
      (F.comparison R).toContinuousLinearEquiv.toContinuousLinearMap) :=
  continuous_negativeEndComparison T hNatural hFeatures F.neck F.start_le
    F.neck F.start_le F.phase.anchor (Ioo_subset_Icc_self F.phase.anchor_mem.2)
    (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2

/-- The equation's original gauge may be supplied directly (restricted
to the later ray by its literal parameter pullback). The same functional
then varies continuously in the dual norm. -/
theorem continuous_pulled_functional
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    (hδ : 0 ≤ δ) {a : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) a) :
    Continuous (fun q : G.neighborhood ↦ (F.functional hδ q.val).comp
      ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  exact F.phase.continuous_pulled_functional G hδ (fun q ↦ q.val.val)
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun q ↦ F.comparison q.val)
    ((F.continuous_comparison hNatural hFeatures).comp continuous_subtype_val)

end NegativeCompactPhase

end Negative

section Positive

variable {output : C(ChordInterval, Dart → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

/-- Fixed physical phase data from the same retained positive family.
The threshold and the reference neck coincide; only thresholds increase. -/
structure PositiveCompactPhase where
  neck : ℝ
  start_le : T.start ≤ neck
  phase : OriginalReferencePhase u (T.frames neck start_le).tube (-neck)
  width_neck : 2 * (phase.width + 1) ≤ neck

/-- Every originally allowed nonstationary positive end admits one
fixed normalized smooth physical phase with the original tube radius. -/
theorem nonempty_positiveCompactPhase (hu : u.Nonstationary) :
    Nonempty (PositiveCompactPhase T) := by
  obtain ⟨B, hB, z₀, hz₀, _, R₀, hR₀, hlarge, χ, J,
    hsource, hgraph, hJS, _, hnorm, hsmooth, _, hcentre⟩ :=
    exists_positive_compact_physical_reference T hu
  let phase : OriginalReferencePhase u (T.frames R₀ hR₀).tube (-R₀) := {
    width := B
    width_pos := hB
    anchor := z₀
    anchor_mem := hz₀
    test := J
    test_support := hJS
    chart := χ
    chart_source := by simpa only [(T.frames R₀ hR₀).tube_radius] using hsource
    chart_graph := hgraph
    centre := by
      intro z hz
      simpa only [positiveEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
    normalized := by
      have hshift : (fun z : Point ↦ z - (-R₀, 0)) = positiveEndPoint R₀ := by
        funext z
        exact positiveEndPoint_eq_sub R₀ z
      rw [← hshift] at hnorm
      exact hnorm
    physical_covector_smooth := by simpa only [positiveEndPoint_eq_sub] using hsmooth }
  exact ⟨{ neck := R₀, start_le := hR₀, phase := phase, width_neck := hlarge }⟩

namespace PositiveCompactPhase

variable {T} (F : PositiveCompactPhase T)

/-- The literal original-fibre isometry determined by the fixed anchor. -/
def comparison (R : Ici F.neck) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  positiveEndComparison T R F.neck (F.start_le.trans R.property) F.start_le F.phase.anchor

/-- The nonzero covector on the retained original source at this neck. -/
def functional (hδ : 0 ≤ δ) (R : Ici F.neck) :
    StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 →L[ℝ] ℝ :=
  F.phase.functional hδ (-R.val) (F.comparison R)

theorem functional_ne_zero (hδ : 0 ≤ δ) (R : Ici F.neck) :
    F.functional hδ R ≠ 0 :=
  F.phase.functional_nonzero hδ (-R.val) (F.comparison R)

/-- The phase-zero source is the kernel of this exact physical functional. -/
def slice (hδ : 0 ≤ δ) (R : Ici F.neck) :
    Submodule ℝ (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4) :=
  (F.functional hδ R).ker

theorem slice_closed_codim_one (hδ : 0 ≤ δ) (R : Ici F.neck) :
    IsClosed (F.slice hδ R :
      Set (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)) ∧
      Module.finrank ℝ
        (StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4 ⧸
          F.slice hδ R) = 1 :=
  F.phase.kernel_closed_codim_one hδ (-R.val) (F.comparison R)

/-- The fixed physical phase agrees exactly with its linear functional
on every original regional state, with the original positive shift. -/
theorem pullback
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hδ : 0 ≤ δ) (R : Ici F.neck)
    (ξ : StripW1p δ (T.frames R (F.start_le.trans R.property)).planes 4)
    (hξ : ξ ∈ (T.frames R (F.start_le.trans R.property)).tube.region) :
    shiftedPhysicalMap (-R.val) ((T.frames R (F.start_le.trans R.property)).tube.map ξ) ∈
        F.phase.domain ∧
      F.phase.phase
        (shiftedPhysicalMap (-R.val) ((T.frames R (F.start_le.trans R.property)).tube.map ξ)) =
        F.functional hδ R ξ := by
  apply F.phase.pullback hδ (T.frames R (F.start_le.trans R.property)).tube
    (-R.val) (F.comparison R)
    ((T.frames R (F.start_le.trans R.property)).tube_radius.trans
      (T.frames F.neck F.start_le).tube_radius.symm) ?_ ξ hξ
  intro z hz v hv
  have hlarge := F.width_neck.trans R.property
  simpa only [positiveEndPoint_eq_sub, comparison] using
    positive_end_tube_comparison T hNatural R F.neck
      (F.start_le.trans R.property) F.start_le F.phase.anchor z
      (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
      (componentPhaseWindow_positive_plateau hlarge F.phase.anchor_mem).2
      (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2
      (componentPhaseWindow_positive_plateau hlarge hz).2
      (componentPhaseWindow_positive_plateau F.width_neck hz).2 v hv

/-- Norm-continuity is derived for this exact isometry, without a new
alignment-continuity hypothesis or a changed source. -/
theorem continuous_comparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features)) :
    Continuous (fun R : Ici F.neck ↦
      (F.comparison R).toContinuousLinearEquiv.toContinuousLinearMap) :=
  continuous_positiveEndComparison T hNatural hFeatures F.neck F.start_le
    F.neck F.start_le F.phase.anchor (Ioo_subset_Icc_self F.phase.anchor_mem.2)
    (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2

/-- The equation's original gauge may be supplied directly (restricted
to the later ray by its literal parameter pullback). The same functional
then varies continuously in the dual norm. -/
theorem continuous_pulled_functional
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    (hδ : 0 ≤ δ) {a : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici F.neck ↦ (T.frames R (F.start_le.trans R.property)).planes) a) :
    Continuous (fun q : G.neighborhood ↦ (F.functional hδ q.val).comp
      ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  exact F.phase.continuous_pulled_functional G hδ (fun q ↦ (-q.val.val))
    (continuous_subtype_val.comp continuous_subtype_val).neg
    (fun q ↦ F.comparison q.val)
    ((F.continuous_comparison hNatural hFeatures).comp continuous_subtype_val)

end PositiveCompactPhase

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

