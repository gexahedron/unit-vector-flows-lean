module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity

/-!
# Complete physical phase slices for the original paper families

The output retains one fixed normalized smooth compact physical
covector, its fixed physical phase, the literal nonzero source
functional and whole-region pullback, a closed codimension-one kernel,
and local dual-norm continuity through the same original equation
gauges. All families, endpoint paths, weights and trace spaces are
supplied original data. Only the neck threshold is raised.

The predecessor interface contains only full-fibre readout naturality
and availability of the original local native C0 contract. No phase
conclusion or feature-continuity hypothesis is an input. The original
equation's C1 contract implies that C0 interface by retaining its
existing radius, neighborhood, source gauge and native-map clauses.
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
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

attribute [local instance] assemblyJetProper
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ}

/-- The exact native C0 projection of the equation predecessor at
every original parameter. It is a property of the supplied tube family. -/
def HasOriginalNativeGauges
    {Q : Type} [TopologicalSpace Q]
    {planes : Q → Bool → ℝ → Submodule ℝ E}
    (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
    (hδ : 0 ≤ δ) : Prop :=
  ∀ a : Q, ∃ G : ContinuousWeightedSourceGaugeFamily planes a,
    HasLocalGaugeNativeC0 T G hδ

/-- Continuity of a constructed phase covector through every original
gauge having the native C0 contract. The conclusion preserves that
gauge under the canonical later-ray inclusion and retains the common
source ball and native C0 clauses alongside dual continuity. -/
def SameOriginalGaugePhaseContinuity
    {start : ℝ} {planes : Ici start → Bool → ℝ → Submodule ℝ E}
    (T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R))
    (hδ : 0 ≤ δ) (neck : ℝ) (start_le : start ≤ neck)
    (functional : ∀ R : Ici neck,
      StripW1p δ (planes (neckRayInclusion start_le R)) 4 →L[ℝ] ℝ) : Prop :=
  ∀ {R₀ : Ici neck}
    (G : ContinuousWeightedSourceGaugeFamily planes (neckRayInclusion start_le R₀)),
    HasLocalGaugeNativeC0 T G hδ →
    let G' := G.pullbackParameters (neckRayInclusion start_le)
      (continuous_neckRayInclusion start_le) R₀
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G'.neighborhood), IsOpen N ∧
      (⟨R₀, G'.base_mem⟩ : G'.neighborhood) ∈ N ∧
      (∀ q ∈ N, MapsTo ((G'.gauge q).sourceEquiv δ hδ 4)
        (closedBall
          (0 : StripW1p δ (planes (neckRayInclusion start_le R₀)) 4) ρ)
        (T (neckRayInclusion start_le q.val)).region) ∧
      ContinuousOn
        (fun p : G'.neighborhood ×
            StripW1p δ (planes (neckRayInclusion start_le R₀)) 4 ↦
          (T (neckRayInclusion start_le p.1.val)).map
            ((G'.gauge p.1).sourceEquiv δ hδ 4 p.2))
        (N ×ˢ closedBall
          (0 : StripW1p δ (planes (neckRayInclusion start_le R₀)) 4) ρ) ∧
      ContinuousOn (fun q : G'.neighborhood ↦
        (functional q.val).comp
          ((G'.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N

variable {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The complete phase-slice output for a supplied original family.
The reference is one of that family's actual tubes with its original
full radius. Its physical covector and phase are fixed before all later
necks, and every source below is the original weighted trace space. -/
structure OriginalPhysicalPhaseSlice
    (u : Strip P input output)
    {start : ℝ} {planes : Ici start → Bool → ℝ → Submodule ℝ E}
    (T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R))
    (shift : ℝ → ℝ) (hδ : 0 ≤ δ) where
  neck : ℝ
  start_le : start ≤ neck
  reference : OriginalReferencePhase u (T ⟨neck, start_le⟩) (shift neck)
  covector_smooth : ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun z ↦ (⟨stripMap u.map z,
      referencePhaseCovector (E := E) (T ⟨neck, start_le⟩)
        (fun w ↦ w - (shift neck, 0)) reference.test z⟩ : CotangentBundle I M)) openStrip
  covector_compact :
    HasCompactSupport (referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun z ↦ z - (shift neck, 0)) reference.test) ∧
    tsupport (referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun z ↦ z - (shift neck, 0)) reference.test) ⊆ openStrip
  covector_normalized :
    (∫ z, referencePhaseCovector (T ⟨neck, start_le⟩)
      (fun w ↦ w - (shift neck, 0)) reference.test z
        (mfderiv IP I (stripMap u.map) z (1, 0))) = 1
  domain_open : IsOpen reference.domain
  phase_continuous : ContinuousOn reference.phase reference.domain
  component_mem : shiftedPhysicalMap 0 u.map ∈ reference.domain
  component_zero : reference.phase (shiftedPhysicalMap 0 u.map) = 0
  functional : ∀ R : Ici neck,
    StripW1p δ (planes (neckRayInclusion start_le R)) 4 →L[ℝ] ℝ
  functional_nonzero : ∀ R, functional R ≠ 0
  functional_surjective : ∀ R, Surjective (functional R)
  kernel_closed_codim_one : ∀ R,
    IsClosed ((functional R).ker :
      Set (StripW1p δ (planes (neckRayInclusion start_le R)) 4)) ∧
    Module.finrank ℝ
      (StripW1p δ (planes (neckRayInclusion start_le R)) 4 ⧸ (functional R).ker) = 1
  whole_region_pullback : ∀ (R : Ici neck)
    (x : StripW1p δ (planes (neckRayInclusion start_le R)) 4),
    x ∈ (T (neckRayInclusion start_le R)).region →
      shiftedPhysicalMap (shift R) ((T (neckRayInclusion start_le R)).map x) ∈
          reference.domain ∧
      reference.phase
          (shiftedPhysicalMap (shift R) ((T (neckRayInclusion start_le R)).map x)) =
        functional R x
  native_gauges : HasOriginalNativeGauges T hδ
  same_gauge_continuity :
    SameOriginalGaugePhaseContinuity T hδ neck start_le functional

end Generic

section SignedCompact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Package the complete negative compact phase output
inside the supplied original family and its supplied physical reference. -/
def NegativeCompactPhase.toOriginalPhysicalPhaseSlice
    {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeCompactFrames lowerBrane upperBrane δ C w u}
    (F : NegativeCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    OriginalPhysicalPhaseSlice u
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) id hδ where
  neck := F.neck
  start_le := F.start_le
  reference := F.phase
  covector_smooth := F.phase.physical_covector_smooth
  covector_compact := F.phase.covector_compact_interior
  covector_normalized := F.phase.covector_normalized
  domain_open := F.phase.domain_open
  phase_continuous := F.phase.phase_continuous
  component_mem := F.phase.centre_mem
  component_zero := F.phase.phase_zero
  functional := F.functional hδ
  functional_nonzero := F.functional_ne_zero hδ
  functional_surjective := fun R ↦
    F.phase.functional_surjective hδ R.val (F.comparison R)
  kernel_closed_codim_one := F.slice_closed_codim_one hδ
  whole_region_pullback := fun R x hx ↦ F.pullback hNatural hδ R x hx
  native_gauges := hNative
  same_gauge_continuity := by
    intro R₀ G hG
    exact F.exists_original_gauge_phase_neighborhood hNatural G hδ hG

/-- Package the complete positive compact phase output
inside the supplied original family and its supplied physical reference. -/
def PositiveCompactPhase.toOriginalPhysicalPhaseSlice
    {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}
    (F : PositiveCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    OriginalPhysicalPhaseSlice u
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) (fun R : ℝ ↦ -R) hδ where
  neck := F.neck
  start_le := F.start_le
  reference := F.phase
  covector_smooth := F.phase.physical_covector_smooth
  covector_compact := F.phase.covector_compact_interior
  covector_normalized := F.phase.covector_normalized
  domain_open := F.phase.domain_open
  phase_continuous := F.phase.phase_continuous
  component_mem := F.phase.centre_mem
  component_zero := F.phase.phase_zero
  functional := F.functional hδ
  functional_nonzero := F.functional_ne_zero hδ
  functional_surjective := fun R ↦
    F.phase.functional_surjective hδ (-R.val) (F.comparison R)
  kernel_closed_codim_one := F.slice_closed_codim_one hδ
  whole_region_pullback := fun R x hx ↦ F.pullback hNatural hδ R x hx
  native_gauges := hNative
  same_gauge_continuity := by
    intro R₀ G hG
    exact F.exists_original_gauge_phase_neighborhood hNatural G hδ hG

end SignedCompact

section SignedMoving

variable {D : Type} [Fintype D]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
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

/-- Package the complete negative moving phase output
inside the supplied original family and its supplied physical reference. -/
def NegativeMovingPhase.toOriginalPhysicalPhaseSlice
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : NegativeMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    OriginalPhysicalPhaseSlice u
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) id hδ where
  neck := F.neck
  start_le := F.start_le
  reference := F.phase
  covector_smooth := F.phase.physical_covector_smooth
  covector_compact := F.phase.covector_compact_interior
  covector_normalized := F.phase.covector_normalized
  domain_open := F.phase.domain_open
  phase_continuous := F.phase.phase_continuous
  component_mem := F.phase.centre_mem
  component_zero := F.phase.phase_zero
  functional := F.functional hδ
  functional_nonzero := F.functional_nonzero hδ
  functional_surjective := fun R ↦
    F.phase.functional_surjective hδ R.val (F.alignment R)
  kernel_closed_codim_one := F.kernel_closed_codim_one hδ
  whole_region_pullback := fun R x hx ↦ F.pullback hNatural hδ R x hx
  native_gauges := hNative
  same_gauge_continuity := by
    intro R₀ G hG
    exact F.exists_original_gauge_phase_neighborhood hNatural G hδ hG

/-- Package the complete positive moving phase output
inside the supplied original family and its supplied physical reference. -/
def PositiveMovingPhase.toOriginalPhysicalPhaseSlice
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : PositiveMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    OriginalPhysicalPhaseSlice u
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) (fun R : ℝ ↦ -R) hδ where
  neck := F.neck
  start_le := F.start_le
  reference := F.phase
  covector_smooth := F.phase.physical_covector_smooth
  covector_compact := F.phase.covector_compact_interior
  covector_normalized := F.phase.covector_normalized
  domain_open := F.phase.domain_open
  phase_continuous := F.phase.phase_continuous
  component_mem := F.phase.centre_mem
  component_zero := F.phase.phase_zero
  functional := F.functional hδ
  functional_nonzero := F.functional_nonzero hδ
  functional_surjective := fun R ↦
    F.phase.functional_surjective hδ (-R.val) (F.alignment R)
  kernel_closed_codim_one := F.kernel_closed_codim_one hδ
  whole_region_pullback := fun R x hx ↦ F.pullback hNatural hδ R x hx
  native_gauges := hNative
  same_gauge_continuity := by
    intro R₀ G hG
    exact F.exists_original_gauge_phase_neighborhood hNatural G hδ hG

end SignedMoving

section RetainedCompact

variable {D : Type} [Fintype D]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Only the equation predecessor's actual full-fibre readout law and
native C0 gauge availability, for the supplied original compact
families. Naturality is outside the base/gauge quantifiers. -/
def RetainedCompactPhasePredecessor
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop :=
  (∀ (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    let S := T.negative input x y w u
    ClockIndependentDisplacementReadout S.coefficients.readout ∧
    HasOriginalNativeGauges (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ) ∧
  (∀ (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    let S := T.positive output x y w u
    ClockIndependentDisplacementReadout S.coefficients.readout ∧
    HasOriginalNativeGauges (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ)

/-- The complete phase-slice output for every originally matched
compact breaking with a nonstationary autonomous component. -/
structure RetainedCompactPhaseContract
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) where
  negative : ∀ (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    u.Nonstationary →
    let S := T.negative input x y w u
    OriginalPhysicalPhaseSlice u
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) id hδ
  positive : ∀ (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    u.Nonstationary →
    let S := T.positive output x y w u
    OriginalPhysicalPhaseSlice u
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) (fun R : ℝ ↦ -R) hδ

/-- Complete the supplied physical references using only predecessor
certificates about those same retained families. -/
def retainedCompactPhaseContract
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ)
    (refs : RetainedCompactPhysicalReferences T)
    (h : RetainedCompactPhasePredecessor T hδ) :
    RetainedCompactPhaseContract T hδ where
  negative input x y w u hu :=
    (refs.negative input x y w u hu).toOriginalPhysicalPhaseSlice hδ
      (h.1 input x y w u).1 (h.1 input x y w u).2
  positive output x y w u hu :=
    (refs.positive output x y w u hu).toOriginalPhysicalPhaseSlice hδ
      (h.2 output x y w u).1 (h.2 output x y w u).2

end RetainedCompact

section RetainedMoving

variable {D : Type} [Fintype D]
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}

variable {form : SmoothTwoForm ((ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))) ((CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set ((CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {lowerBrane upperBrane : ChordInterval → BraneData ((ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))) ((CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set ((CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Only the equation predecessor's actual full-fibre readout law and
native C0 gauge availability, for the supplied original moving
families. Naturality is outside the base/gauge quantifiers. -/
def RetainedMovingPhasePredecessor
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop :=
  (∀ (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    let S := T.negative input x y w u
    (∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        S.baseReadout (f, v) = S.baseReadout (g, w)) ∧
    HasOriginalNativeGauges (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ) ∧
  (∀ (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    let S := T.positive output x y w u
    (∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        S.baseReadout (f, v) = S.baseReadout (g, w)) ∧
    HasOriginalNativeGauges (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ)

/-- The complete phase-slice output for every originally matched
moving breaking with a nonstationary autonomous component. -/
structure RetainedMovingPhaseContract
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) where
  negative : ∀ (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    u.Nonstationary →
    let S := T.negative input x y w u
    OriginalPhysicalPhaseSlice u
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) id hδ
  positive : ∀ (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    u.Nonstationary →
    let S := T.positive output x y w u
    OriginalPhysicalPhaseSlice u
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) (fun R : ℝ ↦ -R) hδ

/-- Complete the supplied physical references using only predecessor
certificates about those same retained families. -/
def retainedMovingPhaseContract
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ)
    (refs : RetainedMovingPhysicalReferences T)
    (h : RetainedMovingPhasePredecessor T hδ) :
    RetainedMovingPhaseContract T hδ where
  negative input x y w u hu :=
    (refs.negative input x y w u hu).toOriginalPhysicalPhaseSlice hδ
      (h.1 input x y w u).1 (h.1 input x y w u).2
  positive output x y w u hu :=
    (refs.positive output x y w u hu).toOriginalPhysicalPhaseSlice hδ
      (h.2 output x y w u).1 (h.2 output x y w u).2

end RetainedMoving

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "Λ" => JainFirst.Analysis.HilbertParameters

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- The original equation predecessor interface, checked branch by
branch on the literal retained paper-data value. It contains only
full-fibre naturality and original native C0 gauge availability. -/
def PaperPhasePredecessor (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .compactPhysical _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .compactFinal _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhasePredecessor (T b) hδ
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ b, RetainedMovingPhasePredecessor (T b) hδ

/-- The complete physical phase-slice output for the exact supplied
original paper-data value. Every one of the nine original branches,
every stored member, both breaking signs and every originally matched
nonstationary autonomous component is retained. -/
def PaperPhaseContract (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Type :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .compactPhysical _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .compactFinal _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhaseContract (T b) hδ
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ b, RetainedMovingPhaseContract (T b) hδ

/-- Construct the complete phase-slice contract for all nine original
paper problems from the supplied retained family and its predecessor
certificate. The construction selects only physical reference phases
inside that same family; it never replaces the retained frames or the
equation's gauges. -/
def paperPhaseContract (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (h : PaperPhasePredecessor hQ W ordinaryAxes F aL δ hδ problem T) :
    PaperPhaseContract hQ W ordinaryAxes F aL δ hδ problem T := by
  let refs := paperPhysicalReferences hQ W ordinaryAxes F aL δ problem T
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | compactPhysical i Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | compactFinal i Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | ordinaryToIncoming Pord s Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | incomingToOrdinary Pord s Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)
  | selectedMoving s he p bCyl forward Kf =>
      exact fun b ↦ retainedMovingPhaseContract (T b) hδ (refs b) (h b)

/-- All nine original problems admit the complete phase-slice output
on any supplied retained value satisfying only its original equation
predecessor interface. This is the direct paper-facing reduction. -/
theorem nonempty_paperPhaseContract (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (h : PaperPhasePredecessor hQ W ordinaryAxes F aL δ hδ problem T) :
    Nonempty (PaperPhaseContract hQ W ordinaryAxes F aL δ hδ problem T) :=
  ⟨paperPhaseContract hQ W ordinaryAxes F aL δ hδ problem T h⟩

end Paper

end JainFirst.Unconditional.ContinuationPhysicalPhase
