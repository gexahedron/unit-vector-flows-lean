module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCentreL2
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEnergy
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction
public import JainFirst.Floer.StripEndTopology

/-!
# Native recovery at the same moving relative tube

Research draft, outside the active contribution manifest. No compiler or
exhaustive-audit acceptance is claimed. The original positive weight, whole
chords, boundary tracks, reference tube and completed state remain unchanged.

The moved centre is used only as a map with an actual longitudinal L²
estimate. No continuation equation or solution record is assigned to it.
Only the completed zero's own smoothness and equation enter its energy proof.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeRelativeContinuationSection NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target(" D ")" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model(" D ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre(" D ")" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient(" D ")" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Index : Type} [Fintype Index]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ Model(Index) ∞ N₀ Target(Index)}
  {j₁ : SmoothEmbedding I₁ Model(Index) ∞ N₁ Target(Index)}
  {K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere))}
  {form : SmoothTwoForm Model(Index) Target(Index)}
  {D₀ : ContinuationData form}
  {input output : C(ChordInterval, Target(Index))}
  {T₀ δ : ℝ}
  {u : ContinuationStrip D₀
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
    (fun _ ↦ range j₁) input output}
  (C : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ u δ)

/-- The finite-side readback and the original full chords supply both
boundary conditions on the entire compactified interval, including its
two endpoints. No closedness of a new carrier is assumed. -/
theorem MovingReferenceReadout.relativeTube_compact_sides
    (T : ℝ) (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region)
    (c : ChordInterval) :
    (relativeMovingTube W forward C.tube T₀ T).map b (c, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T c) K₀ ∧
      (relativeMovingTube W forward C.tube T₀ T).map b (c, chordFinish) ∈ range j₁ := by
  have hStart (t : ChordInterval) :
      C.tube.map b (chordStart, t) = u.map (chordStart, t) :=
    (C.ends b t).1.trans (u.atOutput t).symm
  have hFinish (t : ChordInterval) :
      C.tube.map b (chordFinish, t) = u.map (chordFinish, t) :=
    (C.ends b t).2.trans (u.atInput t).symm
  have hBase : C.tube.map b (c, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T₀ c) K₀ ∧
      C.tube.map b (c, chordFinish) ∈ range j₁ := by
    obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective c
    induction r using EReal.rec with
    | bot =>
      simpa only [stripParameterHomeomorph_bot, hStart] using
        And.intro (u.atLower chordStart) (u.atUpper chordStart)
    | coe s =>
      simpa only [stripParameterHomeomorph_coe] using C.sides b hb s
    | top =>
      simpa only [stripParameterHomeomorph_top, hFinish] using
        And.intro (u.atLower chordFinish) (u.atUpper chordFinish)
  refine ⟨(relativeMovingTube_lower_iff W forward C.tube T₀ T b c K₀).2 hBase.1, ?_⟩
  rw [relativeMovingTube_upper]
  exact hBase.2

/-- The actual moved readout and original bounded feature jet transfer
the centre's L² velocity estimate to every smooth regional coordinate.
The same positive spectral weight and original radius are retained. -/
theorem MovingReferenceReadout.relativeTube_memLp_longitudinal_two
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) Model(Index) ∞
      (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model(Index) ∞
      (output ∘ chordParameter) (Icc 0 1))
    (T : ℝ) (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    {b : StripW1p δ C.planes 4} (hb : b ∈ C.tube.region)
    (hξ : ContDiffOn ℝ ∞ (C.tube.fullBoundedValue b : Point → Fibre(Index))
      Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ
      (cobordismFixedBoundary_fullAmbientInclusion Index ∘
        stripMap ((relativeMovingTube W forward C.tube T₀ T).map b)) z (1, 0)) 2 ν := by
  let ST := relativeMovingTube W forward C.tube T₀ T
  let i := cobordismFixedBoundary_fullAmbientInclusion Index
  let r : ReferenceFeature Index × Fibre(Index) → Ambient(Index) :=
    fun x ↦ relativePhysicalReadout W forward T₀ C.clock C.readout (T, x)
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_relativePhysicalReadout W forward T₀ C.clock_smooth C.readout_smooth).comp
      (contDiff_const.prodMk contDiff_id)
  have hFeature : ContDiffOn ℝ ∞ (stripMap C.compactFeature) Floer.closedStrip := by
    rw [← C.feature_eq_stripMap]
    exact C.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre(Index)) ST.radius,
      r (stripMap C.compactFeature z, x) = i (ST.tube (z, x)) := by
    intro z hz x hx
    rw [← C.feature_eq_stripMap]
    exact relativePhysicalReadout_eq_tube W forward T₀ hT C.tube C.clock C.readout
      C.feature C.clock_eq C.readout_eq hz hx
  have hBound : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap C.compactFeature) Floer.closedStrip z‖ ≤ ‖C.background‖ := by
    intro z hz
    rw [← C.feature_eq_stripMap]
    calc
      ‖fderivWithin ℝ C.feature Floer.closedStrip z‖ ≤ ‖C.background z‖ := by
        rw [C.background_jet z hz, Prod.norm_def]
        exact le_max_right _ _
      _ ≤ ‖C.background‖ := C.background.norm_coe_le_norm z
  have hCentre := relativeMovingTube_centre_memLp_longitudinal_two W forward C.tube u
    C.map_zero hδ.le hEnd i i.contMDiff hInput hOutput T₀ hT
  exact ST.continuation_memLp_physicalLongitudinal_anchored_two hδ b hb hξ
    C.compactFeature hFeature r hr i hPhysical ‖C.background‖ (norm_nonneg _) hBound hCentre

variable {A₀ : StripData form} {O K : Set Target(Index)}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A₀) A₀ A₀ O K)
  (bplus bminus : HilbertParameters)

/-- A physically smooth completed zero of the same moving section is a
native finite-energy continuation strip at its own geometric/Hilbert
parameter. The analytic regularity input is explicit; the companion
regularity theorem discharges it from the literal G/F attachment. -/
theorem MovingReferenceReadout.native_of_completed_zero
    (Ψ : StripW1p δ C.planes 4 × Parameter → StripLp (E := Fibre(Index)) 4)
    (hCoreZero : ∀ b ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood T₀,
      Ψ (b, p) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
          ((relativeMovingTube W forward C.tube T₀ p.1).map b) z = 0)
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) Model(Index) ∞
      (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model(Index) ∞
      (output ∘ chordParameter) (Icc 0 1))
    {b : StripW1p δ C.planes 4} (hb : b ∈ C.tube.region)
    (p : Parameter) (hp : p ∈ movingNeckNeighborhood T₀) (hZero : Ψ (b, p) = 0)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) Model(Index) ∞
      (stripMap ((relativeMovingTube W forward C.tube T₀ p.1).map b)) Floer.closedStrip) :
    ∃ v : ContinuationStrip (translatedData Kplus Kminus bplus bminus p.1 p.2)
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward p.1 c) K₀)
      (fun _ ↦ range j₁) input output,
      v.map = (relativeMovingTube W forward C.tube T₀ p.1).map b := by
  let ST := relativeMovingTube W forward C.tube T₀ p.1
  let i := cobordismFixedBoundary_fullAmbientInclusion Index
  let r : ReferenceFeature Index × Fibre(Index) → Ambient(Index) :=
    fun x ↦ relativePhysicalReadout W forward T₀ C.clock C.readout (p.1, x)
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_relativePhysicalReadout W forward T₀ C.clock_smooth C.readout_smooth).comp
      (contDiff_const.prodMk contDiff_id)
  have hFeature : ContDiffOn ℝ ∞ (stripMap C.compactFeature) Floer.closedStrip := by
    rw [← C.feature_eq_stripMap]
    exact C.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre(Index)) ST.radius,
      r (stripMap C.compactFeature z, x) = i (ST.tube (z, x)) := by
    intro z hz x hx
    rw [← C.feature_eq_stripMap]
    exact relativePhysicalReadout_eq_tube W forward T₀ hp C.tube C.clock C.readout
      C.feature C.clock_eq C.readout_eq hz hx
  have hξ := ST.continuation_value_smooth_of_physicalSmooth i C.compactFeature hFeature
    r hr hPhysical hb hSmooth
  have hCore : b ∈ C.tube.core :=
    ST.mem_core_of_fullBoundedValue_contDiffOn hδ.le hb hξ
  have hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) Model(Index) (stripMap (ST.map b)) z (1, 0) +
        (translatedData Kplus Kminus bplus bminus p.1 p.2).complexStructure.tangentEndomorphism
          (z, stripMap (ST.map b) z)
          (continuationTimeDerivative (translatedData Kplus Kminus bplus bminus p.1 p.2)
            (ST.map b) z) = 0 :=
    (hCoreZero b hCore p hp).mp hZero
  have hds := C.relativeTube_memLp_longitudinal_two W forward hδ hEnd hInput hOutput
    p.1 hp hb hξ
  have hEnergy := translatedData_finiteEnergy_of_longitudinal_memLp Kplus Kminus bplus bminus
    i fullAmbientNormalize isOpen_ambientSphereOpen contMDiffOn_fullAmbientNormalize
    (fun _ hx ↦ by rcases hx with ⟨x, rfl⟩; exact inclusion_mem_ambientSphereOpen x)
    fullAmbientNormalize_inclusion p.1 p.2 (ST.map b) hSmooth hEq hds
  have hSides := C.relativeTube_compact_sides W forward p.1 b hb
  have hEnds := C.relativeTube_ends W forward p.1 b
  exact ⟨⟨ST.map b, fun t ↦ (hEnds t).1, fun t ↦ (hEnds t).2,
    fun c ↦ (hSides c).1, fun c ↦ (hSides c).2, hSmooth, hEq, hEnergy⟩, rfl⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
