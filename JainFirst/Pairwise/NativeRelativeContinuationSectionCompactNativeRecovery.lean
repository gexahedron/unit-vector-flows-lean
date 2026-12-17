module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction
public import JainFirst.Floer.StripEndTopology

/-!
# Native recovery from the same compact relative completed zero

The richer compact reference was chosen before the section packet. Its
retained compact feature and readout are used on that exact packet.
Closed-strip regularity uses the actual original Lagrangian embeddings.
The original centre's full end jets supply its longitudinal L² estimate;
the anchored readout transfers this to the same completed zero.

The resulting native strip has precisely the original compact datum at q,
the same full endpoints and fixed boundary embeddings, and the literal
physical map of the original P. No replacement tube, frame or weight is
selected. Per-strip finite energy is distinct from a uniform global bound.


-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Ambient" => Dart Edge → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

private theorem uniform_background_bound {X : Type} [NormedAddCommGroup X]
    (f : Point →ᵇ X) : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ‖f z‖ ≤ c :=
  ⟨‖f‖, norm_nonneg _, f.norm_coe_le_norm⟩

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The finite-side readback and full original ends provide both fixed
side conditions on the whole compactified interval. -/
theorem compact_sides (b : StripW1p δ P.reference.planes 4)
    (hb : b ∈ P.reference.tube.region) (c : ChordInterval) :
    P.reference.tube.map b (c, chordStart) ∈ range j₀ ∧
      P.reference.tube.map b (c, chordFinish) ∈ range j₁ := by
  have hStart (t : ChordInterval) :
      P.reference.tube.map b (chordStart, t) = u.map (chordStart, t) :=
    (P.reference.ends b t).1.trans (u.atOutput t).symm
  have hFinish (t : ChordInterval) :
      P.reference.tube.map b (chordFinish, t) = u.map (chordFinish, t) :=
    (P.reference.ends b t).2.trans (u.atInput t).symm
  obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective c
  induction r using EReal.rec with
  | bot =>
    simpa only [stripParameterHomeomorph_bot, hStart] using
      And.intro (u.atLower chordStart) (u.atUpper chordStart)
  | coe s =>
    simpa only [stripParameterHomeomorph_coe] using P.reference.sides b hb s
  | top =>
    simpa only [stripParameterHomeomorph_top, hFinish] using
      And.intro (u.atLower chordFinish) (u.atUpper chordFinish)

variable (H : FixedSphereProductReadoutGeometry P.reference)
include H

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The same readout transfers the original centre's actual longitudinal
L² estimate to every smooth regional coordinate at the original radius. -/
theorem memLp_longitudinal_two
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc 0 1))
    {b : StripW1p δ P.reference.planes 4} (hb : b ∈ P.reference.tube.region)
    (hξ : ContDiffOn ℝ ∞ (P.reference.tube.fullBoundedValue b : Point → Fibre)
      Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ
      (incl ∘ stripMap (P.reference.tube.map b)) z (1, 0)) 2 ν := by
  have hFeature : ContDiffOn ℝ ∞ (stripMap H.compactFeature) Floer.closedStrip := by
    rw [← H.feature_eq_stripMap]
    exact P.reference.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) P.reference.tube.radius,
      P.reference.readout (stripMap H.compactFeature z, x) =
        incl (P.reference.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← H.feature_eq_stripMap]
    exact P.reference.readout_eq z hz x hx
  obtain ⟨M, hM, hJet⟩ := uniform_background_bound
    (X := CompactReadoutJet (Dart Edge)) P.reference.background
  have hBound : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap H.compactFeature) Floer.closedStrip z‖ ≤
        M := by
    intro z hz
    rw [← H.feature_eq_stripMap]
    calc
      ‖fderivWithin ℝ P.reference.feature Floer.closedStrip z‖ ≤
          ‖P.reference.background z‖ := by
        rw [P.reference.background_jet z hz, Prod.norm_def]
        exact le_max_right _ _
      _ ≤ M := hJet z
  have hCentre := SpatialStripTube.continuation_centre_memLp_longitudinal_two
    u hδ.le hEnd incl (incl).contMDiff hInput hOutput
  rw [← P.reference.map_zero] at hCentre
  exact P.reference.tube.continuation_memLp_physicalLongitudinal_anchored_two
    hδ b hb hξ H.compactFeature hFeature P.reference.readout P.reference.readout_smooth
    incl hPhysical M hM hBound hCentre

/-- Every completed zero of this exact packet is a core state and a genuine
finite-energy native strip at its own full compact parameter. Boundary
ellipticity is supplied only by the actual original Lagrangian embeddings. -/
theorem native_of_completed_zero
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc 0 1))
    {b : StripW1p δ P.reference.planes 4} (hb : b ∈ P.reference.tube.region)
    (q : Parameter) (hq : q ∈ compactNeckNeighborhood p₀.1)
    (hZero : P.sectionMap (b, q) = 0) :
    b ∈ P.reference.tube.core ∧
      ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output,
        v.map = P.reference.tube.map b := by
  have hSmooth := P.completed_zero_smooth_closedStrip hj₀ hj₁ hδ.le hb q hq hZero
  have hFeature : ContDiffOn ℝ ∞ (stripMap H.compactFeature) Floer.closedStrip := by
    rw [← H.feature_eq_stripMap]
    exact P.reference.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) P.reference.tube.radius,
      P.reference.readout (stripMap H.compactFeature z, x) =
        incl (P.reference.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← H.feature_eq_stripMap]
    exact P.reference.readout_eq z hz x hx
  have hξ := P.reference.tube.continuation_value_smooth_of_physicalSmooth
    incl H.compactFeature hFeature P.reference.readout P.reference.readout_smooth
    hPhysical hb hSmooth
  have hCore : b ∈ P.reference.tube.core :=
    P.reference.tube.mem_core_of_fullBoundedValue_contDiffOn hδ.le hb hξ
  obtain ⟨_, _, _, _, _, _, _, _, hCoreZero, _⟩ := P.nativeSection
  have hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) Model (stripMap (P.reference.tube.map b)) z (1, 0) +
        (selectedCompactRelativeData Qf Qr bf br q.1 q.2).complexStructure.tangentEndomorphism
          (z, stripMap (P.reference.tube.map b) z)
          (continuationTimeDerivative (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
            (P.reference.tube.map b) z) = 0 :=
    (hCoreZero b hCore q hq).mp hZero
  have hds := P.memLp_longitudinal_two H hδ hEnd hInput hOutput hb hξ
  have hImage : range incl ⊆ P.reference.ambientDomain := by
    rintro _ ⟨x, rfl⟩
    apply P.reference.inclusion_mem
    exact mem_univ x
  have hEnergy := compactRelative_finiteEnergy_of_longitudinal_memLp Qf Qr bf br
    incl P.reference.normalize P.reference.ambientDomain_open P.reference.normalize_smooth
    hImage P.reference.normalize_leftInverse q.1 q.2
    (P.reference.tube.map b) hSmooth hEq hds
  have hSides := P.compact_sides b hb
  refine ⟨hCore, ?_⟩
  exact ⟨⟨P.reference.tube.map b,
    fun t ↦ (P.reference.ends b t).1, fun t ↦ (P.reference.ends b t).2,
    fun c ↦ (hSides c).1, fun c ↦ (hSides c).2, hSmooth, hEq, hEnergy⟩, rfl⟩

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
