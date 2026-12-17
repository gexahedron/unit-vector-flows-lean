module

public import JainFirst.Validation.OriginalCompactFiniteNeckFlowAttachment
public import JainFirst.Validation.OriginalCompactFiniteNeckSameGauge
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
public import JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame

/-!
# One physical end of the actual retained compact homotopy state

The sign out = true means the negative, output end. Its frozen time is
chosen from the actual neck, not from either constituent continuation
problem alone. Keep the one and same gauge through the readout change.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis
open JainFirst.Floer.V4.StripProductTransport
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 16000000

local instance compactMatchedFiniteNeckCertifiedCapLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot
local notation "Square" => ChordInterval × ChordInterval
attribute [local instance] compactTailJetNormedSpace compactTailJetModule
  compactTailJetFibreNormedSpace compactTailJetFibreModule

private local instance finiteNeckAttCapStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

local notation "face" positive => ite (positive = true) chordFinish chordStart
local notation "endSide" out => ite (out = true) chordStart chordFinish
local notation "endTail" out => ite (out = true) (atBot : Filter ℝ) atTop
variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {δ gapPlus gapMinus : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Ambient" => Dart Edge → Vec3

namespace RetainedCompactSectionConstruction

variable {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Actual cap gauge, gapped end and entire physical differential at once. -/
theorem finiteNeck_certifiedCapAttachment
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2))
    (hP : P.reference = C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout)
    (out : Bool) (g : HamiltonianChord A (range j₀) (range j₁))
    (hFace : ∀ t : ChordInterval, u.map (endSide out, t) = g.val t)
    {r : ℝ} (hr : 0 < r) (hJets : ContinuationEndJetsAt u out g.val r)
    {gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) g gap)
    (P₀ P₁ : Submodule ℝ Fibre)
    (hP₀ : ∀ v, v ∈ P₀ ↔ (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
      (g.val (chordParameter 0)) (C.ambientFrame.frame (endSide out, chordParameter 0) v))
    (hP₁ : ∀ v, v ∈ P₁ ↔ (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
      (g.val (chordParameter 1)) (C.ambientFrame.frame (endSide out, chordParameter 1) v)) :
    let χInf := compactContinuationFrozenFeatureAt (|p₀.1| + 2) incl u.map C.ambientFrame.matrix out
    let bInf := closedFrozenFeatureJet χInf
    ContDiffOn ℝ ∞ bInf Width ∧
    (∃ B ≥ (0 : ℝ), ∀ᶠ s in endTail out, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - bInf t‖ ≤ B * Real.exp (-r * |s|)) ∧
    ∃ (D : NormalizedEndAttachment δ P₀ P₁
      (fun t ↦ P.principal (p₀, bInf t, 0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, bInf t, x)) 0))
      (e : Fibre ≃L[ℝ] TangentSpace Model (g.val chordStart)),
      ∀ t ∈ Width, ∀ v : Fibre,
        (C.transport.tangentFromModel (endSide out,chordParameter t) (D.gauge t v) : Fibre) =
          chordFlowTangentTransport A (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
            (g.val chordStart) t (e v) := by
  let R := |p₀.1| + 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let F := C.ambientFrame
  let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  let hω := sphereProductForm_isSymplectic (Dart Edge)
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  let χInf := compactContinuationFrozenFeatureAt R incl u.map F.matrix out
  have hFeature := C.feature_endJet hR out g hJets hFace
  have hWidth := C.end_width_smooth hR out g hJets hFace
  obtain ⟨B, hB, hBackground⟩ := C.background_endRate hR out g hJets hFace
  have hTail : ∃ B ≥ (0 : ℝ), ∀ᶠ s in endTail out, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - closedFrozenFeatureJet χInf t‖ ≤
        B * Real.exp (-r * |s|) := by
    refine ⟨B, hB.le, ?_⟩
    simpa only [hP] using hBackground
  have hSlices := compactRelative_frozen_cap_slices Qf Qr bf br p₀.1 p₀.2 out
  let ψ := extChartPartialDiffeomorph Model ∞ (g.val chordStart)
  have hψ : g.val chordStart ∈ ψ.source :=
    (mem_extChartPartialDiffeomorph_source Model ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hg₀ : g.val (chordParameter 0) ∈ lower.support := by
    rw [hStart]
    change g.val chordStart ∈ range j₀
    exact g.property.1
  have hg₁ : g.val (chordParameter 1) ∈ upper.support := by
    rw [hFinish]
    change g.val chordFinish ∈ range j₁
    exact g.property.2.1
  let e := (partialChartFrame ψ (g.val chordStart) hψ).symm
  -- Transport the two coefficients and their flow witness as one proposition.
  -- Rewriting just the attachment would leave its dependent gauge cast.
  let hasFlow (readout : CompactReadoutFeature (Dart Edge) × Fibre → Ambient)
      (clock : CompactReadoutFeature (Dart Edge) → Point)
      (normalize : Ambient → Target) : Prop :=
    let J := continuationSpatialAmbientStructure incl normalize data.complexStructure
    let V (v : (HilbertParameters × Point) × Ambient) :=
      continuationSpatialAmbientHamiltonian (form := sphereProductForm (Dart Edge))
        incl normalize data.hamiltonian (v.1.2, v.2)
    ∃ D : NormalizedEndAttachment δ P₀ P₁
      (fun t ↦ NativeSelectedContinuationSection.principal readout clock J
        (p₀.2, frozenFeatureJet χInf t, (0 : Fibre)))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦
        NativeSelectedContinuationSection.zeroth readout clock J V
          (p₀.2, frozenFeatureJet χInf t, x)) 0),
    ∀ t ∈ Width, ∀ v : Fibre,
      (F.frame (endSide out,chordParameter t) (D.gauge t v) : Fibre) =
        chordFlowTangentTransport A hω.isNondegenerate (g.val chordStart) t (e v)
  obtain ⟨D,hFlow⟩ : hasFlow P.reference.readout P.reference.clock P.reference.normalize := by
    rw [hP, C.readout_eq_compact, C.clock_eq_projection]
    exact exists_finiteNeckEndAttachment_withFlowFrame_at R A hω g
      lower upper hj₀ hj₁ hg₀ hg₁ hGap hSpec data p₀.2 incl j₀ j₁ u.map F
      C.physicalCompactTube out hFace hWidth.1 hWidth.2.1 hSlices.1 hSlices.2
      C.normalize C.ambientDomain_open C.normalize_smooth C.inclusion_mem C.normalize_leftInverse
      ψ hψ P₀ P₁ hP₀ hP₁
  obtain ⟨hβ,Y,hY⟩ := P.finiteNeck_normalizedEndAttachment_sameGauge out hr χInf
    hFeature.2.1 hTail P₀ P₁ D
  refine ⟨hβ,hTail,Y,e,?_⟩
  intro t ht v
  have hFrame (z : Square) (v : Fibre) :
      (F.frame z v : Fibre) = C.transport.tangentFromModel z v := by
    unfold F
    rw [C.frame_eq_transport]
    rfl
  rw [hY]
  exact (hFrame _ _).symm.trans (hFlow t ht v)

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.finiteNeck_certifiedCapAttachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteNeck_certifiedCapAttachment

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
