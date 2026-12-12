module

public import JainFirst.Validation.CompactIdentityStationaryTube
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! The actual stationary clock line, including its full Hamiltonian
potential, has the original normalized spectral attachment on the very
same chord and original retained weight. Compiler not run. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.RelativeIdentityRegularity
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityNormalizedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}



variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
  (K : FixedSphereProductReadoutGeometry P.reference)
  (hMap : ∀ q : Square, u.map q = input.val q.2)

local notation "F" => K.ambientFrame
local notation "G" => compactIdentity_clockFrozenFrame P K hMap
local notation "T" => compactIdentity_clockFrozenCompactTube P K hMap
local notation "Lower" => cobordismFixedBoundary_embeddingBrane j₀
local notation "Upper" => cobordismFixedBoundary_embeddingBrane j₁
local notation "Width" => Icc (0 : ℝ) 1

/-- Same physical full-H chord, both exact rail planes at the frozen anchor,
and the inherited spectral gap. The shifted model is not replaced by an
H=0 actual equation; the original zeroth potential is retained and
cancelled only through the existing genuine clocked frame gauge. -/
theorem compactIdentity_clockFrozen_normalizedEnd
    (hL : range ⇑j₀ = L₀) (hU : range ⇑j₁ = L₁)
    (hj₀ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization A Lower Upper (chordFlow A 0) input gap) :
    let data := selectedCompactRelativeData Qf Qr bf br 0 c
    let q (p : CompactReadoutFeature D × Fibre) := T.smoothReadout (p.1.2,p.2)
    let clock (p : CompactReadoutFeature D) := (p.1,p.2.1)
    let χ := compactContinuationFrozenFeatureAt 0 incl u.map G.matrix false
    let J := continuationSpatialAmbientStructure incl P.reference.normalize data.complexStructure
    let H (p : (HilbertParameters × Point) × Ambient) :=
      continuationSpatialAmbientHamiltonian (form := Form) incl P.reference.normalize data.hamiltonian
        (p.1.2,p.2)
    Nonempty (NormalizedEndAttachment δ (P.reference.planes false 0) (P.reference.planes true 0)
      (fun t ↦ principal q clock J (c, frozenFeatureJet χ t, (0 : Fibre)))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ zeroth q clock J H (c, frozenFeatureJet χ t,x)) 0)) := by
  dsimp only
  have hF : ContDiffOn ℝ ∞ (fun t ↦ G.matrix (chordFinish,chordParameter t)) Width :=
    F.matrix_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ht)
  have hFeat : ContDiffOn ℝ ∞ (fun t ↦ cobordismFixedBoundaryFeature incl u.map F.matrix
      (stripParameter 0,chordParameter t)) Width :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map F u.smooth).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ht)
  have hχ : ContDiffOn ℝ ∞ (compactContinuationFrozenFeatureAt 0 incl u.map G.matrix false) Width := by
    have he (t : ℝ) :
        cobordismFixedBoundaryFeature incl u.map G.matrix (chordFinish,chordParameter t) =
          cobordismFixedBoundaryFeature incl u.map F.matrix (stripParameter 0,chordParameter t) := by
      change ((chordParameter t : ℝ), incl (u.map (chordFinish,chordParameter t)),
          F.matrix (stripParameter 0,chordParameter t)) =
        ((chordParameter t : ℝ), incl (u.map (stripParameter 0,chordParameter t)),
          F.matrix (stripParameter 0,chordParameter t))
      rw [hMap (chordFinish,chordParameter t), hMap (stripParameter 0,chordParameter t)]
    exact (contDiffOn_const.prodMk hFeat).congr (fun t _ ↦ congrArg (fun f ↦ ((0 : ℝ)+1,f)) (he t))
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    Subtype.ext (by norm_num [projIcc])
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    Subtype.ext (by norm_num [projIcc])
  have h₀ : input.val (chordParameter 0) ∈ Lower.support := by
    rw [hStart]
    change input.val chordStart ∈ range j₀
    exact hL.symm ▸ input.property.1
  have h₁ : input.val (chordParameter 1) ∈ Upper.support := by
    rw [hFinish]
    change input.val chordFinish ∈ range j₁
    exact hU.symm ▸ input.property.2.1
  have hp₀ : ∀ v, v ∈ P.reference.planes false 0 ↔ Lower.TangentAt
      (input.val (chordParameter 0)) (G.frame (chordFinish,chordParameter 0) v) := by
    intro v
    rw [hStart, K.planes_eq_original]
    let a := stripParameter 0
    have ht := terminalRange_iff_originalEmbeddedTangent j₀ _ _
      (u.atLower a).choose_spec (F.frame (a,chordStart))
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper false 0) rfl v
    exact ht.trans (congrArg (fun x : Target ↦ Lower.TangentAt x
      (show Fibre from F.frame (a,chordStart) v)) (hMap (a,chordStart))).to_iff
  have hp₁ : ∀ v, v ∈ P.reference.planes true 0 ↔ Upper.TangentAt
      (input.val (chordParameter 1)) (G.frame (chordFinish,chordParameter 1) v) := by
    intro v
    rw [hFinish, K.planes_eq_original]
    let a := stripParameter 0
    have ht := terminalRange_iff_originalEmbeddedTangent j₁ _ _
      (u.atUpper a).choose_spec (F.frame (a,chordFinish))
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper true 0) rfl v
    exact ht.trans (congrArg (fun x : Target ↦ Upper.TangentAt x
      (show Fibre from F.frame (a,chordFinish) v)) (hMap (a,chordFinish))).to_iff
  let ψ := extChartPartialDiffeomorph Model ∞ (input.val chordStart)
  have hψ : input.val chordStart ∈ ψ.source :=
    (mem_extChartPartialDiffeomorph_source Model ∞ _).2 BoundarylessManifold.isInteriorPoint
  exact exists_compactEndAttachment_of_actualFrozenReadout_at 0 A
    (sphereProductForm_isSymplectic D) input Lower Upper hj₀ hj₁ h₀ h₁ hGap hSpec
    (selectedCompactRelativeData Qf Qr bf br 0 c) c incl j₀ j₁ u.map G T false
    (fun t ↦ hMap (chordFinish,t)) hχ hF
    (by intro t y; rw [selectedCompactRelativeData_identity]; rfl)
    (by intro t y; rw [selectedCompactRelativeData_identity]; exact identity_complexStructure A _ y)
    P.reference.normalize P.reference.ambientDomain_open P.reference.normalize_smooth
    P.reference.inclusion_mem P.reference.normalize_leftInverse ψ hψ
    (P.reference.planes false 0) (P.reference.planes true 0) hp₀ hp₁

end JainFirst.Unconditional.CompactIdentityFace
