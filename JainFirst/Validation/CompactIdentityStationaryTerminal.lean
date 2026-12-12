module

public import JainFirst.Validation.CompactIdentityFrozenMeasured
public import JainFirst.Validation.CompactIdentityStationaryIntertwine
public import JainFirst.Validation.CompactFullStationaryFrozenMiddle
import all JainFirst.Native.StripAnalysis.FibrePartition

/-! Exact completed intertwining from the original stationary compact
identity state derivative to its full-H time model. At the original growing
weight, the entire signed interval supplies the inverse. No new state
chart is selected. Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.RelativeIdentityRegularity
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm
  JainFirst.Native.StripAnalysis Native.Slice.Block
  Unconditional.ContinuationIdentityFace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityStationaryTerminalFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local notation "G" => compactIdentity_clockFrozenFrame P K hMap
local notation "T" => compactIdentity_clockFrozenCompactTube P K hMap

local notation "Feature" => CompactReadoutFeature D
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Trace" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame u.atLower u.atUpper
local notation "OldTrace" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.ambientFrame.frame u.atLower u.atUpper
local notation "Lower" => cobordismFixedBoundary_embeddingBrane j₀
local notation "Upper" => cobordismFixedBoundary_embeddingBrane j₁

private local instance compactIdentityStationaryTerminalStateNormedSpace (index : Type)
    [Fintype index] (weight : ℝ) (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

/-- The actual original state differential, not just its smooth-core
representative, is onto at a physical stationary chord. Its full complex
structure, both rail traces and exactly the given growing weight are kept. -/
theorem compactIdentity_derivative_surjective_stationary
    (hL : range ⇑j₀ = L₀) (hU : range ⇑j₁ = L₁)
    (hj₀ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 ≤ δ) {gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization A Lower Upper (chordFlow A 0) input gap) :
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b,(0,c))) 0) := by
  let F := K.ambientFrame
  let G' := G
  let data := selectedCompactRelativeData Qf Qr bf br 0 c
  let q (p : Feature × Fibre) := T.smoothReadout (p.1.2,p.2)
  let clock (p : Feature) := (p.1,p.2.1)
  let χ := compactContinuationFrozenFeatureAt 0 incl u.map G'.matrix false
  let J := continuationSpatialAmbientStructure incl P.reference.normalize data.complexStructure
  let H (p : (HilbertParameters × Point) × Ambient) :=
    continuationSpatialAmbientHamiltonian (form := Form) incl P.reference.normalize data.hamiltonian
      (p.1.2,p.2)
  let Jp (t : ℝ) := principal q clock J (c,frozenFeatureJet χ t,(0 : Fibre))
  let Zp (t : ℝ) := fderiv ℝ (fun x : Fibre ↦ zeroth q clock J H (c,frozenFeatureJet χ t,x)) 0
  obtain ⟨Z⟩ := compactIdentity_clockFrozen_normalizedEnd P K hMap hL hU hj₀ hj₁ hGap hSpec
  change NormalizedEndAttachment δ (P.reference.planes false 0) (P.reference.planes true 0) Jp Zp at Z
  obtain ⟨hJp,M,hM⟩ := compactIdentity_frozenTimeSymbol_measured P K hMap
  obtain ⟨_,_,hInv,_⟩ := Z.full_stationary_original_middle hδ hJp M hM
  have hPlanes : (fun b (_ : ℝ) ↦
      if b = true then P.reference.planes true 0 else P.reference.planes false 0) = Trace := by
    funext b s
    have h := compactIdentity_clockFrozenPlanes_eq_original_anchor P K hMap b s
    cases b <;> simpa using h.symm
  change (stripJetOperator δ (fun b (_ : ℝ) ↦
    if b = true then P.reference.planes true 0 else P.reference.planes false 0) 4 M).IsInvertible at hInv
  rw [hPlanes] at hInv
  obtain ⟨S',hT',hR,hMap',hG₀⟩ := exists_compactIdentity_clockFrozenWeightedTube P K hMap hδ
  let hF := compactIdentity_heldFrame_firstJetBound P K
  let hG := compactIdentity_clockFrozenFrame_firstJetBound P K hMap
  let a₀ : StripFibreMap OldTrace Trace :=
    ambientFrameFibreMap F G' j₀ j₁ u.atLower u.atUpper hF hG
  let b₀ : StripFibreMap Trace OldTrace :=
    ambientFrameFibreMap G' F j₀ j₁ u.atLower u.atUpper hG hF
  let a : StripFibreMap P.reference.planes Trace :=
    { toFun := a₀.toFun, smooth := a₀.smooth, jetBound := a₀.jetBound, valueBound := a₀.valueBound
      mapsPlanes := by rw [K.planes_eq_original]; exact a₀.mapsPlanes }
  let b : StripFibreMap Trace P.reference.planes :=
    { toFun := b₀.toFun, smooth := b₀.smooth, jetBound := b₀.jetBound, valueBound := b₀.valueBound
      mapsPlanes := by rw [K.planes_eq_original]; exact b₀.mapsPlanes }
  have hBA : ∀ᵐ z ∂ν, ∀ v, b.toFun z (a.toFun z v) = v :=
    Eventually.of_forall (ambientFrameGauge_inverse F G')
  have hAB : ∀ᵐ z ∂ν, ∀ v, a.toFun z (b.toFun z v) = v :=
    Eventually.of_forall (ambientFrameGauge_inverse G' F)
  let src := a.sourceEquiv b hBA hAB δ hδ 4
  let tgt := a.targetEquiv b hBA hAB 4
  let L := stripJetOperator δ Trace 4 M
  have hJoin (x : StripW1p δ P.reference.planes 4) : L (src x) = tgt (P.linearization x) := by
    let y := a.sourceMap δ 4 x
    change stripJetOperator δ Trace 4 M y = a.targetMap 4 (P.linearization x)
    apply Lp.ext
    filter_upwards [stripJetOperator_ae δ Trace 4 M y, hM, openStrip_ae,
      stripFibreFieldTransport_ae a.toFun a.smooth a.jetBound δ P.reference.planes Trace
        a.mapsPlanes 4 x, a.targetMap_ae 4 (P.linearization x),
      compactIdentity_linearization_shiftedPairFirstJet_ae P x] with z hLz hMz hz hYz hTz hD
    change y.val z = stripFibreJetField a.toFun z (x.val z) at hYz
    rw [hLz,hYz,hMz,hTz,hD,
      ← compactIdentity_frozenFirstJet_eq_timeSymbol P K hMap S' hT' hR hz]
    exact compactIdentity_clockFrozen_shiftedPairFirstJet P K hMap S' hT' hMap' hG₀
      hz (x.val z)
  have hOnto : Surjective L := by
    obtain ⟨e,he⟩ := hInv
    change Surjective (stripJetOperator δ Trace 4 M)
    rw [← he]
    exact e.surjective
  obtain ⟨_,_,_,hState,_,_,_,_,_,_⟩ := P.nativeSection
  rw [hState.fderiv]
  intro y
  obtain ⟨z,hz⟩ := hOnto (tgt y)
  obtain ⟨x,rfl⟩ := src.surjective z
  exact ⟨x,tgt.injective ((hJoin x).symm.trans hz)⟩

end JainFirst.Unconditional.CompactIdentityFace
