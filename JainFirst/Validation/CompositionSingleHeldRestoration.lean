module

public import JainFirst.Validation.CompositionActualHeldNativeRows
public import JainFirst.Validation.CompositionSelectedRestoredRows

/-!
# One retained restoration on the original held moving pair

Use only the selected retention constructor with its enriched predecessor.
Take one jet carrier, one coefficient family and one physical readout; the
raw matrices and their two certified factors precede the common threshold.
The residual is not declared zero inside the enclosing window.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Private.OriginalCompositionHeldSingleRestoration

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Private.OriginalCompositionSelectedAdmissionRetention

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionRestoredTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionRestoredTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a


local notation "RoundTrack" => lowerTrack G edge hRef Up hUp WB a forward
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "Jlow" => lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance compositionSingleBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionSingleJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- The pair's actual restored framed sections live at the original
retained weight and on the original translated data. The displayed
jet membership, support, and physical readout coexist on each such row.
The input hLiteral is the original supplied preglue, not a new choice. -/
theorem exists_original_literal_pair_single_restoration
    {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)
    (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ) (c : Λ × Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) (upperBrane edge hR s).support)
    {uOut : HamiltonianChord Datum (Track forward chordStart) (upperBrane edge hR s).support}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) (upperBrane edge hR s).support}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ (upperBrane edge hR s).support)
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ (upperBrane edge hR s).support)
      uIn.val g.val)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (ψ : PartialDiffeomorph Model 𝓘(ℝ, B) Target B ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ B)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (upperBrane edge hR s).support Q₁)
    (Y : ℝ → C(Square, Target))
    (hLiteral : ∀ᶠ T : ℝ in atTop,
      EqOn (stripMap (Y T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) JainFirst.Floer.closedStrip ∧
      ∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) :
    ∃ (Tu : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₁.map) d))
      (Tv : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₂.map) d))
      (m : ℝ → C(Square, J → M3)) (BM : ℝ) (KF : Set F) (L : ℝ)
      (AC : FixedCoefficients incl F) (N : CompositionReadoutWitness WB AC)
      (L₀ L₁ : Set Ambient) (T₀ : ℝ),
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₁.map) d)
        (Tu d).matrix) ∧
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₂.map) d)
        (Tv d).matrix) ∧
      0 ≤ BM ∧ IsCompact KF ∧ 0 ≤ L ∧ 0 < AC.radius ∧ AC.radius ≤ N.baseRadius ∧
      (∀ f ∈ AC.featureSet, ActualFrameFeature incl f.2.2.2) ∧
      (∀ f ∈ AC.featureSet,
        fiberDerivative N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.2 ∧
          N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.1) ∧
      AC.featureSet = KF ∧ AC.backgroundSet = KF ×ˢ closedBall (0 : Point →L[ℝ] F) L ∧
      IsCompact L₀ ∧ IsCompact L₁ ∧
      L₀ ⊆ range (incl ∘ Jlow) ∧ L₁ ⊆ range (incl ∘ Jup) ∧
      3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        RawLaws Tu Tv (sphereCoords (g.val chordStart)) (fun r ↦ sphereCoordsC (Y r)) T (m T) ∧
        (∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (stripMap (m T)) JainFirst.Floer.closedStrip z‖ ≤ BM) ∧
        (let base := actualSpliceBase WB forward T (Y T) (sphereCoords (g.val chordStart)) (m T)
         ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip ∧
         ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip ∧
         ∀ z ∈ JainFirst.Floer.closedStrip, (augmentedFeatureAt forward T base z,
           fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) ∈
           KF ×ˢ closedBall (0 : Point →L[ℝ] F) L) ∧
        ∃ S : FramedSectionAt (translatedData Kplus.family Kminus.family bplus bminus T c) δ
          (RoundTrack T) (fun _ ↦ (upperBrane edge hR s).support)
          (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q))
          (fun _ ↦ upperBrane edge hR s) uIn.val uOut.val AC (Y T),
          (∀ z ∈ JainFirst.Floer.closedStrip, stripMap S.features z =
            augmentedFeatureAt forward T (actualSpliceBase WB forward T (Y T) (sphereCoords (g.val chordStart)) (m T)) z) ∧
          (∀ z ∈ JainFirst.Floer.closedStrip, (stripMap S.features z).2.2.1 =
            sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2)) ∧
          (∀ z ∈ JainFirst.Floer.closedStrip, ∀ w ∈ ball (0 : Fibre) AC.radius,
            planarGaugeAmbientMotion WB
              (sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2))
              (N.baseReadout ((stripMap S.features z).2.2.2, w)) =
                incl (S.tube.tube (z, w))) ∧
          ContMDiffOn 𝓘(ℝ, Point) Model ∞
            (stripMap (sectionGaugePhysicalMap WB forward T 0 (Y T))) JainFirst.Floer.closedStrip ∧
          (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (Y T) (q,chordStart)) ∈ L₀) ∧
          (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (Y T) (q,chordFinish)) ∈ L₁) ∧
          (∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) ∧
          ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
            continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus T c) (Y T) z = 0 := by
  classical
  have hω : (NativeCylindricalEdgeFirst.edgeForm DartR).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic DartR)).isNondegenerate
  obtain ⟨Tu,Tv,m,BM,JP,KP,hTuC,hTvC,hBM,hJP,hKP,hPhysical,hRaw,hLaws,hPre⟩ :=
    exists_original_literal_pair_whole_jets_and_native_rows hQ W s p b forward
      outgoing incoming Kplus Kminus bplus bminus c g (uOut := uOut) (uIn := uIn) u₁ u₂
      ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁ Y hLiteral
  let pstar := sphereCoords (g.val chordStart)
  have hs : ∀ᶠ T : ℝ in atTop, ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip ∧
      ∀ z ∈ JainFirst.Floer.closedStrip, (incl (stripMap (Y T) z),
        fderivWithin ℝ (fun w ↦ incl (stripMap (Y T) w)) JainFirst.Floer.closedStrip z) ∈ JP := by
    filter_upwards [hPre, hPhysical] with T hp hj
    exact ⟨hp.1, hj⟩
  obtain ⟨KF, Kc, L, hKF, _, hL, hKbase, hJet⟩ :=
    exists_actualSplice_compactAugmentedJet WB forward Y pstar m JP hJP hBM hs hRaw
  have hKact (f : F) (hf : f ∈ KF) : ActualFrameFeature incl f.2.2.2 :=
    actualFrameFeature_movingFeatures pstar Kc (hKbase f hf)
  obtain ⟨AC,N,L₀,L₁,hAct,hZero,hAC,hAJ,hL₀,hL₁,hL₀r,hL₁r,hRows⟩ :=
    exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts
      (G := G) (φ := φ) (edge := edge) (a := a)
      W s forward Kplus.family Kminus.family bplus bminus c hω
      Y pstar m uIn.val uOut.val hδ KP hKP hKF hKact hL hJet hPre
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3 : ℝ)).and (hLaws.and (hRaw.and (hJet.and hRows))))
  refine ⟨Tu,Tv,m,BM,KF,L,AC,N,L₀,L₁,T₀,hTuC,hTvC,hBM,hKF,hL,AC.radius_pos,
    N.radius_le,hAct,hZero,hAC,hAJ,hL₀,hL₁,hL₀r,hL₁r,(hT₀ T₀ le_rfl).1,?_⟩
  intro T hT
  obtain ⟨_,hl,hr,hj,hrow⟩ := hT₀ T hT
  exact ⟨hl,hr.2.2.2,hj,hrow⟩

/-- info: 'JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_single_restoration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_original_literal_pair_single_restoration

end JainFirst.Private.OriginalCompositionHeldSingleRestoration
