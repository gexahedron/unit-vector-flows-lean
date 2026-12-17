module

public import JainFirst.Validation.CompositionSingleHeldRestoration
public import JainFirst.Validation.CompositionHeldInput

/-!
# First production, before any separate literal preglue or frame is chosen

This entry is ONLY for the common initial existential constructor. It
returns the given inputs' single chart, literal preglue, three physical
region laws and framed sections on that same preglue. It is not a way to
replace an already held chart or transfer estimates from an unrelated
choice. No weighted estimate or phase choice is assumed.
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
open JainFirst.Validation.CompositionHeldInput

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

local instance compositionInitialTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionInitialTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance compositionInitialBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionInitialJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))

set_option maxRecDepth 4096 in
/-- All objects here are produced for the same selected comparison
pair. The chart and compactification occur once, at the initial seam.
The two shifted maps, central cutoff, and only restored equation carry
the same original relative parameter, endpoints, and retained weight. -/
theorem exists_original_selected_chart_three_regions_and_single_restoration
    (he : edge ∉ s)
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
      uIn.val g.val) :
    ∃ (ψ : PartialDiffeomorph Model 𝓘(ℝ, ChartModel) Target ChartModel ∞)
      (Q₀ Q₁ : Submodule ℝ ChartModel) (Y : ℝ → C(Square, Target)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (upperBrane edge hR s).support Q₁ ∧
      (∀ᶠ T : ℝ in atTop,
        let U := JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T
        EqOn (stripMap (Y T)) U JainFirst.Floer.closedStrip ∧
        (∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) ∧
        ∀ v : C(Square, Target), EqOn (stripMap v) U JainFirst.Floer.closedStrip → v = Y T) ∧
      (∀ᶠ T : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip ∧
        EqOn (stripMap (Y T))
          (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u₁.map) (stripMap u₂.map) T) Buffer ∧
        ∀ q ∈ Buffer,
          stripMap u₁.map (q + (T, 0)) ∈ ψ.source ∧
          stripMap u₂.map (q - (T, 0)) ∈ ψ.source ∧
          TauCeti.Floer.preglue (fun _ ↦ (0 : ChartModel)) (ψ ∘ stripMap u₁.map)
            (ψ ∘ stripMap u₂.map) T q ∈ ψ.target) ∧
      (∀ᶠ T : ℝ in atTop,
        (∀ z ∈ JainFirst.Floer.closedStrip, z.1 ≤ -1 → stripMap (Y T) z = stripMap u₁.map (z + (T, 0))) ∧
      (∀ z ∈ JainFirst.Floer.closedStrip, 1 ≤ z.1 → stripMap (Y T) z = stripMap u₂.map (z - (T, 0)))) ∧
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
  obtain ⟨ψ,Q₀,Q₁,Y,hψmem,hψzero,hψ₀,hψ₁,hOriginal⟩ :=
    exists_selectedComposition_originalChart_andPreglue hQ W s p b forward he
      Kplus Kminus bplus bminus g (uOut := uOut) (uIn := uIn) u₁ u₂
  have hLiteral : ∀ᶠ T : ℝ in atTop,
      EqOn (stripMap (Y T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) JainFirst.Floer.closedStrip ∧
      ∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t := by
    filter_upwards [hOriginal] with T ht
    exact ⟨ht.1,ht.2.1⟩
  refine ⟨ψ,Q₀,Q₁,Y,hψmem,hψzero,hψ₀,hψ₁,hOriginal,?_,?_,?_⟩
  · have hg (t : ChordInterval) : g.val t = g.val chordStart :=
      Native.Gluing.chord_constant_of_zeroHamiltonian Datum
        (retainedData_hamiltonian_zero hQ W s p b) g t
    have hLimL := tendsto_stripMap_atTop_of_face u₁.map (fun t ↦ (u₁.atInput t).trans (hg t))
    have hLimR := tendsto_stripMap_atBot_of_face u₂.map (fun t ↦ (u₂.atOutput t).trans (hg t))
    have hBuf := JainFirst.StripGluing.eventually_commonChart_preglue_mem_target
      ψ.toOpenPartialHomeomorph hψmem hψzero hLimL hLimR
    filter_upwards [hLiteral,hBuf] with T hp hb
    have hEq := hp.1
    have hS₁ : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap u₁.map)
        (Set.prod Set.univ (Icc (0 : ℝ) 1)) := u₁.smooth.mono (fun _ h ↦ h.2)
    have hS₂ : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap u₂.map)
        (Set.prod Set.univ (Icc (0 : ℝ) 1)) := u₂.smooth.mono (fun _ h ↦ h.2)
    have hPS := JainFirst.StripGluing.contMDiffOn_chartPreglue ψ hS₁ hS₂ T hb
    have hs : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip :=
      (hPS.mono (fun _ hz ↦ ⟨mem_univ _, hz⟩)).congr hEq
    refine ⟨hs,?_,hb⟩
    intro z hz
    exact hEq (show z ∈ JainFirst.Floer.closedStrip from hz.2)
  · filter_upwards [hLiteral] with T hp
    exact ⟨fun z hz hl ↦ (hp.1 hz).trans (JainFirst.StripGluing.chartPreglue_left _ _ _ hl),
      fun z hz hr ↦ (hp.1 hz).trans (JainFirst.StripGluing.chartPreglue_right _ _ _ hr)⟩
  · exact exists_original_literal_pair_single_restoration hQ W s p b forward
      hδ outgoing incoming Kplus Kminus bplus bminus c g (uOut := uOut) (uIn := uIn) u₁ u₂
      ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁ Y hLiteral

/-- info: 'JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_selected_chart_three_regions_and_single_restoration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_original_selected_chart_three_regions_and_single_restoration

end JainFirst.Private.OriginalCompositionHeldSingleRestoration
