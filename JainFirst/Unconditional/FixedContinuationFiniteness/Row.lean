module

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.Literal
public import JainFirst.Unconditional.FixedContinuationFiniteness.Pairs
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp

/-! The actual weighted physical residual on every held moving composition splice. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Unconditional.FixedContinuationChain
open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 460000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance finMovingRowFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finMovingRowRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance finMovingRowAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance finMovingRowSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance finMovingRowTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finMovingRowSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance finMovingRowFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finMovingRowFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finMovingRowFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance finMovingRowFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance finMovingRowFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance finMovingRowFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v


open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned

variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)

set_option linter.unusedSectionVars false


local notation "Start" d:max => HamiltonianChord Datum ((Track d) chordStart) High
local notation "Finish" d:max => HamiltonianChord Datum ((Track d) chordFinish) High
local notation "Sol" d:max x:max y:max => ContinuationStrip
  (AdmissibleContinuationFamily.data (Family.family (K d)) (a d))
    (Track d) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)

open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Validation.CompositionHeldInput

local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Λ" => HilbertParameters
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))

open JainFirst.Validation.CompositionWindowFourths
  JainFirst.Validation.HomotopyCompositionResidual
  JainFirst.Unconditional.ContinuationPreglueResidual

local notation "Fres" d:max c:max T:max Y:max => weightedPhysical δ
  (physicalResidual incl (translatedData (Family.family (K d)) (Family.family (K (!d)))
    (a d) (a (!d)) T c) Y)

theorem literalSplice_bound
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (he : edge ∉ s) (c : Λ × Λ)
    (d : Bool) (g : Finish d) (o : Start d) (i : Finish (!d))
    (u₁ : Sol d g o)
    (u₂ : ContinuationStrip ((K (!d)).family.data (a (!d))) (Track (!d)) (fun _ ↦ High)
      i.val g.val)
    (Y : ℝ → C(Square, Target)) (hY : LiteralSplice hQ W s p b K a d g o i u₁ u₂ Y) :
    ∃ μ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ hf : MemLp (Fres d c T (Y T)) 4 ν,
        ‖hf.toLp (Fres d c T (Y T))‖ ≤ C * Real.exp (-(min μ (1 - δ) * T)) := by
  obtain ⟨ψ,Q₀,Q₁,hψmem,hψzero,hψ₀,hψ₁,hLiteral⟩ := hY
  have outgoing := hPacket.2.2.2.2.2.1 s
  have incoming := hPacket.2.2.2.2.2.2.1 s he
  obtain ⟨r,_,hr,_,_,_,hj,_,_⟩ := selectedContinuation_fullEndJets_of_retainedRates
    hQ W s p b outgoing incoming (K d) (a d) (input := g) (output := o) u₁
  obtain ⟨_,r',_,hr',_,_,_,hj',_⟩ := selectedContinuation_fullEndJets_of_retainedRates
    hQ W s p b outgoing incoming (K (!d)) (a (!d)) (input := i)
      (output := nextStart hQ W s p b d g) u₂
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hμ := lt_min hr hr'
  refine ⟨min r r',hμ,?_⟩
  suffices hh : ∃ C ≥ (0 : ℝ), 0 < min (min r r') (1 - δ) ∧ ∀ᶠ T : ℝ in atTop,
      ∃ hf : MemLp (Fres d c T (Y T)) 4 ν,
        ‖hf.toLp (Fres d c T (Y T))‖ ≤ C * Real.exp (-(min (min r r') (1 - δ) * T)) by
    obtain ⟨C,hC,_,hb⟩ := hh
    exact ⟨C,hC,hb⟩
  refine original_composition_weightedPhysical_L4 (K d).family (K (!d)).family
    (a d) (a (!d)) c (retainedData_hamiltonian_zero hQ W s p b)
    g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁ u₁ u₂ hμ
    (endJetsAt_mono_rate hj (min_le_left r r'))
    (endJetsAt_mono_rate hj' (min_le_right r r')) incl hδ.le hδ₁ Y ?_ ?_ hω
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

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
