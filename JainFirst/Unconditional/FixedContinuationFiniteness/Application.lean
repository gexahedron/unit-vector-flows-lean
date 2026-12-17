module

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.Composition
public import JainFirst.Validation.CompositionActualHeldNativeRows

/-! Apply the original boundary formulas and the physical bound to the same preglued maps. -/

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

local instance finMovingApplicationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finMovingApplicationRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance finMovingApplicationAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance finMovingApplicationSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance finMovingApplicationTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finMovingApplicationSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance finMovingApplicationFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finMovingApplicationFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finMovingApplicationFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance finMovingApplicationFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance finMovingApplicationFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance finMovingApplicationFeatureJetProper : ProperSpace Jet := by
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
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "At" d:max x:max y:max u:max k:max => MovingAtIndex hQ W s p b (K d) δ (a d) x y u k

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

open JainFirst.Private.OriginalCompositionHeldBothRails

local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Round" d:max => lowerTrack G edge hRef Up hUp WB axes d

/-- Smoothness up to the boundary, the true moving track and both exterior
identities at once for each literal splice. -/
theorem literalSplice_admissible
    (d : Bool) (g : Finish d) (o : Start d) (i : Finish (!d))
    (u₁ : Sol d g o)
    (u₂ : ContinuationStrip ((K (!d)).family.data (a (!d))) (Track (!d)) (fun _ ↦ High)
      i.val g.val)
    (Y : ℝ → C(Square, Target)) (hY : LiteralSplice hQ W s p b K a d g o i u₁ u₂ Y) :
    ∀ᶠ T : ℝ in atTop,
      ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip ∧
      (∀ q, Y T (q,chordStart) ∈ (Round d) T q) ∧ (∀ q, Y T (q,chordFinish) ∈ High) ∧
      (∀ t, Y T (chordStart,t) = o.val t ∧ Y T (chordFinish,t) = i.val t) ∧
      (∀ z ∈ JainFirst.Floer.closedStrip, z.1 ≤ -1 → stripMap (Y T) z = stripMap u₁.map (z+(T,0))) ∧
      (∀ z ∈ JainFirst.Floer.closedStrip, 1 ≤ z.1 → stripMap (Y T) z = stripMap u₂.map (z-(T,0))) := by
  obtain ⟨ψ,Q₀,Q₁,hψmem,hψzero,hψ₀,hψ₁,hLiteral⟩ := hY
  have hb := eventually_heldComposition_both_original_rails hQ W s p b d
    (K d) (K (!d)) (a d) (a (!d)) g (uOut := o) (uIn := i) u₁ u₂
    ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁ Y hLiteral
  have hg (t : ChordInterval) : g.val t = g.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) g t
  have hLimL := tendsto_stripMap_atTop_of_face u₁.map (fun t ↦ (u₁.atInput t).trans (hg t))
  have hLimR := tendsto_stripMap_atBot_of_face u₂.map (fun t ↦ (u₂.atOutput t).trans (hg t))
  have hs := JainFirst.StripGluing.eventually_contMDiffOn_chartPreglue ψ hψmem hψzero
    (u₁.smooth.mono (fun _ h ↦ h.2)) (u₂.smooth.mono (fun _ h ↦ h.2)) hLimL hLimR
  filter_upwards [hLiteral,hb,hs] with T ht hb' hs'
  exact ⟨(hs'.mono (fun _ h ↦ ⟨mem_univ _,h⟩)).congr ht.1, hb'.1,hb'.2,ht.2,
    fun z hz hl ↦ (ht.1 hz).trans (JainFirst.StripGluing.chartPreglue_left _ _ _ hl),
    fun z hz hr ↦ (ht.1 hz).trans (JainFirst.StripGluing.chartPreglue_right _ _ _ hr)⟩

/-- One threshold for the geometric preglue and its actual residual. -/
theorem selected_moving_composition
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (he : edge ∉ s) (c : Λ × Λ) (d : Bool)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hreg : ∀ e : Bool, Reg e)
    (Y : Pairs d → ℝ → C(Square, Target))
    (hY : SelectedSplices hQ W s p b K a δ d Y) :
    ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T₀ ≥ (0 : ℝ),
      ∀ (j : Pairs d) (T : ℝ), T₀ ≤ T →
        ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y j T)) JainFirst.Floer.closedStrip ∧
        (∀ q, Y j T (q,chordStart) ∈ (Round d) T q) ∧ (∀ q, Y j T (q,chordFinish) ∈ High) ∧
        (∀ t, Y j T (chordStart,t) = j.2.1.val t ∧ Y j T (chordFinish,t) = j.2.2.1.val t) ∧
        (∀ z ∈ JainFirst.Floer.closedStrip, z.1 ≤ -1 →
          stripMap (Y j T) z = stripMap j.2.2.2.1.val.map (z+(T,0))) ∧
        (∀ z ∈ JainFirst.Floer.closedStrip, 1 ≤ z.1 →
          stripMap (Y j T) z = stripMap j.2.2.2.2.val.map (z-(T,0))) ∧
        ∃ hf : MemLp (Fres d c T (Y j T)) 4 ν,
          ‖hf.toLp (Fres d c T (Y j T))‖ ≤ C * Real.exp (-(κ * T)) := by
  have hfinite : Finite (Pairs d) :=
    finite_rigidPairs hQ W s p b K a δ ordinaryAxes H aL hPacket hδ he d S₀ hStage hreg
  obtain ⟨κ,hκ,C,hC,t,ht,hb⟩ := uniform_moving_composition hQ W s p b K a δ
    ordinaryAxes H aL hPacket hδ hδ₁ he c d S₀ hStage hreg Y hY
  have h (j : Pairs d) := literalSplice_admissible hQ W s p b K a d
    j.1 j.2.1 j.2.2.1 j.2.2.2.1.val j.2.2.2.2.val (Y j) (hY j)
  obtain ⟨t',ht'⟩ := eventually_atTop.mp (eventually_all.mpr h)
  refine ⟨κ,hκ,C,hC,max t t',ht.trans (le_max_left _ _),?_⟩
  intro j T hT
  obtain ⟨hs,hL,hU,hf,hl,hr⟩ := ht' T ((le_max_right t t').trans hT) j
  exact ⟨hs,hL,hU,hf,hl,hr,hb j T ((le_max_left t t').trans hT)⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
