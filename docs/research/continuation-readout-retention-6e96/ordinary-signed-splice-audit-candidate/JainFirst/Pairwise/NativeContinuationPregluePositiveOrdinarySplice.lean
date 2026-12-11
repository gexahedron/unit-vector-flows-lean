module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators
public import JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators
public import JainFirst.Pairwise.NativeRetainedContinuationIndexZeroInverse
public import JainFirst.Pairwise.NativeOrdinaryOriginalDirectionalAllStages
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhysicalColumnDefect

/-!
# The original positive ordinary one-phase splice

Research source. The original ordinary and continuation components, their
Hamiltonians, weight, recovery, state, and physical phase remain fixed. Local
regularity and indices concern those two original components only. The full
preglue inverse, exact phase slice, augmented invertibility and rank one are
conclusions. The original translation is selected once, before the accuracy
and neck. This file covers the positive ordinary endpoint; it does not claim
the other endpoint cases or the complete paper action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold
  Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Native.StripAnalysis
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] assemblyJetProper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, Point)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

/-- Literal original coefficient representation; no new coefficient is chosen. -/
private theorem positiveOrdinarySplice_originalCoefficient
    {P : Floer.StripData (I := sphereProductModel (Dart E))
      (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G P stage}
    (axes : Dart E → Vec3) (u : Floer.Strip P i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) ∧
      (∀ᵐ z ∂ν, ∀ v : Fibre, sectionCoefficient C z (0, v, 0) = v) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m P.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m P.complexStructure
  refine ⟨?_, ?_⟩
  · change C.tube.spatialLinearization C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth =
        stripJetOperator δ C.planes 4
          (C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open g f
            C.principal_smooth C.residual_smooth)
    exact C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain
      C.domain_open g f C.principal_smooth C.residual_smooth
  · change ∀ᵐ z ∂ν, ∀ v : Fibre,
      C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open g f
        C.principal_smooth C.residual_smooth z (0, v, 0) = v
    filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open
      g f C.principal_smooth C.residual_smooth C.background_mem] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)

variable [DecidableEq V]
variable {axes₀ : Dart E → Vec3} {ε₀ : ℝ}
  {F₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes₀ F₀ aL) {δ : ℝ}
  (hw : StageWeight G φ P δ)
  {hε : 0 < ε₀} {hπ : ε₀ < Real.pi} {localRate : ℝ}
  (hPacket : OriginalLocalPacket ε₀ hε hπ localRate δ F₀ aL)
  {stage : Finset E} {i o : mixedStageChord G (P.data stage) stage}
  (axes : Dart E → Vec3) (u : Floer.Strip (P.data stage) i o)
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set (RoundGraphSpatialFeature E))
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Dart E → Vec3) ρ))
  (hZero : ∀ q : Square,
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
  (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
        sphereProductInclusion (Dart E) y -
          sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))) = y)
  (Brec : ℝ) (hBrec : 0 < Brec)
  (hRecovery : ∀ (shift : ℝ) (e : (ℝ × ℝ) → (Dart E → Vec3)) (z : ℝ × ℝ),
    z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffAt ℝ ∞ ξ z ∧
      ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brec * (‖e z‖ + ‖fderiv ℝ e z‖))
  (rTrace : ℝ) (hTracePos : 0 < rTrace) (hTraceRadius : rTrace ≤ ρ)
  (hTrace : ∀ (side : Bool) (s : ℝ) (y : Dart E → UnitSphere),
    y ∈ (mixedStageBoundaryBrane G φ stage side).support →
    let q : ChordInterval × ChordInterval :=
      (stripParameter s, if side then chordFinish else chordStart)
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < rTrace →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ C.planes side s)
  (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
  (hu : u.Nonstationary) (hδ : 0 ≤ δ)
  (hBase : ∃ cap : ℝ, BaseModelWeightCap G φ ε₀ cap ∧ δ < cap)
  (hOrdOnto : Surjective C.linearization) (hOrdIndex : C.linearization.index = 1)
  {D₀ : ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {Pminus Pplus : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {O Kfamily : Set (Dart E → UnitSphere)}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane :
    ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {X Xc : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Xc] [NormedSpace ℝ Xc] [FiniteDimensional ℝ Xc]

local instance positiveOrdinarySpliceCentralJetProper : ProperSpace (Xc × ((ℝ × ℝ) →L[ℝ] Xc)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] Xc) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Xc × ((ℝ × ℝ) →L[ℝ] Xc))

include hw hPacket hρ hU hKU hQ hZero hRecover hBrec hRecovery
  hTracePos hTraceRadius hTrace hH hu hδ hBase hOrdOnto hOrdIndex in
/-- A positive ordinary breaking has a uniformly bounded inverse on its exact
original physical phase slice. The complete original translation, chart/state,
central coefficient, two reverse cuts and both partitions are retained in the
construction. Every smallness estimate is derived after fixing one accuracy. -/
theorem exists_positive_originalOrdinary_onePhaseInverse
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) (P.data stage)
      G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip (family.data a) lower upper o.val output}
    (CK : RetainedNativeChart (Z := Xc × (Point →L[ℝ] Xc)) family δ
      lower upper lowerBrane upperBrane o.val output)
    (xK : StripW1p δ CK.planes 4) (gK : ChartReadoutGeometry incl CK)
    (hxK : xK ∈ CK.tube.core) (hMapK : CK.tube.map xK = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (hCentralFred : (fderiv ℝ (fun q ↦ CK.sectionMap (q, a)) xK).IsFredholm)
    (hCentralOnto : Surjective (fderiv ℝ (fun q ↦ CK.sectionMap (q, a)) xK))
    (hCentralIndex : (fderiv ℝ (fun q ↦ CK.sectionMap (q, a)) xK).index = 0)
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (BT : BreakingBoundaryTraces T.toPositiveBreakingFrames.toBreakingFrameFamily)
    (phase : PositiveCompactPhase T)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hRate : EndpointRateSupplier (P.data stage) G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar (family.data a) lower upper (P.data stage)
      G.vertexConstraint (edgeStage stage)) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z ↦ (v.val z).1) =ᵐ[ν]
        (fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 ∧
      ∃ Bound > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        64 ≤ R ∧ phase.neck ≤ R ∧ BT.start ≤ R ∧
        ∀ hR : phase.neck ≤ R, ∀ hBT : BT.start ≤ R,
        let W := T.frames R (BT.start_le.trans hBT)
        let phaseR := phase.functional hδ ⟨R, hR⟩
        ∃ Qfull : StripLp (E := Fibre) 4 →L[ℝ] StripW1p δ W.planes 4,
          (fderiv ℝ W.sectionMap 0).comp Qfull =
            ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) ∧
          Qfull.range = phaseR.ker ∧
          InjOn (fderiv ℝ W.sectionMap 0) (phaseR.ker : Set (StripW1p δ W.planes 4)) ∧
          ((fderiv ℝ W.sectionMap 0).prod phaseR).IsInvertible ∧
          Module.finrank ℝ (fderiv ℝ W.sectionMap 0).ker = 1 ∧
          ‖Qfull‖ ≤ Bound := by
  classical
  obtain ⟨v, hRaw, hValue, hNonzero, hKernel, Nphase, hNphase, _hN64,
      Bphase, hBphase, hPhase⟩ :=
    exists_positive_originalCompact_physicalColumn_response
      G φ P hw hPacket axes u C Q hZero hH hu hδ T phase hNatural
  obtain ⟨hCanonical, hCanonicalLong⟩ :=
    positiveOrdinarySplice_originalCoefficient G φ axes u C
  have hKernelCoefficient :
      stripJetOperator δ C.planes 4 (sectionCoefficient C) v = 0 := by
    rw [← hCanonical]
    exact hKernel
  have hSlope : |δ| ≤ δ := by rw [abs_of_nonneg hδ]
  have hDir : ∀ α : ℝ, |α| ≤ δ →
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) α)).IsFredholm ∧
      ∃ Qdir : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) α)).comp
          Qdir = ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) := by
    intro α hα
    exact ⟨isFredholm_originalOrdinary_directional_allStages
        G φ P hw hBase u axes hH C α hα,
      exists_originalOrdinary_directional_rightInverse_allStages
        G φ P hw hBase u axes hH C hOrdOnto α hα⟩
  have hOriginalRank : Module.finrank ℝ C.linearization.ker = 1 :=
    (C.linearization.finrank_ker_eq_iff_index_eq hOrdOnto).mpr
      (by simpa only [Nat.cast_one] using hOrdIndex)
  let DO := stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) δ)
  have hFredO : DO.IsFredholm := (hDir δ hSlope).1
  obtain ⟨QO, hQO⟩ := (hDir δ hSlope).2
  have hRankO : Module.finrank ℝ DO.ker ≤ 1 :=
    NativeOrdinaryStagePhaseSliceInverse.sectionDirectional_finrank_ker_le_of_growing
      G φ C hδ hOrdOnto hOriginalRank.le hDir δ hSlope
  obtain ⟨N, hN, hNLong, BK, hBK, hCentral⟩ :=
    exists_positive_originalCentral_cutoff_commutators CK xK gK hxK hMapK hEnd
      T.toPositiveBreakingFrames
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate hδ
  let DK := stripJetOperator 0 CK.planes 4 (stripSmoothWeightSpliceSymbol N δ)
  have hCentralInverse : DK.IsInvertible :=
    originalRetainedState_smoothCoefficient_isInvertible
      a hCentralFred hCentralOnto hCentralIndex N hN hNLong
  let QK := DK.inverse
  have hQK : DK.comp QK = ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) :=
    hCentralInverse.self_comp_inverse
  have hRankK : Module.finrank ℝ DK.ker = 0 :=
    (DK.finrank_ker_eq_iff_index_eq hCentralInverse.surjective).mpr
      (by simpa only [Nat.cast_zero] using
        DK.index_eq_zero_of_bijective hCentralInverse.bijective)
  obtain ⟨BO, hBO, hOrdinary⟩ :=
    exists_positive_originalOrdinary_cutoff_commutators G φ axes u C ρ U Q
      hρ hU hKU hQ hRecover Brec hBrec hRecovery
      rTrace hTracePos hTraceRadius hTrace T.toPositiveBreakingFrames BT
      hδ hH hRate hcol
  let B := max 1 (max BO BK)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBOB : BO ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBKB : BK ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let H := max 1 (max ‖QO‖ ‖QK‖)
  have hHnorm : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQOH : ‖QO‖ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hQKH : ‖QK‖ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  let t := Real.exp |δ|
  let g := Real.exp |δ| * (1 + |δ|)
  let A := 2 * g * t * B ^ 2 * H
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let CC := t * ((1 + δ) * ‖v‖)
  have hCC : 0 ≤ CC := by dsimp [CC]; positivity
  let Ccolumn := (Real.exp δ * (1 + δ)) * (BO * ((1 + δ) * ‖v‖))
  let Iphase := ∫ z, |phaseColumnDensity phase.phase.test
    (fun q ↦ (T.frames phase.neck phase.start_le).tube.frame 0
      (q - ((-phase.neck), 0)) (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν
  let CF := H * B * t ^ 2
  let CR := H * B * g ^ 2
  let CP := Bphase * (2 * A) * CC
  let Bound := max 1 ((1 + 2 * (Ccolumn + 2 * A) * Bphase) * (2 * A))
  have hBound : 0 < Bound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨ε, hε, hBudgets⟩ :=
    exists_accuracy_eventually_signedSplice_budgets
      δ cutoffDerivativeBound BO BK CF CR CC CP Iphase
      hδ cutoffDerivativeBound_nonneg hBO.le hBK.le
      (by dsimp [CF]; positivity) (by dsimp [CR]; positivity) hCC
      (by dsimp [CP]; positivity)
  refine ⟨v, hRaw, hValue, hNonzero, hKernel, Bound, hBound, ?_⟩
  filter_upwards [hOrdinary ε hε, hBudgets, eventually_ge_atTop Nphase,
    eventually_ge_atTop BT.start] with R hOrdinaryR hBudgetsR hRN hRBT
  obtain ⟨hR64, heo, hek, hForwardSmall, hReverseSmall, hColumnSmall, hPhaseSmall⟩ := hBudgetsR
  have hRphase : phase.neck ≤ R := hNphase.trans hRN
  refine ⟨hR64, hRphase, hRBT, ?_⟩
  intro hR hBT
  let W := T.frames R (BT.start_le.trans hBT)
  let eo := ε + δ / (R / 4) ^ 2 * BO + (64 * cutoffDerivativeBound / R) * BO
  let ek := (64 * cutoffDerivativeBound / R) * BK
  obtain ⟨L, _hLraw, hL, hLLong, AO, CO, hAO, _hCO, _hOrdinaryJets,
      hAOSource, _hCOSource, _hAOTarget, _hCOTarget,
      hPatch, _hSourceCut, _hMerge, hCut, hPartitionO, _hSymbols,
      hForwardO, hReverseO⟩ := hOrdinaryR.2 hBT
  obtain ⟨LK, hLK, hLKLong, AK, CKcut, _hAK, _hCKcut, _hCentralJets,
      hAKSource, _hCKSource, _hAKTarget, hCKTarget, hPartitionK,
      hForwardK, hReverseK⟩ := hCentral R hR64 (BT.start_le.trans hBT)
  have hCompleted :
      stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ) =
        stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol LK δ) :=
    completed_smoothWeight_operator_eq W.planes 4 δ L LK hLLong hLKLong
      (hL.symm.trans hLK)
  rw [← hCompleted] at hForwardK hReverseK
  obtain ⟨hc, hPhaseNorm, hColumnNorm, hResponse⟩ :=
    hPhase ⟨R, hR⟩ hRN AO hAO
  let column := physicalPatchedColumnMap v (-R) δ hSlope AO
  have hColumn : ‖column‖ ≤ Ccolumn :=
    hColumnNorm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAOSource (by positivity)) (by positivity))
  have hDefect :
      ‖(stripJetOperator δ W.planes 4 L).comp column‖ ≤ CC * eo := by
    calc
      _ ≤ Real.exp |δ| * (eo * ((1 + |δ|) * ‖v‖)) :=
        norm_original_physicalPatchedColumnMap_defect_le
          L (sectionCoefficient C) hLLong hCanonicalLong v hKernelCoefficient
          (-R) δ hSlope AO heo hForwardO
      _ = CC * eo := by
        dsimp [CC, t]
        simp only [abs_of_nonneg hδ]
        ring
  have hDefectOne :
      ‖(stripJetOperator δ W.planes 4 L).comp column‖ ≤ 1 :=
    hDefect.trans hColumnSmall
  have hResponseSmall :
      ‖(Real.exp (δ * R) • phase.functional hδ ⟨R, hR⟩).comp column -
          ContinuousLinearMap.id ℝ ℝ‖ +
        Bphase * ((2 * A) * ‖(stripJetOperator δ W.planes 4 L).comp column‖) ≤ 1 / 2 := by
    calc
      _ ≤ (δ / R) * Iphase + Bphase * ((2 * A) * (CC * eo)) :=
        add_le_add hResponse
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hDefect (mul_nonneg (by norm_num) hA)) hBphase.le)
      _ = (δ / R) * Iphase + CP * eo := by dsimp [CP]; ring
      _ ≤ 1 / 2 := hPhaseSmall
  obtain ⟨Qfull, hRight, hRange, hInjective, hInvertible, hRank, hNorm⟩ :=
    exists_weighted_onePhaseInverse_of_actual_twoPatch
      C.planes CK.planes W.planes δ (-R) L hLLong DO DK QO QK hQO hQK
      hFredO.finite_ker hCentralInverse.isFredholm.finite_ker hRankO hRankK
      AO CO AK CKcut (fun z ↦ positiveWeight R z.1) hPartitionO hPartitionK
      B H eo ek hB.le hHnorm.le heo hek
      (hPatch.trans hBOB) (hCut.trans hBOB)
      (hAKSource.trans hBKB) (hCKTarget.trans hBKB) hQOH hQKH
      hForwardO hReverseO hForwardK hReverseK hForwardSmall hReverseSmall
      (phase.functional hδ ⟨R, hR⟩) column (Real.exp (δ * R)) Bphase Ccolumn
      hc hBphase.le hPhaseNorm hColumn hDefectOne hResponseSmall
  refine ⟨Qfull, ?_, hRange, ?_, ?_, ?_, hNorm.trans (le_max_right _ _)⟩
  · rw [hL]
    exact hRight
  · rw [hL]
    exact hInjective
  · rw [hL]
    exact hInvertible
  · rw [hL]
    exact hRank

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
