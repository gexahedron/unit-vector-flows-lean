module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps
public import JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect

/-!
# Actual translated ordinary cutoff commutators

UNCOMPILED RESEARCH CANDIDATE.

The same selected recovery and actual ordinary cutoff maps turn the full
half-strip coefficient defects into whole-strip symbol estimates. The
original smooth and signed directional weights are retained. The final
completed patch and cut operators use only the production weight-zero
source translations; no weighted translation is treated as an isometry.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance ordinaryCutoffCommutatorJetProper :
    ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × ((ℝ × ℝ) →L[ℝ] F))

-- Ambient variable commands spell the original model directly. This avoids
-- relying on captured model aliases in those commands; all objects are unchanged.
variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set (RoundGraphSpatialFeature E))
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Dart E → Vec3) ρ))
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

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The pure longitudinal slot of the canonical ordinary coefficient
is the identity. This uses the actual retained centre formula, with its
original coefficient functions supplied explicitly. -/
private theorem ordinaryCutoff_canonical_longitudinal :
    ∀ᵐ z ∂ν, ∀ v : Fibre, sectionCoefficient C z (0, v, 0) = v := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m P.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m P.complexStructure
  change ∀ᵐ z ∂ν, ∀ v : Fibre,
    C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth z (0, v, 0) = v
  filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open g f
    C.principal_smooth C.residual_smooth C.background_mem] with z hz v
  simpa only [map_zero, add_zero] using hz (0, v, 0)

include hKU hQ hRecover in
/-- The original global recovery certificates give closed-strip
smoothness on an actual small-displacement region. No boundary
smoothness is inferred from an interior estimate. -/
private theorem ordinaryCutoff_closedFrames_of_recovery
    {input output : C(ChordInterval, Pt)}
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (e : Point → Ambient)
    (he : e = fun z ↦ ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0))))
    (O : Set Point) (hSmall : ∀ z ∈ O ∩ Floer.closedStrip, ‖e z‖ < ρ) :
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffOn ℝ ∞ (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ)
      (O ∩ Floer.closedStrip) ∧
    ContDiffOn ℝ ∞ (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ)
      (O ∩ Floer.closedStrip) := by
  subst e
  obtain ⟨_hOpen, _hξ, hM, hN, _hRead, _hInverse, _hJetInverse⟩ :=
    originalOrdinary_recovery_readout_local G φ axes u A C W ρ U Q hKU hQ hRecover shift
  exact ⟨hM.mono (fun z hz ↦ ⟨hSmall z hz, hz.2⟩),
    hN.mono (fun z hz ↦ ⟨hSmall z hz, hz.2⟩)⟩

include hρ hU hKU hQ hRecover hBrec hRecovery hTracePos hTraceRadius hTrace in
/-- The actual negative ordinary cutoff maps have whole-strip full-symbol
bounds and both genuine translated completed commutator bounds. One B
precedes ε and R. The local weight error and the cutoff derivative error
remain separate summands, with the original Q, C, T, δ and ±R shifts. -/
theorem exists_negative_originalOrdinary_cutoff_commutators
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BN : BreakingBoundaryTraces TN.toBreakingFrameFamily)
    (hδ : 0 ≤ δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      64 ≤ R ∧ ∀ hR : BN.start ≤ R,
      let W := TN.frames R (BN.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      let k := 64 * cutoffDerivativeBound / R
      let error := ε + (δ / (R / 4)^2) * B + k * B
      ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
        (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
          L z j = spatialCoefficientFirstJet TN.coefficients.principal
            TN.coefficients.zeroth (W.background z) 0 0 j) ∧
        fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
        (∀ᵐ z ∂ν, ∀ v : Fibre, L z (0, v, 0) = v) ∧
        ∃ A : StripFibreMap (shiftedStripPlanes C.planes R) W.planes,
        ∃ D : StripFibreMap W.planes (shiftedStripPlanes C.planes R),
          A.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) ∧
          D.toFun = (fun z ↦ negativeWeight R z.1 • N z) ∧
          (∀ z ∈ Floer.openStrip,
            ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
            ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
          ‖A.sourceMap 0 4‖ ≤ B ∧ ‖D.sourceMap 0 4‖ ≤ B ∧
          ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
          ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 R A‖ ≤ B ∧
          ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 R D‖ ≤ B ∧
          ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 R A‖ ≤ B ∧
          ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 R D‖ ≤ B ∧
          (∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
            A.toFun z (D.toFun z v) = negativeWeight R z.1 • v) ∧
          (∀ᵐ z ∂ν,
            ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField A.toFun z) -
                (A.toFun z).comp (stripDirectionalSymbol (sectionCoefficient C) (-δ)
                  (z + (R, 0)))‖ ≤ error ∧
            ‖(stripDirectionalSymbol (sectionCoefficient C) (-δ)
                  (z + (R, 0))).comp (stripFibreJetField D.toFun z) -
                (D.toFun z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤ error) ∧
          ‖(stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ)).comp
                (nativeFibrePatch (P := C.planes) (Q := W.planes) 4 R A) -
              (nativeFibreMerge (P := C.planes) (Q := W.planes) 4 R A).comp
                (stripJetOperator 0 C.planes 4
                  (stripDirectionalSymbol (sectionCoefficient C) (-δ)))‖ ≤ error ∧
          ‖(stripJetOperator 0 C.planes 4
                (stripDirectionalSymbol (sectionCoefficient C) (-δ))).comp
                (nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 R D) -
              (nativeFibreCut (P := C.planes) (Q := W.planes) 4 R D).comp
                (stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ error := by
  obtain ⟨Bmaps, hBmaps, hMaps⟩ := exists_negative_originalOrdinary_unweighted_patch_cuts
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    rTrace hTracePos hTraceRadius hTrace TN BN hRate hcol
  obtain ⟨Bsymbol, hBsymbol, hCoefficients⟩ :=
    exists_negative_originalOrdinary_halfStrip_completedCoefficients
      G φ axes u C ρ Q hρ hRecover Brec hBrec hRecovery TN hδ hH hRate hcol
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl
      TN.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
      ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
        Bambient * Real.exp (-(rate * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.1
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  let B := max 1 (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol))
  have hOuter : max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol) ≤ B :=
    le_max_right (1 : ℝ) (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol))
  have hMapsSource : Bmaps * (2 + cutoffDerivativeBound) ≤ B :=
    (le_max_left (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)).trans hOuter
  have hPair : max Bmaps Bsymbol ≤ B :=
    (le_max_right (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)).trans hOuter
  have hMapsBound : Bmaps ≤ B := (le_max_left Bmaps Bsymbol).trans hPair
  have hSymbolBound : Bsymbol ≤ B := (le_max_right Bmaps Bsymbol).trans hPair
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one
    (le_max_left (1 : ℝ) (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)))
  refine ⟨B, hBpos, ?_⟩
  intro ε hε
  filter_upwards [hMaps, hCoefficients ε hε, hAmbient',
    hexp.eventually (Iio_mem_nhds hρ), eventually_ge_atTop (64 : ℝ)]
    with R hMapsR hCoefficientsR hAmbientR hsmall hR64
  refine ⟨hR64, ?_⟩
  intro hR
  let W := TN.frames R (BN.start_le.trans hR)
  let e := negativeOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R e
  let M : Point → (Fibre →L[ℝ] Fibre) :=
    ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
  let N : Point → (Fibre →L[ℝ] Fibre) :=
    preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
  let O : Set Point := {z | z.1 < -R / 4}
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith only [hR64]
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hWeight : 0 ≤ δ / (R / 4)^2 := div_nonneg hδ (sq_nonneg _)
  have hLocalNonneg : 0 ≤ ε + (δ / (R / 4)^2) * B :=
    add_nonneg hε.le (mul_nonneg hWeight hBpos.le)
  have hError : 0 ≤ ε + (δ / (R / 4)^2) * B + k * B :=
    add_nonneg hLocalNonneg (mul_nonneg hk hBpos.le)
  have hO : IsOpen O := isOpen_Iio.preimage continuous_fst
  have hHalf (z : Point) (hz : z ∈ O) : z.1 ≤ -(R / 4) := by
    change z.1 < -R / 4 at hz
    linarith only [hz]
  obtain ⟨L, hL, hDerivative, hLds, hFrames, hCompare⟩ :=
    hCoefficientsR.2 (BN.start_le.trans hR)
  obtain ⟨A, D, hA, hD, hSize, hAs, hDs, hAt, hDt,
    hPatch, hSourceCut, hMerge, hCut, hPartition⟩ := hMapsR hR
  have he : e = fun z : Point ↦
      ι (stripMap (negativeBreakingPreglue coordinates w u R) z) -
        ι (stripMap u.map (z + (R, 0))) := by
    rfl
  have hSmall (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) : ‖e z‖ < ρ :=
    (hAmbientR z hz.2 (hHalf z hz.1)).trans_lt hsmall
  obtain ⟨hMclosed, hNclosed⟩ :=
    ordinaryCutoff_closedFrames_of_recovery G φ axes u C ρ U Q hKU hQ hRecover
      TN.coefficients W R e he O hSmall
  have hMvalue (z : Point) (hz : z ∈ O ∩ Floer.openStrip) : ‖M z‖ ≤ B := by
    obtain ⟨_, _, hMbound, _, _, _⟩ := hFrames z hz.2 (hHalf z hz.1)
    exact ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMbound).trans
      hSymbolBound
  have hNvalue (z : Point) (hz : z ∈ O ∩ Floer.openStrip) : ‖N z‖ ≤ B := by
    obtain ⟨_, _, _, hNbound, _, _⟩ := hFrames z hz.2 (hHalf z hz.1)
    exact ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNbound).trans
      hSymbolBound
  have hCompareO : ∀ᵐ z ∂ν, z ∈ O →
      ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField M z) -
          (M z).comp (stripDirectionalSymbol (sectionCoefficient C) (-δ)
            (z + (R, 0)))‖ ≤ ε + (δ / (R / 4)^2) * B ∧
      ‖(stripDirectionalSymbol (sectionCoefficient C) (-δ)
            (z + (R, 0))).comp (stripFibreJetField N z) -
          (N z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤
        ε + (δ / (R / 4)^2) * B := by
    filter_upwards [hCompare] with z hz hzO
    have hEnlarge : ε + (δ / (R / 4)^2) * Bsymbol ≤
        ε + (δ / (R / 4)^2) * B :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSymbolBound hWeight)
    exact ⟨((hz (hHalf z hzO)).1).trans hEnlarge,
      ((hz (hHalf z hzO)).2).trans hEnlarge⟩
  have hLlong : ∀ᵐ z ∂ν, ∀ v : Fibre,
      stripSmoothWeightSpliceSymbol L δ z (0, v, 0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae L δ, hLds] with z hs hl v
    rw [hs (0, v, 0), hl v]
    simp only [smul_zero, sub_zero]
  have hCshift := (measurePreserving_nativeStripShift R).quasiMeasurePreserving.tendsto_ae.eventually
    (ordinaryCutoff_canonical_longitudinal G φ axes u C)
  have hDirectional := (measurePreserving_nativeStripShift R).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae (sectionCoefficient C) (-δ))
  have hClong : ∀ᵐ z ∂ν, ∀ v : Fibre,
      stripDirectionalSymbol (sectionCoefficient C) (-δ) (z + (R, 0)) (0, v, 0) = v := by
    filter_upwards [hDirectional, hCshift] with z hs hc v
    rw [hs (0, v, 0), hc v]
    simp only [smul_zero, sub_zero]
  obtain ⟨hWeightSupp, _hComplementSupp, hGuardSupp, _hCentralSupp⟩ :=
    negative_strip_support_domains hR64
  obtain ⟨hWeightSmooth, _hComplementSmooth, hGuardSmooth, _hCentralSmooth⟩ :=
    contDiff_negative R
  have hGuardValue (s : ℝ) : |negativeOrdinaryGuard R s| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R s).2.2.1.1]
    exact (negative_mem_Icc R s).2.2.1.2
  have hWeightValue (s : ℝ) : |negativeWeight R s| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R s).1.1]
    exact (negative_mem_Icc R s).1.2
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64)
        cutoffDerivativeBound_nonneg) hRpos.le
  have hGuardDeriv (s : ℝ) : |deriv (negativeOrdinaryGuard R) s| ≤ k :=
    (abs_deriv_negative_le hRpos s).2.2.1
  have hWeightDeriv (s : ℝ) : |deriv (negativeWeight R) s| ≤ k :=
    ((abs_deriv_negative_le hRpos s).1).trans hSmallCut
  have hForwardSymbol := norm_longitudinalCutoff_symbol_defect A O hO M
    (negativeOrdinaryGuard R) hGuardSmooth hA hGuardSupp hMclosed
    (fun z ↦ stripSmoothWeightSpliceSymbol L δ z)
    (fun z ↦ stripDirectionalSymbol (sectionCoefficient C) (-δ) (z + (R, 0)))
    (ε := ε + (δ / (R / 4)^2) * B) (C := B) (k := k)
    hLocalNonneg hBpos.le hk hGuardValue hGuardDeriv hMvalue hLlong
    (hCompareO.mono (fun z hz hzO ↦ (hz hzO).1))
  have hReverseSymbol := norm_longitudinalCutoff_symbol_defect D O hO N
    (negativeWeight R) hWeightSmooth hD hWeightSupp hNclosed
    (fun z ↦ stripDirectionalSymbol (sectionCoefficient C) (-δ) (z + (R, 0)))
    (fun z ↦ stripSmoothWeightSpliceSymbol L δ z)
    (ε := ε + (δ / (R / 4)^2) * B) (C := B) (k := k)
    hLocalNonneg hBpos.le hk hWeightValue hWeightDeriv hNvalue hClong
    (hCompareO.mono (fun z hz hzO ↦ (hz hzO).2))
  have hForward := norm_nativeFibre_spliceCommutator_le 4 R A
    (stripSmoothWeightSpliceSymbol L δ)
    (stripDirectionalSymbol (sectionCoefficient C) (-δ)) hError hForwardSymbol
  have hReverse := norm_nativeFibre_cutCommutator_le 4 R D
    (stripSmoothWeightSpliceSymbol L δ)
    (stripDirectionalSymbol (sectionCoefficient C) (-δ)) hError hReverseSymbol
  refine ⟨L, hL, hDerivative, hLds, A, D, hA, hD, ?_,
    hAs.trans hMapsSource, hDs.trans hMapsSource, hAt.trans hMapsBound, hDt.trans hMapsBound,
    hPatch.trans hMapsSource, hSourceCut.trans hMapsSource,
    hMerge.trans hMapsBound, hCut.trans hMapsBound, hPartition, ?_, hForward, hReverse⟩
  · intro z hz
    obtain ⟨hAv, hAd, hDv, hDd⟩ := hSize z hz
    have hDerivativeBound : Bmaps + k * Bmaps ≤ B + k * B :=
      add_le_add hMapsBound (mul_le_mul_of_nonneg_left hMapsBound hk)
    exact ⟨hAv.trans hMapsBound, hAd.trans hDerivativeBound,
      hDv.trans hMapsBound, hDd.trans hDerivativeBound⟩
  · filter_upwards [hForwardSymbol, hReverseSymbol] with z hF hR
    exact ⟨hF, hR⟩

include hρ hU hKU hQ hRecover hBrec hRecovery hTracePos hTraceRadius hTrace in
/-- The actual positive ordinary cutoff maps have whole-strip full-symbol
bounds and both genuine translated completed commutator bounds. One B
precedes ε and R. The local weight error and the cutoff derivative error
remain separate summands, with the original Q, C, T, δ and ±R shifts. -/
theorem exists_positive_originalOrdinary_cutoff_commutators
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BP : BreakingBoundaryTraces TP.toBreakingFrameFamily)
    (hδ : 0 ≤ δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      64 ≤ R ∧ ∀ hR : BP.start ≤ R,
      let W := TP.frames R (BP.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      let k := 64 * cutoffDerivativeBound / R
      let error := ε + (δ / (R / 4)^2) * B + k * B
      ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
        (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
          L z j = spatialCoefficientFirstJet TP.coefficients.principal
            TP.coefficients.zeroth (W.background z) 0 0 j) ∧
        fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
        (∀ᵐ z ∂ν, ∀ v : Fibre, L z (0, v, 0) = v) ∧
        ∃ A : StripFibreMap (shiftedStripPlanes C.planes (-R)) W.planes,
        ∃ D : StripFibreMap W.planes (shiftedStripPlanes C.planes (-R)),
          A.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) ∧
          D.toFun = (fun z ↦ positiveWeight R z.1 • N z) ∧
          (∀ z ∈ Floer.openStrip,
            ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
            ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
          ‖A.sourceMap 0 4‖ ≤ B ∧ ‖D.sourceMap 0 4‖ ≤ B ∧
          ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
          ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 (-R) A‖ ≤ B ∧
          ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 (-R) D‖ ≤ B ∧
          ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 (-R) A‖ ≤ B ∧
          ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 (-R) D‖ ≤ B ∧
          (∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
            A.toFun z (D.toFun z v) = positiveWeight R z.1 • v) ∧
          (∀ᵐ z ∂ν,
            ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField A.toFun z) -
                (A.toFun z).comp (stripDirectionalSymbol (sectionCoefficient C) δ
                  (z + ((-R), 0)))‖ ≤ error ∧
            ‖(stripDirectionalSymbol (sectionCoefficient C) δ
                  (z + ((-R), 0))).comp (stripFibreJetField D.toFun z) -
                (D.toFun z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤ error) ∧
          ‖(stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ)).comp
                (nativeFibrePatch (P := C.planes) (Q := W.planes) 4 (-R) A) -
              (nativeFibreMerge (P := C.planes) (Q := W.planes) 4 (-R) A).comp
                (stripJetOperator 0 C.planes 4
                  (stripDirectionalSymbol (sectionCoefficient C) δ))‖ ≤ error ∧
          ‖(stripJetOperator 0 C.planes 4
                (stripDirectionalSymbol (sectionCoefficient C) δ)).comp
                (nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 (-R) D) -
              (nativeFibreCut (P := C.planes) (Q := W.planes) 4 (-R) D).comp
                (stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ error := by
  obtain ⟨Bmaps, hBmaps, hMaps⟩ := exists_positive_originalOrdinary_unweighted_patch_cuts
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    rTrace hTracePos hTraceRadius hTrace TP BP hRate hcol
  obtain ⟨Bsymbol, hBsymbol, hCoefficients⟩ :=
    exists_positive_originalOrdinary_halfStrip_completedCoefficients
      G φ axes u C ρ Q hρ hRecover Brec hBrec hRecovery TP hδ hH hRate hcol
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl
      TP.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
      ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
        Bambient * Real.exp (-(rate * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.1
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  let B := max 1 (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol))
  have hOuter : max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol) ≤ B :=
    le_max_right (1 : ℝ) (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol))
  have hMapsSource : Bmaps * (2 + cutoffDerivativeBound) ≤ B :=
    (le_max_left (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)).trans hOuter
  have hPair : max Bmaps Bsymbol ≤ B :=
    (le_max_right (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)).trans hOuter
  have hMapsBound : Bmaps ≤ B := (le_max_left Bmaps Bsymbol).trans hPair
  have hSymbolBound : Bsymbol ≤ B := (le_max_right Bmaps Bsymbol).trans hPair
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one
    (le_max_left (1 : ℝ) (max (Bmaps * (2 + cutoffDerivativeBound)) (max Bmaps Bsymbol)))
  refine ⟨B, hBpos, ?_⟩
  intro ε hε
  filter_upwards [hMaps, hCoefficients ε hε, hAmbient',
    hexp.eventually (Iio_mem_nhds hρ), eventually_ge_atTop (64 : ℝ)]
    with R hMapsR hCoefficientsR hAmbientR hsmall hR64
  refine ⟨hR64, ?_⟩
  intro hR
  let W := TP.frames R (BP.start_le.trans hR)
  let e := positiveOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R) e
  let M : Point → (Fibre →L[ℝ] Fibre) :=
    ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
  let N : Point → (Fibre →L[ℝ] Fibre) :=
    preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
  let O : Set Point := {z | R / 4 < z.1}
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith only [hR64]
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hWeight : 0 ≤ δ / (R / 4)^2 := div_nonneg hδ (sq_nonneg _)
  have hLocalNonneg : 0 ≤ ε + (δ / (R / 4)^2) * B :=
    add_nonneg hε.le (mul_nonneg hWeight hBpos.le)
  have hError : 0 ≤ ε + (δ / (R / 4)^2) * B + k * B :=
    add_nonneg hLocalNonneg (mul_nonneg hk hBpos.le)
  have hO : IsOpen O := isOpen_Ioi.preimage continuous_fst
  have hHalf (z : Point) (hz : z ∈ O) : R / 4 ≤ z.1 := by
    change R / 4 < z.1 at hz
    linarith only [hz]
  obtain ⟨L, hL, hDerivative, hLds, hFrames, hCompare⟩ :=
    hCoefficientsR.2 (BP.start_le.trans hR)
  obtain ⟨A, D, hA, hD, hSize, hAs, hDs, hAt, hDt,
    hPatch, hSourceCut, hMerge, hCut, hPartition⟩ := hMapsR hR
  have he : e = fun z : Point ↦
      ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
        ι (stripMap u.map (z + ((-R), 0))) := by
    funext z
    change ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
        ι (stripMap u.map (z - (R, 0))) = _
    simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hSmall (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) : ‖e z‖ < ρ :=
    (hAmbientR z hz.2 (hHalf z hz.1)).trans_lt hsmall
  obtain ⟨hMclosed, hNclosed⟩ :=
    ordinaryCutoff_closedFrames_of_recovery G φ axes u C ρ U Q hKU hQ hRecover
      TP.coefficients W (-R) e he O hSmall
  have hMvalue (z : Point) (hz : z ∈ O ∩ Floer.openStrip) : ‖M z‖ ≤ B := by
    obtain ⟨_, _, hMbound, _, _, _⟩ := hFrames z hz.2 (hHalf z hz.1)
    exact ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMbound).trans
      hSymbolBound
  have hNvalue (z : Point) (hz : z ∈ O ∩ Floer.openStrip) : ‖N z‖ ≤ B := by
    obtain ⟨_, _, _, hNbound, _, _⟩ := hFrames z hz.2 (hHalf z hz.1)
    exact ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNbound).trans
      hSymbolBound
  have hCompareO : ∀ᵐ z ∂ν, z ∈ O →
      ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField M z) -
          (M z).comp (stripDirectionalSymbol (sectionCoefficient C) δ
            (z + ((-R), 0)))‖ ≤ ε + (δ / (R / 4)^2) * B ∧
      ‖(stripDirectionalSymbol (sectionCoefficient C) δ
            (z + ((-R), 0))).comp (stripFibreJetField N z) -
          (N z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤
        ε + (δ / (R / 4)^2) * B := by
    filter_upwards [hCompare] with z hz hzO
    have hEnlarge : ε + (δ / (R / 4)^2) * Bsymbol ≤
        ε + (δ / (R / 4)^2) * B :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSymbolBound hWeight)
    exact ⟨((hz (hHalf z hzO)).1).trans hEnlarge,
      ((hz (hHalf z hzO)).2).trans hEnlarge⟩
  have hLlong : ∀ᵐ z ∂ν, ∀ v : Fibre,
      stripSmoothWeightSpliceSymbol L δ z (0, v, 0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae L δ, hLds] with z hs hl v
    rw [hs (0, v, 0), hl v]
    simp only [smul_zero, sub_zero]
  have hCshift := (measurePreserving_nativeStripShift (-R)).quasiMeasurePreserving.tendsto_ae.eventually
    (ordinaryCutoff_canonical_longitudinal G φ axes u C)
  have hDirectional := (measurePreserving_nativeStripShift (-R)).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae (sectionCoefficient C) δ)
  have hClong : ∀ᵐ z ∂ν, ∀ v : Fibre,
      stripDirectionalSymbol (sectionCoefficient C) δ (z + ((-R), 0)) (0, v, 0) = v := by
    filter_upwards [hDirectional, hCshift] with z hs hc v
    rw [hs (0, v, 0), hc v]
    simp only [smul_zero, sub_zero]
  obtain ⟨hWeightSupp, _hComplementSupp, hGuardSupp, _hCentralSupp⟩ :=
    positive_strip_support_domains hR64
  obtain ⟨hWeightSmooth, _hComplementSmooth, hGuardSmooth, _hCentralSmooth⟩ :=
    contDiff_positive R
  have hGuardValue (s : ℝ) : |positiveOrdinaryGuard R s| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R s).2.2.1.1]
    exact (positive_mem_Icc R s).2.2.1.2
  have hWeightValue (s : ℝ) : |positiveWeight R s| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R s).1.1]
    exact (positive_mem_Icc R s).1.2
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64)
        cutoffDerivativeBound_nonneg) hRpos.le
  have hGuardDeriv (s : ℝ) : |deriv (positiveOrdinaryGuard R) s| ≤ k :=
    (abs_deriv_positive_le hRpos s).2.2.1
  have hWeightDeriv (s : ℝ) : |deriv (positiveWeight R) s| ≤ k :=
    ((abs_deriv_positive_le hRpos s).1).trans hSmallCut
  have hForwardSymbol := norm_longitudinalCutoff_symbol_defect A O hO M
    (positiveOrdinaryGuard R) hGuardSmooth hA hGuardSupp hMclosed
    (fun z ↦ stripSmoothWeightSpliceSymbol L δ z)
    (fun z ↦ stripDirectionalSymbol (sectionCoefficient C) δ (z + ((-R), 0)))
    (ε := ε + (δ / (R / 4)^2) * B) (C := B) (k := k)
    hLocalNonneg hBpos.le hk hGuardValue hGuardDeriv hMvalue hLlong
    (hCompareO.mono (fun z hz hzO ↦ (hz hzO).1))
  have hReverseSymbol := norm_longitudinalCutoff_symbol_defect D O hO N
    (positiveWeight R) hWeightSmooth hD hWeightSupp hNclosed
    (fun z ↦ stripDirectionalSymbol (sectionCoefficient C) δ (z + ((-R), 0)))
    (fun z ↦ stripSmoothWeightSpliceSymbol L δ z)
    (ε := ε + (δ / (R / 4)^2) * B) (C := B) (k := k)
    hLocalNonneg hBpos.le hk hWeightValue hWeightDeriv hNvalue hClong
    (hCompareO.mono (fun z hz hzO ↦ (hz hzO).2))
  have hForward := norm_nativeFibre_spliceCommutator_le 4 (-R) A
    (stripSmoothWeightSpliceSymbol L δ)
    (stripDirectionalSymbol (sectionCoefficient C) δ) hError hForwardSymbol
  have hReverse := norm_nativeFibre_cutCommutator_le 4 (-R) D
    (stripSmoothWeightSpliceSymbol L δ)
    (stripDirectionalSymbol (sectionCoefficient C) δ) hError hReverseSymbol
  refine ⟨L, hL, hDerivative, hLds, A, D, hA, hD, ?_,
    hAs.trans hMapsSource, hDs.trans hMapsSource, hAt.trans hMapsBound, hDt.trans hMapsBound,
    hPatch.trans hMapsSource, hSourceCut.trans hMapsSource,
    hMerge.trans hMapsBound, hCut.trans hMapsBound, hPartition, ?_, hForward, hReverse⟩
  · intro z hz
    obtain ⟨hAv, hAd, hDv, hDd⟩ := hSize z hz
    have hDerivativeBound : Bmaps + k * Bmaps ≤ B + k * B :=
      add_le_add hMapsBound (mul_le_mul_of_nonneg_left hMapsBound hk)
    exact ⟨hAv.trans hMapsBound, hAd.trans hDerivativeBound,
      hDv.trans hMapsBound, hDd.trans hDerivativeBound⟩
  · filter_upwards [hForwardSymbol, hReverseSymbol] with z hF hR
    exact ⟨hF, hR⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
