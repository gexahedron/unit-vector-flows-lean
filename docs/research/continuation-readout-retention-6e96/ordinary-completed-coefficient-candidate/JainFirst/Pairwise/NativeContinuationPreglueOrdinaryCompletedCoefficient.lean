module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol
public import JainFirst.Pairwise.NativeFramedSectionCentreCoefficient
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight

/-!
# The actual completed coefficients on the full ordinary half-strips

UNCOMPILED RESEARCH CANDIDATE.

The fixed ordinary coefficient is the original sectionCoefficient C. Each
original preglue has its actual bounded centre coefficient. The full
moving-frame defects retain the original smooth weight and signed directional
model, with the additional error bounded by delta/(R/4)^2 times the same
uniform frame bound. No bounded coefficient or vanishing residual is a premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block
  (stripFibreJetField norm_stripFibreJetField_le stripWeightLogDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Both weight corrections act on the value slot of the same full
moving-frame jet. The reverse direction swaps both coefficients and
slopes; it retains all derivatives of the reverse frame. -/
private theorem ordinaryCompleted_weightedDefects_le
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M N : (ℝ × ℝ) → (Y →L[ℝ] Y)) (z : ℝ × ℝ)
    (A D : (Y × Y × Y) →L[ℝ] Y) {δ R B ε b : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R)
    (hDistance : R / 4 ≤ |z.1|)
    (hSlope : b = if 0 ≤ z.1 then δ else -δ)
    (hForward : ‖A.comp (stripFibreJetField M z) - (M z).comp D‖ ≤ ε)
    (hReverse : ‖D.comp (stripFibreJetField N z) - (N z).comp A‖ ≤ ε)
    (hM : ‖M z‖ ≤ B) (hN : ‖N z‖ ≤ B) :
    ‖(A - stripWeightLogDerivative δ z.1 • ContinuousLinearMap.fst ℝ Y (Y × Y)).comp
          (stripFibreJetField M z) -
        (M z).comp (D - b • ContinuousLinearMap.fst ℝ Y (Y × Y))‖ ≤
      ε + (δ / (R / 4)^2) * B ∧
    ‖(D - b • ContinuousLinearMap.fst ℝ Y (Y × Y)).comp
          (stripFibreJetField N z) -
        (N z).comp (A - stripWeightLogDerivative δ z.1 •
          ContinuousLinearMap.fst ℝ Y (Y × Y))‖ ≤
      ε + (δ / (R / 4)^2) * B := by
  have hQuarter : 0 < R / 4 := by positivity
  have hz0 : z.1 ≠ 0 := abs_pos.mp (hQuarter.trans_le hDistance)
  have hWeight : |b - stripWeightLogDerivative δ z.1| ≤ δ / (R / 4)^2 := by
    rw [hSlope, abs_sub_comm]
    apply (abs_stripWeightLogDerivative_sub_directional_le hδ hz0).trans
    gcongr
  have hWeightReverse : |stripWeightLogDerivative δ z.1 - b| ≤ δ / (R / 4)^2 := by
    rw [abs_sub_comm]
    exact hWeight
  have hCoefficient : 0 ≤ δ / (R / 4)^2 := div_nonneg hδ (sq_nonneg _)
  constructor
  · apply (norm_variableFrame_weighted_defect_le M z A D
      (stripWeightLogDerivative δ z.1) b).trans
    exact add_le_add hForward
      ((mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hM hCoefficient))
  · apply (norm_variableFrame_weighted_defect_le N z D A
      b (stripWeightLogDerivative δ z.1)).trans
    exact add_le_add hReverse
      ((mul_le_mul_of_nonneg_right hWeightReverse (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hN hCoefficient))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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

variable
  {P : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Floer.Strip P i o) {δ : ℝ}
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ)
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ)
  (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
    ‖sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
      ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
        ((MixedStageCompatibleCoreMap.ofStrip G u).map q)) ∈
      ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes
          (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
        sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
          ((MixedStageCompatibleCoreMap.ofStrip G u).map q))) = y)
  (Brec : ℝ) (hBrec : 0 < Brec)
  (hRecovery : ∀ (shift : ℝ) (e : (ℝ × ℝ) → (Dart E → Vec3)) (z : ℝ × ℝ),
    z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffAt ℝ ∞ ξ z ∧
      ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brec * (‖e z‖ + ‖fderiv ℝ e z‖))


local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Floer.ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local instance ordinaryCompletedCoefficientJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

include hρ hRecover hBrec hRecovery in
/-- The actual negative framed preglue has a bounded full centre coefficient
whose operator is its original derivative at zero. On the complete ordinary
half-strip the original smooth-weight symbol and the translated canonical
ordinary directional symbol have both full moving-frame defects bounded by
ε + δ/(R/4)^2 * B. The same B precedes ε and R, and the original recovery,
ordinary chart, preglue family, planes, radii and geometric weight are retained. -/
theorem exists_negative_originalOrdinary_halfStrip_completedCoefficients
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hδ : 0 ≤ δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      4 ≤ R ∧ ∀ hR : TN.start ≤ R,
      let W := TN.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
        (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
          L z j = spatialCoefficientFirstJet TN.coefficients.principal
            TN.coefficients.zeroth (W.background z) 0 0 j) ∧
        fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
        (∀ᵐ z ∂ν, ∀ v : Fibre, L z (0, v, 0) = v) ∧
        (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
          ‖stripFibreJetField M z‖ ≤ B ∧ ‖stripFibreJetField N z‖ ≤ B) ∧
        (∀ᵐ z ∂ν, z.1 ≤ -(R / 4) →
          ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField M z) -
              (M z).comp (stripDirectionalSymbol (sectionCoefficient C) (-δ)
                (z + (R, 0)))‖ ≤ ε + (δ / (R / 4)^2) * B ∧
          ‖(stripDirectionalSymbol (sectionCoefficient C) (-δ)
                (z + (R, 0))).comp (stripFibreJetField N z) -
              (N z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤
            ε + (δ / (R / 4)^2) * B) := by
  obtain ⟨B, hB, hSymbol⟩ :=
    exists_negative_originalOrdinary_halfStrip_symbol_small G φ axes u C ρ Q
      hρ hRecover Brec hBrec hRecovery TN hH hRate hcol
  refine ⟨B, hB, ?_⟩
  intro ε hε
  filter_upwards [hSymbol ε hε, eventually_ge_atTop (4 : ℝ)] with R hSymbolR hR4
  refine ⟨hR4, ?_⟩
  intro hR
  let W := TN.frames R hR
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
    (negativeOrdinaryAmbientDifference coordinates w u ι R)
  let M : Point → (Fibre →L[ℝ] Fibre) :=
    ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
  let N : Point → (Fibre →L[ℝ] Fibre) :=
    preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
  obtain ⟨L, hL, hD, hDs⟩ := W.exists_centreCoefficient
  refine ⟨L, hL, hD, hDs, ?_, ?_⟩
  · intro z hz hSide
    obtain ⟨hM, hN, hMbound, hNbound, hJetM, hJetN, _⟩ := hSymbolR hR z hz hSide
    exact ⟨hM, hN, hMbound, hNbound, hJetM, hJetN⟩
  · have hCenter := (measurePreserving_nativeStripShift R).quasiMeasurePreserving.tendsto_ae.eventually
      (ordinaryFiniteFirstJet_center_ae G φ axes u C)
    have hDirectional := (measurePreserving_nativeStripShift R).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae (sectionCoefficient C) (-δ))
    filter_upwards [hL, hCenter, stripSmoothWeightSpliceSymbol_ae L δ,
      hDirectional, Floer.openStrip_ae] with z hLz hCz hSmooth hDir hz
    intro hSide
    obtain ⟨_, _, hMbound, hNbound, _, _, hRaw⟩ := hSymbolR hR z hz hSide
    have hMvalue : ‖M z‖ ≤ B :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMbound
    have hNvalue : ‖N z‖ ≤ B :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNbound
    have hForward : ‖(L z).comp (stripFibreJetField M z) -
        (M z).comp (sectionCoefficient C (z + (R, 0)))‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro j
      change ‖L z (stripFibreJetField M z j) -
        M z (sectionCoefficient C (z + (R, 0)) j)‖ ≤ ε * ‖j‖
      rw [hLz (stripFibreJetField M z j), ← hCz j]
      exact (hRaw j).1
    have hReverse : ‖(sectionCoefficient C (z + (R, 0))).comp
        (stripFibreJetField N z) - (N z).comp (L z)‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro j
      change ‖sectionCoefficient C (z + (R, 0)) (stripFibreJetField N z j) -
        N z (L z j)‖ ≤ ε * ‖j‖
      rw [← hCz (stripFibreJetField N z j), hLz j]
      exact (hRaw j).2
    have hSmoothEq : stripSmoothWeightSpliceSymbol L δ z =
        L z - stripWeightLogDerivative δ z.1 •
          ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre) := by
      apply ContinuousLinearMap.ext
      intro j
      exact hSmooth j
    have hDirectionalEq : stripDirectionalSymbol (sectionCoefficient C) (-δ)
        (z + (R, 0)) = sectionCoefficient C (z + (R, 0)) -
          (-δ) • ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre) := by
      apply ContinuousLinearMap.ext
      intro j
      exact hDir j
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hR4
    have hQuarter : 0 < R / 4 := by positivity
    have hzNegative : z.1 < 0 := by linarith
    have hDistance : R / 4 ≤ |z.1| := by
      rw [abs_of_neg hzNegative]
      linarith
    have hSlope : -δ = if 0 ≤ z.1 then δ else -δ := by
      rw [if_neg (not_le_of_gt hzNegative)]
    rw [hSmoothEq, hDirectionalEq]
    exact ordinaryCompleted_weightedDefects_le M N z (L z)
      (sectionCoefficient C (z + (R, 0))) hδ hRpos hDistance hSlope
      hForward hReverse hMvalue hNvalue

include hρ hRecover hBrec hRecovery in
/-- The actual positive framed preglue has a bounded full centre coefficient
whose operator is its original derivative at zero. On the complete ordinary
half-strip the original smooth-weight symbol and the translated canonical
ordinary directional symbol have both full moving-frame defects bounded by
ε + δ/(R/4)^2 * B. The same B precedes ε and R, and the original recovery,
ordinary chart, preglue family, planes, radii and geometric weight are retained. -/
theorem exists_positive_originalOrdinary_halfStrip_completedCoefficients
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hδ : 0 ≤ δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      4 ≤ R ∧ ∀ hR : TP.start ≤ R,
      let W := TP.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
        (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
          L z j = spatialCoefficientFirstJet TP.coefficients.principal
            TP.coefficients.zeroth (W.background z) 0 0 j) ∧
        fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
        (∀ᵐ z ∂ν, ∀ v : Fibre, L z (0, v, 0) = v) ∧
        (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
          ‖stripFibreJetField M z‖ ≤ B ∧ ‖stripFibreJetField N z‖ ≤ B) ∧
        (∀ᵐ z ∂ν, R / 4 ≤ z.1 →
          ‖(stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField M z) -
              (M z).comp (stripDirectionalSymbol (sectionCoefficient C) δ
                (z + ((-R), 0)))‖ ≤ ε + (δ / (R / 4)^2) * B ∧
          ‖(stripDirectionalSymbol (sectionCoefficient C) δ
                (z + ((-R), 0))).comp (stripFibreJetField N z) -
              (N z).comp (stripSmoothWeightSpliceSymbol L δ z)‖ ≤
            ε + (δ / (R / 4)^2) * B) := by
  obtain ⟨B, hB, hSymbol⟩ :=
    exists_positive_originalOrdinary_halfStrip_symbol_small G φ axes u C ρ Q
      hρ hRecover Brec hBrec hRecovery TP hH hRate hcol
  refine ⟨B, hB, ?_⟩
  intro ε hε
  filter_upwards [hSymbol ε hε, eventually_ge_atTop (4 : ℝ)] with R hSymbolR hR4
  refine ⟨hR4, ?_⟩
  intro hR
  let W := TP.frames R hR
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u ι R)
  let M : Point → (Fibre →L[ℝ] Fibre) :=
    ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
  let N : Point → (Fibre →L[ℝ] Fibre) :=
    preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
  obtain ⟨L, hL, hD, hDs⟩ := W.exists_centreCoefficient
  refine ⟨L, hL, hD, hDs, ?_, ?_⟩
  · intro z hz hSide
    obtain ⟨hM, hN, hMbound, hNbound, hJetM, hJetN, _⟩ := hSymbolR hR z hz hSide
    exact ⟨hM, hN, hMbound, hNbound, hJetM, hJetN⟩
  · have hCenter := (measurePreserving_nativeStripShift (-R)).quasiMeasurePreserving.tendsto_ae.eventually
      (ordinaryFiniteFirstJet_center_ae G φ axes u C)
    have hDirectional := (measurePreserving_nativeStripShift (-R)).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae (sectionCoefficient C) δ)
    filter_upwards [hL, hCenter, stripSmoothWeightSpliceSymbol_ae L δ,
      hDirectional, Floer.openStrip_ae] with z hLz hCz hSmooth hDir hz
    intro hSide
    obtain ⟨_, _, hMbound, hNbound, _, _, hRaw⟩ := hSymbolR hR z hz hSide
    have hMvalue : ‖M z‖ ≤ B :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMbound
    have hNvalue : ‖N z‖ ≤ B :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNbound
    have hForward : ‖(L z).comp (stripFibreJetField M z) -
        (M z).comp (sectionCoefficient C (z + ((-R), 0)))‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro j
      change ‖L z (stripFibreJetField M z j) -
        M z (sectionCoefficient C (z + ((-R), 0)) j)‖ ≤ ε * ‖j‖
      rw [hLz (stripFibreJetField M z j), ← hCz j]
      exact (hRaw j).1
    have hReverse : ‖(sectionCoefficient C (z + ((-R), 0))).comp
        (stripFibreJetField N z) - (N z).comp (L z)‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro j
      change ‖sectionCoefficient C (z + ((-R), 0)) (stripFibreJetField N z j) -
        N z (L z j)‖ ≤ ε * ‖j‖
      rw [← hCz (stripFibreJetField N z j), hLz j]
      exact (hRaw j).2
    have hSmoothEq : stripSmoothWeightSpliceSymbol L δ z =
        L z - stripWeightLogDerivative δ z.1 •
          ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre) := by
      apply ContinuousLinearMap.ext
      intro j
      exact hSmooth j
    have hDirectionalEq : stripDirectionalSymbol (sectionCoefficient C) δ
        (z + ((-R), 0)) = sectionCoefficient C (z + ((-R), 0)) -
          δ • ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre) := by
      apply ContinuousLinearMap.ext
      intro j
      exact hDir j
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hR4
    have hQuarter : 0 < R / 4 := by positivity
    have hzPositive : 0 < z.1 := hQuarter.trans_le hSide
    have hDistance : R / 4 ≤ |z.1| := by
      rwa [abs_of_pos hzPositive]
    have hSlope : δ = if 0 ≤ z.1 then δ else -δ := by
      rw [if_pos hzPositive.le]
    rw [hSmoothEq, hDirectionalEq]
    exact ordinaryCompleted_weightedDefects_le M N z (L z)
      (sectionCoefficient C (z + ((-R), 0))) hδ hRpos hDistance hSlope
      hForward hReverse hMvalue hNvalue

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
