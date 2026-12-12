module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHStateIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeFrame
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHDualReadoutRadius
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents

/-! Construct a finite-H local physical chart and prove its actual state
index reduction. The original full map, fixed nonnegative neck, selected data
and positive weight remain unchanged. The frame, coefficient radius and
weighted chart are chosen together once. This local chart construction does
not assert equality with a separately selected native chart. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open _root_.JainFirst.Unconditional.ContinuationData
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 ContinuationEndJets ContinuationRemovable
  JainFirst.Pairwise Pairwise.GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationSection
  ContinuationActualIndex ContinuationActualIndex.FiniteHReadoutTransport
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "RawJet" => Fibre × Fibre × Fibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Zcl" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Construct the physical state chart from the original end jets and
spectral data, rather than assuming any frame, tube, bounded background,
coefficient domain or derivative-index certificate. The exact physical map,
complete endpoints and both original analytic boundaries are retained. The
larger-clock readout is constructed on the same initially chosen radius and
survives together with the actual frozen derivative and normalized packet. -/
theorem exists_finiteH_localStateChart_withJointReadout_of_originalEnds
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {A : StripData ωE} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus T c)
      lower upper input output)
    {δ : ℝ} (hJets : ContinuationStripFullEndJets u δ)
    (hω : (ωE).IsNondegenerate)
    (cClock : C(ChordInterval, ℝ))
    (hc : ∀ s, cClock (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square, ℝ))
    (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Zcl)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (Kgeom : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀Support : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile Kgeom)
    (hLower : ∀ a, lower a = cobordismFixedBoundaryLower (profile W forward T a) Kgeom)
    (hUpper : ∀ a, upper a = range j₁)
    (lo hi : BraneData I Target)
    (hLo : ∀ d, (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordStart))) = lo)
    (hHi : ∀ d, (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordFinish))) = hi)
    (g : Bool → Chord A lo.support hi.support)
    (hChord : ∀ d t, u.map (face d,t) = (g d).val t)
    (gap : Bool → ℝ) (hWeight : ∀ d, AdmissibleWeight δ (gap d))
    (hSpectrum : ∀ d, EndSpectralRealization A lo hi (fun _ x ↦ x) (g d) (gap d)) :
    ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
      MovingFrameRotationData v F ∧
      ∃ (hv₀ : ∀ a, v (a,chordStart) ∈ range j₀)
        (hv₁ : ∀ a, v (a,chordFinish) ∈ range j₁)
        (Raw : SpatialStripTube I (M := Target) δ
          (cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)),
        let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁
        let S := Raw.postcomposeContinuationGauge (finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ)
        let D₀ := translatedData Kplus Kminus bplus bminus T c
        let Q (d b : Bool) : Submodule ℝ Fibre := if b = true then
          (mfderiv I₁ I j₁ (hv₁ (face d)).choose).range.comap
            (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
          else (mfderiv I₀ I j₀ (hv₀ (face d)).choose).range.comap
            (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
        let gain (d : Bool) := compactClock forward T (face d) *
          selectedPlanarProfileDerivative W
            (planarGaugeMotion W (-compactClock forward T (face d))
              (u.map (face d,chordStart))).1.1
        let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
          ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
            (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
        ∃ (Ψ : StripW1p δ planes 4 → StripLp (E := Fibre) 4)
          (J : C(Square, AlmostComplexStructure Fibre))
          (M₀ : Lp (RawJet →L[ℝ] Fibre) ∞ ν),
          S.map 0 = u.map ∧
          (∀ b t, S.map b (chordStart,t) = output t ∧ S.map b (chordFinish,t) = input t) ∧
          (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ lower (stripParameter s) ∧
            S.map b (stripParameter s,chordFinish) ∈ upper (stripParameter s)) ∧
          (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
            ((Raw.tube_frame w 0 h0).symm a : Fibre) =
              (F.frame (stripParameter w.1,chordParameter w.2) a : Fibre)) ∧
          (∀ b ∈ S.core, ∀ z w, S.frame b (z,0) w ∈ planes false z ↔
            ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
              (planarGaugeDiffeomorph (D := D) W (τ (stripParameter z,chordStart)))).TangentAt
                (stripMap (S.map b) (z,0)) w) ∧
          (∀ b ∈ S.core, ∀ z w, S.frame b (z,1) w ∈ planes true z ↔
            ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
              (planarGaugeDiffeomorph (D := D) W (τ (stripParameter z,chordFinish)))).TangentAt
                (stripMap (S.map b) (z,1)) w) ∧
          ContDiffOn ℝ ∞ Ψ S.region ∧
          HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
          fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M₀ ∧
          (∀ a, J a = (D₀.targetStructure (cClock a.1,(a.2 : ℝ)) (u.map a)).transport
            (E a).symm.toLinearEquiv) ∧
          Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain
            (hω.symplecticFormAt (v (mid,mid))) (J (mid,mid)) (fderiv ℝ Ψ 0)) ∧
          (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
            Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D₀ (S.map b) z)) ∧
          Nonempty (FiniteHJointPhysicalReadout S T) := by
  obtain ⟨hClockBudget,hMapBudget,F,hFrameBudget,T₀,T₁,Td,hT₀,hT₁,hTd,hMatrix⟩ :=
    exists_finiteH_inverseCenter_certifiedFramePackage_nonnegative W forward hT u hJets v hvRead
  have hRot : MovingFrameRotationData v F := ⟨T₀,T₁,Td,hT₀,hT₁,hTd,hMatrix⟩
  obtain ⟨Br,hBr,hrB⟩ := hClockBudget
  obtain ⟨Bv,hBv,hvB⟩ := hMapBudget
  obtain ⟨BF,hBF,hFB⟩ := hFrameBudget
  obtain ⟨hv₀,hv₁,C,Oa,normalize,bg,U,r,Raw,hOa,hN,hiOa,hleft,hU,_hr,_hrC,
      _hCompact,_hRadius,hFrame,_hχ,_hq,_hClock,hBgJet,hBg,hDomain,hRead,hMap,hEnds,hSides,hJoint⟩ :=
    exists_finiteH_sameCompactDualReadoutRadius_nonnegative W forward hT j₀ j₁ Kgeom hj₀Support
      u hLower hUpper v hvRead F (hWeight false).1.le cClock hc τ hτ
      hBr hBv hBF hrB hvB hFB
  let S := Raw.postcomposeContinuationGauge (finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ)
  have hRawRadius : Raw.radius ≤ C.radius := by
    change S.radius ≤ C.radius
    exact _hRadius.trans_le _hrC
  have hTraces := cobordismFixedBoundary_movingWeightedTube_sideTangents F C hv₀ hv₁
    (hWeight false).1.le Raw _hCompact hRawRadius
    (finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ)
  obtain ⟨J,hPhysical,hG,hZ,M₀,hSmooth,hDerivative,hDerivativeEq,hPacket,hResidual⟩ :=
    finiteH_stateIndex_of_originalGeometry W forward Kplus Kminus bplus bminus hT c hZero
      u hJets hω cClock hc τ hτ v hvRead F hRot j₀ j₁ hj₀ hj₁ hv₀ hv₁ C S hMap rfl
      normalize hOa hN hiOa hleft 0 bg U hU hBg lo hi hLo hHi g hChord gap hWeight hSpectrum
      hBgJet hDomain hRead
  exact ⟨F,hRot,hv₀,hv₁,Raw,_,J,M₀,hMap,hEnds,hSides,hFrame,hTraces.1,hTraces.2,
    hSmooth,hDerivative,hDerivativeEq,hPhysical,hPacket,hResidual,hJoint⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_localStateChart_withJointReadout_of_originalEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_localStateChart_withJointReadout_of_originalEnds

end JainFirst.Unconditional.ContinuationActualIndexAttachment
