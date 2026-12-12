module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHNormalizedAnalyticPacket
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFredholmOperatorInputs
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCompactPrincipalReadback
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRates
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedRawTracePlanesLagrangian
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenEndCancellation
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenCompactFace
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenSignedSpectrum

/-! Construct the analytic index input for one original nonnegative finite-neck
relative continuation state. Every coefficient, frozen end and trace is read
from the supplied physical tube and the same certified inverse-centre frame.
The native state derivative is retained through its literal weighted symbol.

This is the nonnegative finite-neck analytic reduction, including zero neck. It does not construct the
relative family, identify this chart with a separately selected native chart,
calibrate an absolute Maslov index, or handle negative neck parameters. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 ContinuationEndJets ContinuationRemovable
  JainFirst.Pairwise Pairwise.GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationSection
  ContinuationActualIndex ContinuationActualIndex.FiniteHReadoutTransport
  JainFirst.Native.StripAnalysis
open _root_.JainFirst.Unconditional.ContinuationData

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

local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local instance finiteHStateFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHStateFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHStateFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance finiteHStateFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance finiteHStateFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
local instance finiteHStateFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet

set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Derive the full normalized analytic packet for the literal derivative of
the original finite-H physical section. No coefficient convergence, frozen
cancellation, principal identification, trace projector, Fredholm, index, or
analytic-input record is assumed. The original tube, background, end spectra,
certified frame and positive weight are retained. The hypothesis `0 ≤ T` retains the zero-neck member through the
nonnegative physical-tail constructions. -/
theorem finiteH_stateIndex_of_originalGeometry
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
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀)
    (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes) (hMap : S.map 0 = u.map)
    (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)
    (normalize : Ambient → Target) {Oa : Set Ambient} (hOa : IsOpen Oa)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize Oa)
    (hiOa : MapsTo incl univ Oa) (hleft : LeftInverse normalize incl)
    (tag : HilbertParameters) (bg : Point →ᵇ FeatureJet) (U : Set FeatureJet)
    (hU : IsOpen U) (hBg : bg ∈ boundedCompositionDomain U)
    (lo hi : BraneData I Target)
    (hLo : ∀ d, (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordStart))) = lo)
    (hHi : ∀ d, (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordFinish))) = hi)
    (g : Bool → Chord A lo.support hi.support)
    (hChord : ∀ d t, u.map (face d,t) = (g d).val t)
    (gap : Bool → ℝ) (hWeight : ∀ d, AdmissibleWeight δ (gap d))
    (hSpectrum : ∀ d, EndSpectralRealization A lo hi (fun _ x ↦ x) (g d) (gap d)) :
    let D₀ := translatedData Kplus Kminus bplus bminus T c
    let f := clockedPhysicalFeature cClock τ (cobordismFixedBoundaryFeature incl v F.matrix)
    let χ := stripMap f
    let q := continuationPhysicalReadout W C.smoothReadout
    let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
    let H : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian (p.1.2,p.2)
    let G (p : FeatureJet × Fibre) := principal q (Prod.fst : Feature → Point) Ja (tag,p)
    let Z (p : FeatureJet × Fibre) := zeroth q (Prod.fst : Feature → Point) Ja H (tag,p)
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
    (∀ z ∈ Zcl, bg z = (χ z, fderivWithin ℝ χ Zcl z)) →
    U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q Oa →
    (∀ z ∈ Zcl, ∀ x ∈ ball (0 : Fibre) S.radius, q (χ z,x) = incl (S.tube (z,x))) →
    ∃ J : C(Square, AlmostComplexStructure Fibre),
      (∀ a, J a = (D₀.targetStructure (f a).1 (u.map a)).transport (E a).symm.toLinearEquiv) ∧
      ∃ (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
        (hZ : ContDiffOn ℝ ∞ Z (U ×ˢ ball (0 : Fibre) S.radius)),
        let Ψ := S.spatialSection bg U hU G Z hG hZ
        ∃ M₀ : Lp (RawJet →L[ℝ] Fibre) ∞ ν,
          ContDiffOn ℝ ∞ Ψ S.region ∧
          HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
          fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M₀ ∧
          Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain
            (hω.symplecticFormAt (v (mid,mid))) (J (mid,mid)) (fderiv ℝ Ψ 0)) ∧
          (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
            Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D₀ (S.map b) z)) := by
  intro D₀ f χ q Ja H G Z Q gain E hBgJet hDomain hRead
  have hStationary (d : Bool) (t : ChordInterval) :
      u.map (face d,t) = u.map (face d,chordStart) := by
    have ht := (hSpectrum d).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at ht
    exact (hChord d t).trans (ht.trans (hChord d chordStart).symm)
  have hIn (t : ChordInterval) : input t = input chordStart :=
    (u.atInput t).symm.trans ((hStationary true t).trans (u.atInput chordStart))
  have hOut (t : ChordInterval) : output t = output chordStart :=
    (u.atOutput t).symm.trans ((hStationary false t).trans (u.atOutput chordStart))
  have hRotFields : MovingFrameRotationData v F := hRot
  obtain ⟨T₀,T₁,Td,hT₀,hT₁,hTd,hMat⟩ := hRotFields
  obtain ⟨rPos,rNeg,_hPos,_hNeg,_hδPos,_hδNeg,_hJetsPos,_hJetsNeg,hχ,hProfiles⟩ :=
    finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative W forward hT cClock hc τ hτ u
      hJets hIn hOut v hvRead F T₀ T₁ Td hT₀ hT₁ hTd hMat
  obtain ⟨J,hCompatible,hPhysical,hSmooth,hPrincipal⟩ :=
    finiteH_fixedCompactPrincipal_readback W forward T cClock τ hτ D₀ hω u v hvRead F hRot C
      normalize hOa hN hiOa hleft tag hχ
  let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
  have hClock (z : Point) (_hz : z ∈ Zcl) :
      (χ z).1 = (continuationBoundedLength (T+1) z.1,z.2) := by
    change (cClock (stripParameter z.1), (chordParameter z.2 : ℝ)) = _
    rw [hc, show (chordParameter z.2 : ℝ) = z.2 from
      congrArg Subtype.val (projIcc_of_mem zero_le_one _hz)]
  obtain ⟨hG,hZ,M₀,hΨ,hDerivative,hDerivativeEq,hSymbol,hPotential,_hBound,hResidual⟩ :=
    finiteH_fixedCartesian_sameIndexData Kplus Kminus bplus bminus hT c u S hMap hω incl
      normalize hOa hN hiOa hleft q (contDiff_continuationPhysicalReadout W C.readout_smooth)
      (Prod.fst : Feature → Point) contDiff_fst χ hχ hClock hRead tag bg U hU hBgJet hBg Jp
      hDomain hPrincipal
  let N (z : Point) := nativeContinuationJetCoefficientPair q (Prod.fst : Feature → Point) Ja H
    (tag,(χ z,fderivWithin ℝ χ Zcl z),(0 : Fibre))
  let MEnd (d : Bool) := finiteH_frozenZeroCoefficientPair q Ja H tag forward d T v F
  obtain ⟨rXP,rXN,rCP,rCN,hXP,hXN,hCP,hCN,X,XE,hXs,hP,hQ,hXi,hXEi,
      hδ,hr,hδr,hXRate,hCoefficientRate⟩ :=
    finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative W forward hT cClock hc τ hτ hω u
      (hWeight false).1.le hJets hIn hOut v hvRead F j₀ j₁ hv₀ hv₁ C S hPlanes
      normalize hOa hN tag bg U hBg Jp T₀ T₁ Td hT₀ hT₁ hTd hMat hBgJet hDomain hPrincipal
  let r := min (min rXP rXN) (min rCP rCN)
  obtain ⟨hRawLag,hRawEndLag⟩ :=
    finiteH_fixedRawTracePlanes_lagrangian v F hRot hω j₀ j₁ hj₀ hj₁ hv₀ hv₁
  have hLag : ∀ b s, (hω.symplecticFormAt (v (mid,mid))).IsLagrangian (planes b s) := by
    rw [hPlanes]
    exact hRawLag
  have hMatFace (d : Bool) (t : ChordInterval) : F.matrix (face d,t) = F.matrix (face d,mid) :=
    (hProfiles d).1.1 t
  have hFrozenSmooth (d : Bool) : ContDiffOn ℝ ∞
      (finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd) Zcl := (hProfiles d).2.1
  have hCancel := finiteH_frozenNativePair_cancels W forward Kplus Kminus bplus bminus hT c
    hZero u hIn hOut hω cClock hc τ hτ v hvRead F hRot C normalize hOa hN hiOa tag
    hMatFace hFrozenSmooth
  have hEndPoint (d : Bool) : (if d then input else output) chordStart =
      u.map (face d,chordStart) := by
    cases d
    · exact (u.atOutput chordStart).symm
    · exact (u.atInput chordStart).symm
  have hCancellation : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Fibre,
      (MEnd d t).1 (deriv (fun t ↦ continuationIndexFibreShear (D := D) (t * gain d)) t x) +
      (MEnd d t).2 (continuationIndexFibreShear (t * gain d) x) = 0 := by
    intro d t ht x
    have hh := hCancel d t ht x
    dsimp only at hh
    rw [hEndPoint d] at hh
    exact hh
  let Jspec (d : Bool) (t : ℝ) : AlmostComplexStructure Fibre :=
    ((ContinuationData.ofStripData A).targetStructure (0,t) (u.map (face d,chordStart))).transport
      (E (face d,chordStart)).symm.toLinearEquiv
  have hFace : ∀ d t, t ∈ Icc (0 : ℝ) 1 →
      (J (face d,chordParameter t)).transport
        (continuationIndexFibreShearEquiv ((chordParameter t : ℝ) * gain d)).symm.toLinearEquiv =
          Jspec d t :=
    finiteH_frozenCompactFace_normalized_eq_stationary W forward T cClock τ hτ u.map v hvRead F
      hRot hStationary A D₀ (translatedData_sameComplexStructure Kplus Kminus bplus bminus T c)
      J hPhysical
  obtain ⟨hSpectrumSmooth,_hδ,hGap,hTests⟩ :=
    finiteH_frozenNormalizedEnds_signedTests W forward T τ hτ u.map v hvRead F hRot
      j₀ j₁ hv₀ hv₁ lo hi hLo hHi A g hChord gap hWeight hSpectrum
  let a : FiniteHNormalizedAnalyticInput hω (v (mid,mid)) δ planes Q gain J (J (mid,mid))
      (fun z ↦ (N z).2) M₀ := {
    compatible := hCompatible
    compatible_base := hCompatible (mid,mid)
    principal_smooth := hSmooth
    raw_lag := hLag
    raw_end_lag := hRawEndLag
    r := r
    r_pos := hr
    weight_lt := hδr
    X := X
    XE := XE
    X_smooth := hXs
    X_range := hP
    XE_range := hQ
    X_idem := hXi
    XE_idem := hXEi
    X_rate := hXRate
    potential_cont := hPotential
    JEnd := fun d t ↦ (MEnd d t).1
    VEnd := fun d t ↦ (MEnd d t).2
    frozen_cancellation := hCancellation
    coefficient_rate := fun d ↦ (hCoefficientRate d).2
    Jspec := Jspec
    face_eq := hFace
    spectrum_smooth := hSpectrumSmooth
    gap := gap
    weight_nonneg := hδ
    weight_lt_gap := hGap
    spectrum := hTests
    symbol_ae := hSymbol }
  have hPacket := finiteH_normalizedAnalyticPacket_of_sameState a
  refine ⟨J,hPhysical,hG,hZ,M₀,hΨ,hDerivative,hDerivativeEq,?_,hResidual⟩
  rwa [hDerivativeEq]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_stateIndex_of_originalGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_stateIndex_of_originalGeometry

end JainFirst.Unconditional.ContinuationActualIndexAttachment
