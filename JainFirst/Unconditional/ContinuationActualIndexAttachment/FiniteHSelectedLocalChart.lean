module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHLocalChart
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeEndPackage
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenNormalizedTrace

/-! Construct a finite-H local physical chart directly from the original
selected packet. The compact clock, inverse centre, certified frame, tube,
coefficient radius, endpoint jets and spectral tests are all produced here.
The original datum, two selected families, both parameters, fixed nonnegative
neck, full chord paths and weight are retained. The result concerns this
constructed chart; it does not identify a separately preselected chart. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Pairwise.NativeRelativeContinuationMoving

/-- The compact absolute taper of the original finite-H boundary clock. -/
def finiteHTaperedClock (forward : Bool) (T : ℝ) :
    C(ChordInterval × ChordInterval, ℝ) :=
  ⟨fun a ↦ (1 - (a.2 : ℝ)) * compactClock forward T a.1,
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_compactClock forward T).comp continuous_fst)⟩

@[simp] theorem finiteHTaperedClock_apply (forward : Bool) (T : ℝ)
    (a : ChordInterval × ChordInterval) :
    finiteHTaperedClock forward T a =
      (1 - (a.2 : ℝ)) * compactClock forward T a.1 := rfl

end JainFirst.Unconditional.ContinuationActualIndexAttachment

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph GraphCoefficients.NativeVertexSupport NativeCylindricalCommonWeightPicker
  NativeRelativeContinuationMoving NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {Ggraph : Graph V E} {φ : ∀ v, Fin 3 ≃ Ggraph.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uheight : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RemainingDart edge → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RemainingDart edge → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "RawJet" => Fibre × Fibre × Fibre
local notation "Zcl" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm (RemainingDart edge)))

set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finiteHSelectedLocalTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHSelectedLocalTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Qfamily : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes Uheight}
  (hQ : EndMembers Ggraph φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes Uheight Qfamily)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b

/-- The original selected packet and the given finite-H solution suffice
to construct a physical weighted state chart with its actual normalized
Fredholm index packet. No auxiliary clock, centre, frame, tube, coefficient
certificate, endpoint jet or spectral realization is supplied. This includes
the zero-neck member at its original datum and original positive weight. -/
theorem exists_finiteH_originalPacket_localStateChart
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family Ggraph φ edge hRef Up hUp hR WB s axes A forward)
    (Ksecond : Family Ggraph φ edge hRef Up hUp hR WB s axes A (!forward))
    (bfirst bsecond : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord A
      (movingLowerTrack Ggraph edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack Ggraph edge hRef Up hUp WB axes forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    let P := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let j₀ := lowerEmbedding Ggraph φ edge P σ₀
    let j₁ := upperEmbedding edge hR s
    let τ := finiteHTaperedClock forward T
    let v := finiteHTaperedCenter WB forward T u.map
    let hω : (ωE).IsNondegenerate :=
      (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
        (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
    ∃ cClock : C(ChordInterval, ℝ),
      (∀ z, cClock (stripParameter z) = continuationBoundedLength (T+1) z) ∧
      ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
        MovingFrameRotationData v F ∧
        ∃ (hv₀ : ∀ a, v (a,chordStart) ∈ range j₀)
          (hv₁ : ∀ a, v (a,chordFinish) ∈ range j₁)
          (Raw : SpatialStripTube I (M := Target) δ
            (cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)),
          let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁
          let S := Raw.postcomposeContinuationGauge
            (finiteHAbsoluteTubeGauge (D := RemainingDart edge) WB forward T τ (fun _ ↦ rfl))
          let D₀ := translatedData Kfirst.family Ksecond.family bfirst bsecond T c
          let Q (d b : Bool) : Submodule ℝ Fibre := if b = true then
            (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) I j₁ (hv₁ (face d)).choose).range.comap
              (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
            else (mfderiv ((𝓘(ℝ)).prod (nativeVertexModel V)) I j₀ (hv₀ (face d)).choose).range.comap
              (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
          let gain (d : Bool) := compactClock forward T (face d) *
            selectedPlanarProfileDerivative WB
              (planarGaugeMotion WB (-compactClock forward T (face d))
                (u.map (face d,chordStart))).1.1
          let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
            ((F.frame a).trans ((planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ a)).mfderivToContinuousLinearEquiv
              (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
          ∃ (Ψ : StripW1p δ planes 4 → StripLp (E := Fibre) 4)
            (J : C(Square, AlmostComplexStructure Fibre))
            (M₀ : Lp (RawJet →L[ℝ] Fibre) ∞ ν),
            S.map 0 = u.map ∧
            (∀ b t, S.map b (chordStart,t) = output.val t ∧ S.map b (chordFinish,t) = input.val t) ∧
            (∀ b ∈ S.region, ∀ z,
              S.map b (stripParameter z,chordStart) ∈ lowerTrack Ggraph edge hRef Up hUp WB axes forward T (stripParameter z) ∧
              S.map b (stripParameter z,chordFinish) ∈ (upperBrane edge hR s).support) ∧
            (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
              ((Raw.tube_frame w 0 h0).symm a : Fibre) =
                (F.frame (stripParameter w.1,chordParameter w.2) a : Fibre)) ∧
            (∀ b ∈ S.core, ∀ z w, S.frame b (z,0) w ∈ planes false z ↔
              ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
                (planarGaugeDiffeomorph (D := RemainingDart edge) WB
                  (τ (stripParameter z,chordStart)))).TangentAt
                    (stripMap (S.map b) (z,0)) w) ∧
            (∀ b ∈ S.core, ∀ z w, S.frame b (z,1) w ∈ planes true z ↔
              ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
                (planarGaugeDiffeomorph (D := RemainingDart edge) WB
                  (τ (stripParameter z,chordFinish)))).TangentAt
                    (stripMap (S.map b) (z,1)) w) ∧
            ContDiffOn ℝ ∞ Ψ S.region ∧
            HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
            fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M₀ ∧
            (∀ a, J a = (D₀.targetStructure (cClock a.1,(a.2 : ℝ)) (u.map a)).transport
              (E a).symm.toLinearEquiv) ∧
            Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain
              (hω.symplecticFormAt (v (mid,mid))) (J (mid,mid)) (fderiv ℝ Ψ 0)) ∧
            (∀ d e (w : Fibre), w ∈ continuationIndexNormalizedEndPlanes Q gain d e ↔
              (if e = true then upperBrane edge hR s else
                lowerBrane Ggraph φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)).TangentAt
                  (u.map (face d,chordStart)) (E (face d,chordStart) w)) ∧
            (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
              Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D₀ (S.map b) z)) := by
  intro P σ₀ j₀ j₁ τ v hω
  obtain ⟨cClock,hc,_hClockStart,_hClockFinish⟩ :=
    exists_continuationBoundedLength_compactification (R := T+1) (by linarith)
  have hτ (a : Square) : τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1 := rfl
  have hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph WB forward T (stripMap u.map) z).2) Zcl :=
    finiteHTaperedCenter_readback WB forward T u.map
  let Kgeom := compactSupport edge (originalMovedLower Ggraph hRef Up hUp axes)
  have hj₀Support : range j₀ = cobordismFixedBoundaryLower (WB).outgoingProfile Kgeom :=
    lowerEmbedding_range Ggraph φ edge P σ₀
  have hj₀ : hω.IsLagrangianEmbedding ((𝓘(ℝ)).prod (nativeVertexModel V)) j₀ :=
    lowerEmbedding_isLagrangian Ggraph φ edge P σ₀
  have hj₁ : hω.IsLagrangianEmbedding ((IT).prod (nativeStageModel (remainingActive edge s))) j₁ :=
    upperEmbedding_isLagrangian edge hR s
  let lo := lowerBrane Ggraph φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
  let hi := upperBrane edge hR s
  obtain ⟨_hNeg,_hPos,hEndBranes,hEnds,hJets⟩ :=
    finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative hQ W s p b
      ordinaryAxes Hbase aL hPacket he Kfirst Ksecond bfirst bsecond hT c u
  obtain ⟨gIn,gOut,_hInMap,_hOutMap,hIn,hOut,hInConst,hOutConst,
    gapIn,gapOut,hAdIn,hAdOut,hSpecIn,hSpecOut⟩ := hEnds
  let g (d : Bool) : Chord A lo.support hi.support := if d then gIn else gOut
  let gap (d : Bool) := if d then gapIn else gapOut
  have hChord (d : Bool) (t : ChordInterval) : u.map (face d,t) = (g d).val t := by
    cases d
    · exact hOut t
    · exact hIn t
  have hWeight (d : Bool) : AdmissibleWeight δ (gap d) := by
    cases d
    · exact hAdOut
    · exact hAdIn
  have hSpectrum (d : Bool) : EndSpectralRealization A lo hi (fun _ x ↦ x) (g d) (gap d) := by
    cases d
    · exact hSpecOut
    · exact hSpecIn
  have hLo (d : Bool) : (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ (face d,chordStart))) = lo := by
    rw [hτ]
    exact (hEndBranes d).1
  have hHi (d : Bool) : (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RemainingDart edge) WB (τ (face d,chordFinish))) = hi := by
    rw [hτ]
    exact (hEndBranes d).2
  obtain ⟨F,hRot,hv₀,hv₁,Raw,Ψ,J,M₀,hMap,hFullEnds,hSides,hFrame,hTrace₀,hTrace₁,
      hSmooth,hDerivative,hDerivativeEq,hPhysical,hAnalytic,hResidual⟩ :=
    exists_finiteH_localStateChart_of_originalEnds WB forward Kfirst.family Ksecond.family
      bfirst bsecond hT c (retainedData_hamiltonian_zero hQ W s p b) u hJets hω cClock hc
      τ hτ v hvRead j₀ j₁ hj₀ hj₁ Kgeom hj₀Support (fun _ ↦ rfl) (fun _ ↦ rfl)
      lo hi hLo hHi g hChord gap hWeight hSpectrum
  have hEnd (d : Bool) (t : ChordInterval) :
      u.map (face d,t) = u.map (face d,chordStart) := by
    cases d
    · exact (hOut t).trans ((hOutConst t).trans (hOut chordStart).symm)
    · exact (hIn t).trans ((hInConst t).trans (hIn chordStart).symm)
  have hNorm := finiteH_frozenNormalizedPlanes_tangentAt WB forward T τ hτ
    u.map v hvRead F hRot hEnd j₀ j₁ hv₀ hv₁ lo hi hLo hHi
  exact ⟨cClock,hc,F,hRot,hv₀,hv₁,Raw,Ψ,J,M₀,hMap,hFullEnds,hSides,hFrame,hTrace₀,hTrace₁,
    hSmooth,hDerivative,hDerivativeEq,hPhysical,hAnalytic,hNorm,hResidual⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalPacket_localStateChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_originalPacket_localStateChart

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
