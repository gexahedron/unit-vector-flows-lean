module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHDualPhysicalRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHJointSection
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients

/-!
# Original joint-section fixed-state relative indices

This implementation preserves the reviewed supplied-tube consumer. Its three
peer coefficient dependencies are unchanged sources from PR #173, pinned to
commit 02600358a0e7149dc36b6a763656b37e99a7486b. Attribution and exact source
bindings are retained under docs/validation/continuation-actual-index-1d3d/interop.
Source integration does not assert compiler, audit or blueprint acceptance.

The peer's generic theorem is applied to our exact retained physical readout.
Its G/F witnesses remain in scope, and the joint section and frozen state
linearization are literal constructions from those same witnesses. The final
formula uses the original paired strips, full endpoint paths, datum, weight,
parameters and actual collared class. No peer default chart is substituted.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  _root_.JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => Point × (ℝ × JainFirst.Pairwise.CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local instance finiteHInteropFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHInteropFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHInteropFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance finiteHInteropFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance finiteHInteropFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
local instance finiteHInteropFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet

/-- Construct the original moving coefficient witnesses on the supplied
physical tube and retain the literal section and linearization formed from
those same witnesses. The reference state derivative is the actual frozen
derivative, by equality of the physical residuals on the same dense core. -/
theorem exists_finiteH_jointSection_of_retainedPhysicalReadout
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    {form : SmoothTwoForm Model Target} (hform : form.IsNondegenerate)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip
      (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) lower upper input output)
    (hMap : S.map 0 = u.map) (C : FiniteHJointPhysicalReadout S p₀.1)
    (Ψ₀ : StripW1p δ planes 4 → StripLp (E := Fibre) 4)
    (hSmooth₀ : ContDiffOn ℝ ∞ Ψ₀ S.region)
    (hResidual₀ : ∀ x ∈ S.core, Ψ₀ x =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame x z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (S.map x) z)) :
    ∃ (G : Parameter × (FeatureJet × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (FeatureJet × Fibre) → Fibre)
      (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) S.radius)))
      (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) S.radius))),
      let sectionMap : StripW1p δ planes 4 × Parameter → StripLp (E := Fibre) 4 :=
        S.spatialRelativeSection C.background C.backgroundDomain C.backgroundDomain_open
          p₀ G F hG hF (|p₀.1| + 3)
      let L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        S.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
          (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
          (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
        ∀ x ∈ ball (0 : Fibre) S.radius,
        G (p,C.background z,x) =
          (relativeMovingTube W forward S p₀.1 p.1).continuationPrincipalInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
        ∀ x ∈ ball (0 : Fibre) S.radius,
        F (p,C.background z,x) =
          (relativeMovingTube W forward S p₀.1 p.1).continuationZerothResidualInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      @ContDiffOn ℝ _ (StripW1p δ planes 4 × Parameter) _
          (by
            letI : NormedSpace ℝ (StripW1p δ planes 4) :=
              Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)
            exact Prod.normedSpace) (StripLp (E := Fibre) 4) _ _ (∞ : ℕ∞ω)
          sectionMap (S.region ×ˢ univ) ∧
      EqOn (fun x ↦ sectionMap (x,p₀)) Ψ₀ S.region ∧
      fderiv ℝ (fun x ↦ sectionMap (x,p₀)) 0 = L ∧ L = fderiv ℝ Ψ₀ 0 := by
  obtain ⟨G,F,hG,hF,hGnative,hFnative⟩ :=
    moving_coefficients_of_retained_readout W forward hform Kplus Kminus bplus bminus
      S p₀.1 C.readout C.readout_smooth C.clock C.clock_smooth
      (stripMap C.compactFeature) C.feature_smooth C.clock_eq C.readout_eq
      C.background C.backgroundDomain C.background_mem C.background_jet C.coefficientDomain
  obtain ⟨hJointSmooth,_hState,_hCore,_hStateAE,_hParameter⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus S p₀ u hMap
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem hGnative hFnative
  obtain ⟨hSlice,hDerivative,hLinearization⟩ :=
    finiteH_jointReference_eq_of_samePhysicalSection W forward S Kplus Kminus bplus bminus
      p₀ u hMap C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem hGnative hFnative Ψ₀ hSmooth₀ hResidual₀
  exact ⟨G,F,hG,hF,hGnative,hFnative,hJointSmooth,hSlice,
    hDerivative.trans hLinearization.symm,hLinearization⟩

end JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndexAttachment
  NativeRelativeContinuationMoving
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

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
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)

local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance finiteHJointRelativeIndexInteropTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHJointRelativeIndexInteropTraceSmooth : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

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
local notation "Track" f:max T:max => lowerTrack G edge hRef Up hUp WB axes f T

open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop

local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local instance finiteHSelectedInteropFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHSelectedInteropFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteHSelectedInteropFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance finiteHSelectedInteropFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance finiteHSelectedInteropFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
local instance finiteHSelectedInteropFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet

/-- Construct both literal original joint sections from the retained
readouts, preserving their G/F witnesses, exact section expressions and state
linearizations. The identical state derivatives satisfy the original collared
relative Maslov formula, with every original parameter and complete end fixed.
The joint section and state linearization use the retained coefficient witnesses. -/
theorem exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : Bool → HilbertParameters)
    (T : Bool → ℝ) (hT : ∀ i, 0 ≤ T i)
    (c : Bool → HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) High}
    (u : ∀ i, ContinuationStrip
      (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
      (Track forward (T i)) (fun _ ↦ High) input.val output.val) :
    let Pheight := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_compactClock forward (T false))
        (continuous_compactClock forward (T true)) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish])
    ∃ (planes : Bool → Bool → ℝ → Submodule ℝ Fibre)
      (S : ∀ i, SpatialStripTube Model (M := Target) δ (planes i))
      (Ψ : ∀ i, StripW1p δ (planes i) 4 → StripLp (E := Fibre) 4)
      (C : ∀ i, FiniteHJointPhysicalReadout (S i) (T i))
      (Gcoef : Bool → Parameter × (FeatureJet × Fibre) → Fibre →L[ℝ] Fibre)
      (Fcoef : Bool → Parameter × (FeatureJet × Fibre) → Fibre)
      (hGcoef : ∀ i, ContDiffOn ℝ ∞ (Gcoef i)
        (univ ×ˢ ((C i).backgroundDomain ×ˢ ball (0 : Fibre) (S i).radius)))
      (hFcoef : ∀ i, ContDiffOn ℝ ∞ (Fcoef i)
        (univ ×ˢ ((C i).backgroundDomain ×ˢ ball (0 : Fibre) (S i).radius))),
      let sectionMap (i : Bool) : StripW1p δ (planes i) 4 × Parameter → StripLp (E := Fibre) 4 :=
        (S i).spatialRelativeSection (C i).background (C i).backgroundDomain
          (C i).backgroundDomain_open (T i,c i) (Gcoef i) (Fcoef i)
          (hGcoef i) (hFcoef i) (|T i| + 3)
      let L (i : Bool) : StripW1p δ (planes i) 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        (S i).spatialLinearization (C i).background (C i).backgroundDomain
          (C i).backgroundDomain_open
          (fun x ↦ Gcoef i ((T i,c i),x)) (fun x ↦ Fcoef i ((T i,c i),x))
          (contDiffOn_coeff_freeze (T i,c i) (hGcoef i))
          (contDiffOn_coeff_freeze (T i,c i) (hFcoef i))
      (∀ i, (S i).map 0 = (u i).map ∧
        (∀ x t, (S i).map x (chordStart,t) = output.val t ∧
          (S i).map x (chordFinish,t) = input.val t) ∧
        (∀ x ∈ (S i).region, ∀ t,
          (S i).map x (stripParameter t,chordStart) ∈ (Track forward (T i)) (stripParameter t) ∧
          (S i).map x (stripParameter t,chordFinish) ∈ High) ∧
        (∀ x ∈ (S i).core, ∀ t w, (S i).frame x (t,0) w ∈ planes i false t ↔
          ((cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward (T i) (stripParameter t,chordStart)))).TangentAt
                (stripMap ((S i).map x) (t,0)) w) ∧
        (∀ x ∈ (S i).core, ∀ t w, (S i).frame x (t,1) w ∈ planes i true t ↔
          ((cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward (T i) (stripParameter t,chordFinish)))).TangentAt
                (stripMap ((S i).map x) (t,1)) w) ∧
        ContDiffOn ℝ ∞ (Ψ i) (S i).region ∧ Ψ i 0 = 0 ∧
        (∃ M : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
          HasFDerivAt (Ψ i) (stripJetOperator δ (planes i) 4 M) 0 ∧
          fderiv ℝ (Ψ i) 0 = stripJetOperator δ (planes i) 4 M) ∧
        (∀ x ∈ (S i).core, Ψ i x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (S i).frame x z (continuationNativeResidual
            (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
              ((S i).map x) z))) ∧
      (∀ i,
        (∀ a ∈ movingNeckNeighborhood (T i), ∀ z ∈ Floer.openStrip,
          ∀ x ∈ ball (0 : Fibre) (S i).radius,
          Gcoef i (a,(C i).background z,x) =
            (relativeMovingTube WB forward (S i) (T i) a.1).continuationPrincipalInFrame
              (translatedData (Kfirst i).family (Ksecond i).family
                (bfirst i) (bsecond i) a.1 a.2) z x) ∧
        (∀ a ∈ movingNeckNeighborhood (T i), ∀ z ∈ Floer.openStrip,
          ∀ x ∈ ball (0 : Fibre) (S i).radius,
          Fcoef i (a,(C i).background z,x) =
            (relativeMovingTube WB forward (S i) (T i) a.1).continuationZerothResidualInFrame
              (translatedData (Kfirst i).family (Ksecond i).family
                (bfirst i) (bsecond i) a.1 a.2) z x) ∧
        @ContDiffOn ℝ _ (StripW1p δ (planes i) 4 × Parameter) _
          (by
            letI : NormedSpace ℝ (StripW1p δ (planes i) 4) :=
              Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ (planes i) 4)
            exact Prod.normedSpace) (StripLp (E := Fibre) 4) _ _ (∞ : ℕ∞ω)
          (sectionMap i) ((S i).region ×ˢ univ)) ∧
      (∀ i,
        EqOn (fun x ↦ sectionMap i (x,(T i,c i))) (Ψ i) (S i).region ∧
        sectionMap i (0,(T i,c i)) = 0 ∧
        fderiv ℝ (fun x ↦ sectionMap i (x,(T i,c i))) 0 = L i ∧
        L i = fderiv ℝ (Ψ i) 0) ∧
      (L false).IsFredholm ∧ (L true).IsFredholm ∧
      (L false).index - (L true).index = (Native).maslov BOrig ∧
      (fderiv ℝ (fun x ↦ sectionMap false (x,(T false,c false))) 0).IsFredholm ∧
      (fderiv ℝ (fun x ↦ sectionMap true (x,(T true,c true))) 0).IsFredholm ∧
      (fderiv ℝ (fun x ↦ sectionMap false (x,(T false,c false))) 0).index -
        (fderiv ℝ (fun x ↦ sectionMap true (x,(T true,c true))) 0).index = (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi BOrig
  obtain ⟨planes,S,Ψ,hPhysical,hReadouts,hFredFalse,hFredTrue,hIndex⟩ :=
    exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight
      hQ W s p b ordinaryAxes Hbase aL hPacket he Kfirst Ksecond bfirst bsecond T hT c u
  let C (i : Bool) : FiniteHJointPhysicalReadout (S i) (T i) := Classical.choice (hReadouts i)
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hJointCharts (i : Bool) :=
    exists_finiteH_jointSection_of_retainedPhysicalReadout WB forward (S i) hω
      (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i,c i)
      (u i) (hPhysical i).1 (C i) (Ψ i)
      (hPhysical i).2.2.2.2.2.1 (hPhysical i).2.2.2.2.2.2.2.2
  choose Gcoef Fcoef hGcoef hFcoef hGnative hFnative hJointSmooth hSlice hDerivative hLinearization
    using hJointCharts
  let sectionMap (i : Bool) : StripW1p δ (planes i) 4 × Parameter → StripLp (E := Fibre) 4 :=
    (S i).spatialRelativeSection (C i).background (C i).backgroundDomain
      (C i).backgroundDomain_open (T i,c i) (Gcoef i) (Fcoef i)
      (hGcoef i) (hFcoef i) (|T i| + 3)
  let L (i : Bool) : StripW1p δ (planes i) 4 →L[ℝ] StripLp (E := Fibre) 4 :=
    (S i).spatialLinearization (C i).background (C i).backgroundDomain
      (C i).backgroundDomain_open
      (fun x ↦ Gcoef i ((T i,c i),x)) (fun x ↦ Fcoef i ((T i,c i),x))
      (contDiffOn_coeff_freeze (T i,c i) (hGcoef i))
      (contDiffOn_coeff_freeze (T i,c i) (hFcoef i))
  have hL (i : Bool) : L i = fderiv ℝ (Ψ i) 0 := hLinearization i
  have hD (i : Bool) : fderiv ℝ (fun x ↦ sectionMap i (x,(T i,c i))) 0 = L i := hDerivative i
  refine ⟨planes,S,Ψ,C,Gcoef,Fcoef,hGcoef,hFcoef,hPhysical,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨hGnative i,hFnative i,hJointSmooth i⟩
  · intro i
    refine ⟨hSlice i,?_,hD i,hL i⟩
    exact ((hSlice i) (S i).zero_mem_region).trans (hPhysical i).2.2.2.2.2.2.1
  · change (L false).IsFredholm
    rw [hL false]
    exact hFredFalse
  · change (L true).IsFredholm
    rw [hL true]
    exact hFredTrue
  · change (L false).index - (L true).index = (Native).maslov BOrig
    rw [hL false,hL true]
    exact hIndex
  · rw [hD false,hL false]
    exact hFredFalse
  · rw [hD true,hL true]
    exact hFredTrue
  · rw [hD false,hD true,hL false,hL true]
    exact hIndex

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop.exists_finiteH_jointSection_of_retainedPhysicalReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop.exists_finiteH_jointSection_of_retainedPhysicalReadout

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight
