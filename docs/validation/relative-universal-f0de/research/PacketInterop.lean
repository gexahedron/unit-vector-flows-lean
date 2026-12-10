module

public import JainFirst.Unconditional.RelativeContinuationUniversal.Actual
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHJointRelativeIndexInterop

/-!
# Pending original-packet consumer for relative universal surjectivity

RESEARCH DRAFT ONLY. This file is deliberately outside active implementation
roots and contribution manifests. It has not been compiled or accepted.

Required peer source: gexahedron/unit-vector-flows-lean PR #168, exact commit
62078c2465040950d86876bb9da27bb90f6c407e, module
JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHJointRelativeIndexInterop.lean.
That peer module also retains the supplied-tube coefficient integration from
PR #173 at 02600358a0e7149dc36b6a763656b37e99a7486b. These are source dependencies,
not claims of compiler acceptance or completion of the original action.

The paired original-packet producer is invoked exactly once, with two constant
copies of the given solution and parameters. Its false-index witnesses are
retained throughout. The result preserves the full endpoint paths, original
moving boundary tracks, tangent planes, physical residual and literal joint
section. Fredholmness is obtained from the packet producer; it is not an
additional premise. No independently chosen chart or parameter family is
substituted, and no new regular parameter or weight is selected.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal.Research

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
  NativeCylindricalSelectedComparison NativeRelativeContinuationUniversal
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
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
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

local instance : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) :=
  ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Feature) :=
  ContinuousLinearMap.finiteDimensional
local instance : ProperSpace FeatureJet := FiniteDimensional.proper ℝ FeatureJet

/-- Pending composition of the original packet producer with the actual
relative-universal argument. Every input is original geometric/packet data;
the exact state Fredholm property is produced inside the proof. -/
theorem exists_retained_moving_section_surjective_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters) {T : ℝ} (hT : 0 < T)
    (c : HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) High}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (Track forward T) (fun _ ↦ High) input.val output.val) :
    let Pheight := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre)
      (S : SpatialStripTube Model (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 → StripLp (E := Fibre) 4)
      (C : FiniteHJointPhysicalReadout S T)
      (Gcoef : Parameter × (FeatureJet × Fibre) → Fibre →L[ℝ] Fibre)
      (Fcoef : Parameter × (FeatureJet × Fibre) → Fibre)
      (hGcoef : ContDiffOn ℝ ∞ Gcoef
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) S.radius)))
      (hFcoef : ContDiffOn ℝ ∞ Fcoef
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) S.radius))),
      let Σ : StripW1p δ planes 4 × Parameter → StripLp (E := Fibre) 4 :=
        S.spatialRelativeSection C.background C.backgroundDomain
          C.backgroundDomain_open (T,c) Gcoef Fcoef hGcoef hFcoef (|T| + 3)
      let L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        S.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
          (fun x ↦ Gcoef ((T,c),x)) (fun x ↦ Fcoef ((T,c),x))
          (contDiffOn_coeff_freeze (T,c) hGcoef) (contDiffOn_coeff_freeze (T,c) hFcoef)
      (S.map 0 = u.map ∧
        (∀ x t, S.map x (chordStart,t) = output.val t ∧
          S.map x (chordFinish,t) = input.val t) ∧
        (∀ x ∈ S.region, ∀ t,
          S.map x (stripParameter t,chordStart) ∈ (Track forward T) (stripParameter t) ∧
          S.map x (stripParameter t,chordFinish) ∈ High) ∧
        (∀ x ∈ S.core, ∀ t w, S.frame x (t,0) w ∈ planes false t ↔
          ((cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward T (stripParameter t,chordStart)))).TangentAt
                (stripMap (S.map x) (t,0)) w) ∧
        (∀ x ∈ S.core, ∀ t w, S.frame x (t,1) w ∈ planes true t ↔
          ((cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
            (planarGaugeDiffeomorph (D := RD) WB
              (finiteHTaperedClock forward T (stripParameter t,chordFinish)))).TangentAt
                (stripMap (S.map x) (t,1)) w) ∧
        ContDiffOn ℝ ∞ Ψ S.region ∧ Ψ 0 = 0 ∧
        (∃ M : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
          HasFDerivAt Ψ (stripJetOperator δ planes 4 M) 0 ∧
          fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M) ∧
        (∀ x ∈ S.core, Ψ x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          S.frame x z (continuationNativeResidual
            (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
              (S.map x) z))) ∧
      ((∀ a ∈ movingNeckNeighborhood T, ∀ z ∈ Floer.openStrip,
          ∀ x ∈ ball (0 : Fibre) S.radius,
          Gcoef (a,C.background z,x) =
            (relativeMovingTube WB forward S T a.1).continuationPrincipalInFrame
              (translatedData Kfirst.family Ksecond.family bfirst bsecond a.1 a.2) z x) ∧
        (∀ a ∈ movingNeckNeighborhood T, ∀ z ∈ Floer.openStrip,
          ∀ x ∈ ball (0 : Fibre) S.radius,
          Fcoef (a,C.background z,x) =
            (relativeMovingTube WB forward S T a.1).continuationZerothResidualInFrame
              (translatedData Kfirst.family Ksecond.family bfirst bsecond a.1 a.2) z x) ∧
        ContDiffOn ℝ ∞ Σ (S.region ×ˢ univ)) ∧
      (EqOn (fun x ↦ Σ (x,(T,c))) Ψ S.region ∧
        Σ (0,(T,c)) = 0 ∧
        fderiv ℝ (fun x ↦ Σ (x,(T,c))) 0 = L ∧ L = fderiv ℝ Ψ 0) ∧
      L.IsFredholm ∧
      Surjective (fderiv ℝ Σ ((0 : StripW1p δ planes 4),(T,c))) := by
  intro Pheight σ₀ jlo jhi
  -- One producer application; every field below comes from these witnesses.
  obtain ⟨planes,S,Ψ,C,Gcoef,Fcoef,hGcoef,hFcoef,hPhysical,hJoint,hSlices,
      hFredFalse,_hFredTrue,_hRelativeIndex,_hStateFalse,_hStateTrue,_hStateRelativeIndex⟩ :=
    exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight
      hQ W s p b ordinaryAxes Hbase aL hPacket he
      (fun _ ↦ Kfirst) (fun _ ↦ Ksecond)
      (fun _ ↦ bfirst) (fun _ ↦ bsecond)
      (fun _ ↦ T) (fun _ ↦ hT.le) (fun _ ↦ c) (fun _ ↦ u)
  refine ⟨planes false,S false,Ψ false,C false,Gcoef false,Fcoef false,
    hGcoef false,hFcoef false,hPhysical false,hJoint false,hSlices false,hFredFalse,?_⟩
  exact retained_moving_section_surjective_of_fredholm hQ W Kfirst Ksecond
    bfirst bsecond (S false) (T,c) u (hPhysical false).1
    (C false).background (C false).backgroundDomain (C false).backgroundDomain_open
    (Gcoef false) (Fcoef false) (hGcoef false) (hFcoef false)
    (C false).background_mem (hJoint false).1 (hJoint false).2.1 hT hFredFalse

end JainFirst.Pairwise.NativeRelativeContinuationUniversal.Research

