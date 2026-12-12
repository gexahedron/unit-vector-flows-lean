module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# One joint section at each moving continuation solution

The local choice is made at the supplied centre, including the full pair of
Hilbert parameters. On the identity face it is the prescribed regular-member
choice. At positive neck the coefficient packet, its spatial section and its
two derivative columns are kept together. Nothing here identifies sections
chosen independently on overlapping neighbourhoods.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.Pairwise.NativeRelativeContinuationUniversal
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance jointMovingStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance jointMovingStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

private local instance jointMovingStateNeckNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × ℝ) :=
  Prod.normedSpace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance jointMovingTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance jointMovingTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The tube of the actual section retains both complete chords and follows
the lower track at the varying neck. Its frame reads the tangent spaces of
the original displaced branes on the same state completion. -/
theorem movingJointSection_boundary {δ : ℝ}
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
    (T : ℝ) :
    let C := P.reference
    let tube := relativeMovingTube WB forward C.tube p₀.1 T
    (∀ v t, tube.map v (chordStart,t) = output.val t ∧
      tube.map v (chordFinish,t) = input.val t) ∧
    (∀ v ∈ C.tube.region, ∀ r : ℝ,
      tube.map v (stripParameter r,chordStart) ∈
        lowerTrack G edge hRef Up hUp WB a forward T (stripParameter r) ∧
      tube.map v (stripParameter r,chordFinish) ∈ (upperBrane edge hR s).support) ∧
    (∀ v ∈ C.tube.core, ∀ (r : ℝ) (ξ : Fibre),
      (tube.frame v (r,0) ξ ∈ C.planes false r ↔
        (lowerSlice G φ edge hRef Up hUp WB a forward T (stripParameter r)).TangentAt
          (stripMap (tube.map v) (r,0)) ξ) ∧
      (tube.frame v (r,1) ξ ∈ C.planes true r ↔
        (upperBrane edge hR s).TangentAt (stripMap (tube.map v) (r,1)) ξ)) := by
  intro C tube
  refine ⟨?_,?_,?_⟩
  · intro v t
    obtain ⟨h₀,h₁⟩ := relativeMovingTube_chords WB forward C.tube p₀.1 T v t
    exact ⟨h₀.trans (C.ends v t).1,h₁.trans (C.ends v t).2⟩
  · intro v hv r
    exact C.relativeTube_sides WB forward T v hv r
  · intro v hv r ξ
    exact ⟨RetainedMovingReferenceReadout.actualLowerTangent hQ W s p b
      Kplus Kminus bplus bminus p₀ u C T v hv r ξ,
      RetainedMovingReferenceReadout.actualUpperTangent hQ W s p b
        Kplus Kminus bplus bminus p₀ u C T v hv r ξ⟩

/-- Differentiate the parameter slice in the frame used by the original
residual. Both the real neck and the two Hilbert directions vary here. -/
theorem movingJointSection_parameter {δ : ℝ}
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    HasFDerivAt (fun q : Parameter ↦ P.sectionMap (0,q)) P.parameterDerivative p₀ ∧
    ∀ q : Parameter, P.parameterDerivative q =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun r : Parameter ↦
        ((relativeMovingTube WB forward P.reference.tube p₀.1 r.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
          (continuationNativeResidual (translatedData Kplus.family Kminus.family
            bplus bminus r.1 r.2)
            ((relativeMovingTube WB forward P.reference.tube p₀.1 r.1).map 0) z)) p₀ q := by
  refine ⟨?_,P.properties.2.2.2.2.2.1⟩
  let State := StripW1p δ P.reference.planes 4
  let ι := ContinuousLinearMap.inr ℝ State Parameter
  have hι : HasFDerivAt (fun q : Parameter ↦ ((0 : State),q)) ι p₀ :=
    ι.hasFDerivAt
  have hComp := P.properties.2.2.2.1.comp p₀ hι
  have he : (P.stateDerivative.coprod P.parameterDerivative).comp ι =
      P.parameterDerivative := by
    apply ContinuousLinearMap.ext
    intro q
    change P.stateDerivative 0 + P.parameterDerivative q = P.parameterDerivative q
    rw [map_zero, zero_add]
  rw [he] at hComp
  exact hComp

variable {δ : ℝ} (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  (hIncoming : forward = false → edge ∉ s) (hδ : 0 ≤ δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

/-- A single choice of the full moving section at each original solution.
The nine native clauses in `RetainedMovingNativeSectionFor` concern this
literal section map, including the derivative in the full parameter.
The two implications expose the identity and positive-neck choices so
subsequent applications can retain precisely these witnesses. -/
theorem exists_movingJointSection :
    ∃ P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ,
      RetainedMovingNativeSectionFor hQ W s p b Kplus Kminus bplus bminus p₀ u
        P.reference P.sectionMap P.stateDerivative P.parameterDerivative ∧
      (p₀.1 = 0 → P = retainedMovingSection_at_regularMember hQ W s p b
        Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming) ∧
      (0 < p₀.1 →
        ∃ (C : RetainedMovingCoefficientPacket hQ W s p b
              Kplus Kminus bplus bminus p₀ u δ)
          (L : StripW1p δ C.reference.planes 4 →L[ℝ] TargetLp)
          (B : Parameter →L[ℝ] TargetLp)
          (hNative : RetainedMovingNativeSectionFor hQ W s p b
            Kplus Kminus bplus bminus p₀ u C.reference C.sectionMap L B)
          (hFred : L.IsFredholm),
          P = ⟨C.reference,C.sectionMap,L,B,hNative,hFred⟩) ∧
      (p₀.1 = 0 → Surjective (fderiv ℝ
        (fun v : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (v,p₀)) 0)) ∧
      (0 < p₀.1 → Surjective (fderiv ℝ P.sectionMap
        ((0 : StripW1p δ P.reference.planes 4),p₀))) := by
  by_cases hp : 0 < p₀.1
  · obtain ⟨C,B,hNative,hFred,_,hOnto⟩ :=
      exists_retainedMovingCoefficientPacket_native_fredholm_onto hQ W s p b
        Kplus Kminus bplus bminus p₀ u outgoing incoming
    refine ⟨⟨C.reference,C.sectionMap,_,B,hNative,hFred⟩,hNative,
      fun h ↦ False.elim (hp.ne' h),?_,fun h ↦ False.elim (hp.ne' h),hOnto⟩
    exact fun _ ↦ ⟨C,_,B,hNative,hFred,rfl⟩
  · let P := retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    refine ⟨P,P.properties,fun _ ↦ rfl,fun h ↦ False.elim (hp h),?_,
      fun h ↦ False.elim (hp h)⟩
    exact retainedMovingSection_at_regularMember_identity_regular hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming

end JainFirst.Unconditional.RelativeContinuationFredholm
