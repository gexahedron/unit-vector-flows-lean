module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import TauCeti.Analysis.Fredholm.Stabilization
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Fredholmness of the actual retained identity-compatible moving section

The active selector retains one reference, section and state/parameter
derivatives. Its state operator is proved Fredholm in both branches of
that same choice. Restricting the joint derivative to the real neck, while
holding both original Hilbert coordinates fixed, gives the finite-dimensional
stabilization of this literal operator. The original identity onto theorem
therefore concerns the very same selected function.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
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
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance activeMovingFredholmStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance activeMovingFredholmStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

private local instance activeMovingFredholmStateNeckNormedSpace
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

local instance activeMovingFredholmTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance activeMovingFredholmTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

/-- The state derivative of a retained packet is the exact operator
whose Fredholm proof is retained in that packet. -/
theorem nativeSectionChosen_stateDerivative_isFredholm {δ : ℝ}
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    (fderiv ℝ
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0).IsFredholm := by
  rw [P.properties.2.2.1.fderiv]
  exact P.stateFredholm

/-- Only the real neck is added to the same Fredholm state operator.
The original pair of Hilbert parameters stays fixed at p₀.2. -/
theorem nativeSectionChosen_geometricDerivative_isFredholm {δ : ℝ}
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    (fderiv ℝ
      (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
        P.sectionMap (q.1,(q.2,p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4),p₀.1)).IsFredholm := by
  let State := StripW1p δ P.reference.planes 4
  let ι : State × ℝ →L[ℝ] State × Parameter :=
    (ContinuousLinearMap.fst ℝ State ℝ).prod
      ((ContinuousLinearMap.inl ℝ ℝ (Λ × Λ)).comp
        (ContinuousLinearMap.snd ℝ State ℝ))
  have hι₀ : HasFDerivAt
      (fun q : State × ℝ ↦ ι q + ((0 : State),((0 : ℝ),p₀.2)))
      ι ((0 : State),p₀.1) :=
    (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun q : State × ℝ ↦ ι q)
      (f' := ι) (x := ((0 : State),p₀.1))
      ((0 : State),((0 : ℝ),p₀.2))).2
      (ι.hasFDerivAt (x := ((0 : State),p₀.1)))
  have hι : HasFDerivAt
      (fun q : State × ℝ ↦ (q.1,(q.2,p₀.2))) ι ((0 : State),p₀.1) := by
    simpa [ι] using hι₀
  have he :
      (P.stateDerivative.coprod P.parameterDerivative).comp ι =
        P.stateDerivative.coprod
          (P.parameterDerivative.comp (ContinuousLinearMap.inl ℝ ℝ (Λ × Λ))) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ι]
  have hGeom : HasFDerivAt
      (fun q : State × ℝ ↦ P.sectionMap (q.1,(q.2,p₀.2)))
      (P.stateDerivative.coprod
        (P.parameterDerivative.comp (ContinuousLinearMap.inl ℝ ℝ (Λ × Λ))))
      ((0 : State),p₀.1) := by
    have h : HasFDerivAt
        (fun q : State × ℝ ↦ P.sectionMap (q.1,(q.2,p₀.2)))
        ((P.stateDerivative.coprod P.parameterDerivative).comp ι)
        ((0 : State),p₀.1) :=
      HasFDerivAt.comp (x := ((0 : State),p₀.1))
        (f := fun q : State × ℝ ↦ (q.1,(q.2,p₀.2))) (f' := ι)
        (g := P.sectionMap) (g' := P.stateDerivative.coprod P.parameterDerivative)
        P.properties.2.2.2.1 hι
    exact he ▸ h
  rw [hGeom.fderiv]
  exact P.stateFredholm.coprod_of_finiteDimensional
    (P.parameterDerivative.comp (ContinuousLinearMap.inl ℝ ℝ (Λ × Λ)))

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

/-- Fredholmness of the literal active selector's state derivative.
There is no second reference or section selection in this conclusion. -/
theorem retainedMovingSection_at_regularMember_state_fredholm :
    let P := retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    (fderiv ℝ
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0).IsFredholm := by
  exact nativeSectionChosen_stateDerivative_isFredholm hQ W s p b
    Kplus Kminus bplus bminus p₀ u
    (retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming)

/-- Fredholmness of the active section in state and real neck, at the
original fixed pair of Hilbert parameters and original weight. -/
theorem retainedMovingSection_at_regularMember_geometric_fredholm :
    let P := retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    (fderiv ℝ
      (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
        P.sectionMap (q.1,(q.2,p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4),p₀.1)).IsFredholm := by
  exact nativeSectionChosen_geometricDerivative_isFredholm hQ W s p b
    Kplus Kminus bplus bminus p₀ u
    (retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming)

/-- The original active section simultaneously retains state and neck
Fredholmness and the established identity-face regularity. All three
clauses concern this one selected packet and its literal section map. -/
theorem retainedMovingSection_at_regularMember_fredholm_and_identity :
    let P := retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    (fderiv ℝ
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0).IsFredholm ∧
    (fderiv ℝ
      (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
        P.sectionMap (q.1,(q.2,p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4),p₀.1)).IsFredholm ∧
    (p₀.1 = 0 →
      Surjective (fderiv ℝ
        (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0)) := by
  exact ⟨retainedMovingSection_at_regularMember_state_fredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming,
    retainedMovingSection_at_regularMember_geometric_fredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming,
    retainedMovingSection_at_regularMember_identity_regular hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming⟩

end JainFirst.Unconditional.RelativeContinuationFredholm
