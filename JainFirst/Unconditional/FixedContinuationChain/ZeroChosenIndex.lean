module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore

/-! Use the retained autonomous certificate on the zero-neck tube. The derivative
is the very linearization certifying the original level index. This refines
the construction of zeroChosen in SelectedIdentityAdoption. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance chainAutonomousSelectionStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance chainAutonomousSelectionStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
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
local notation "Feature" => ReferenceFeature RD
local notation "Jet" => ReferenceJet RD

-- These are the original finite product structures of the retained readout.
public local instance chainAutonomousFredholmFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
public local instance chainAutonomousFredholmDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
public local instance chainAutonomousFredholmJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
-- Register the same scalar projections for the two finite-dimensional targets.
public local instance chainAutonomousFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (chainAutonomousFredholmDerivativeNormedSpace (edge := edge)).toModule
public local instance chainAutonomousFredholmJetModule : Module ℝ Jet :=
  (chainAutonomousFredholmJetNormedSpace (edge := edge)).toModule
private local instance chainAutonomousFredholmJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance chainAutonomousSelectionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance chainAutonomousSelectionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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


local notation "LoReg" => profile_smooth WB forward 0 chordStart
local notation "Ord" => Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output)
local notation "idx" t:max v:max => CrossBlock.levelIndex RD
  (lowerEmbedding G φ edge P₀ LoReg) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ LoReg) (upperEmbedding_range edge hR s) t v

theorem zeroChosen_index
    (c : Λ × Λ)
    (u₀ : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus 0 c)
      (lowerTrack G edge hRef Up hUp WB a forward 0)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    {r η δ : ℝ}
    (sel : RetainedMemberSelection hQ W (profile_smooth WB forward 0 chordStart)
      p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b sel δ)
    (hδ : 0 ≤ δ) :
    ∃ P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u₀ δ,
      (fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,c))) 0).index =
        idx sel (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀) := by
  let v := zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀
  let jLo := lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  let jHi := upperEmbedding edge hR s
  let hRangeLo := lowerEmbedding_range G φ edge P₀
    (profile_smooth WB forward 0 chordStart)
  let hRangeHi := upperEmbedding_range edge hR s
  let F₀ := (CrossBlock.family RD jLo jHi hRangeLo hRangeHi sel v).frame
  let T₀ := (CrossBlock.family RD jLo jHi hRangeLo hRangeHi sel v).tube
  let hLo := CrossBlock.lower_mem_range RD jLo hRangeLo v
  let hHi := CrossBlock.upper_mem_range RD jHi hRangeHi v
  obtain ⟨C,hCertificate,_⟩ := hReg.2.2 v
  obtain ⟨Q⟩ := exists_certifiedIdentityReference C
  have hjLo (t : ChordInterval) :
      range jLo = cobordismFixedBoundaryLower (profile WB forward 0 t) K₀ := by
    rw [lowerEmbedding_range]
    have hp : profile WB forward 0 chordStart = profile WB forward 0 t := by
      simp only [profile,compactClock_zero]
    rw [hp,originalMovedLower]
  let R₀ : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus (0,c) u₀ δ :=
    certifiedReference_as_movingReference WB forward jLo jHi K₀ hjLo u₀
      F₀ T₀ hLo hHi C Q hδ
  have hform : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (NativeCylindricalAdmissible.form_isSymplectic RD).isNondegenerate
  obtain ⟨Ψ,L,B,hSmooth,hZero,hSlice,hJoint,hState,hParam,hCore,hCoreZero,hWeak⟩ :=
    movingRelative_nativeContinuationSection_at_reference WB forward hform
      Kplus.family Kminus.family bplus bminus (0,c) jLo jHi K₀ u₀ R₀
  have hDerivative :
      fderiv ℝ (fun x : StripW1p δ R₀.planes 4 ↦ Ψ (x,(0,c))) 0 = C.linearization :=
    certifiedMovingIdentity_stateDerivative v T₀ hLo hHi WB forward
      Kplus.family Kminus.family bplus bminus C Q Ψ hSmooth.continuousOn
      (fun x hx q hq ↦ (hCore x hx q hq).2)
      (retainedData_hamiltonian_zero hQ W s p b) c
  have hL : L = C.linearization := hSlice.fderiv.symm.trans hDerivative
  refine ⟨{
    reference := R₀
    sectionMap := Ψ
    stateDerivative := L
    parameterDerivative := B
    properties := ⟨hSmooth,hZero,hSlice,hJoint,hState,hParam,hCore,hCoreZero,hWeak⟩
    stateFredholm := hL.symm ▸ hCertificate.fredholm
  },?_⟩
  change (fderiv ℝ (fun x : StripW1p δ R₀.planes 4 ↦ Ψ (x,(0,c))) 0).index = _
  rw [hDerivative]
  exact hCertificate.index_eq_reference

end JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
