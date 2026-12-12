module

public import JainFirst.Unconditional.RelativeParameterRegularity.Global
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

@[expose] public noncomputable section

open Filter TopologicalSpace Function Topology Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise JainFirst.Unconditional.RelativeHomotopyChartCover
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
private local instance movingRegularStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingRegularStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

private local instance movingRegularStateNeckNormedSpace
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

local instance movingRegularTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingRegularTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

variable {δ : ℝ}
  (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  (hIncoming : forward = false → edge ∉ s) (hδ : 0 < δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

local notation "Fam" => (fun q : Parameter ↦
  translatedData Kplus.family Kminus.family bplus bminus (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun q : Parameter ↦ lowerTrack G edge hRef Up hUp WB a forward (Prod.fst q))
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ BraneData.support (upperBrane edge hR s))
local notation "Z" => NativeCarrier Fam Lo Hi (Subtype.val input) (Subtype.val output)
local notation "point" => nativePoint Fam Lo Hi (Subtype.val input) (Subtype.val output)
local notation "centre" => point p₀ u
local notation "choiceAt" r:max v:max => (exists_movingJointSection hQ W s p b
  Kplus Kminus bplus bminus r v S hStage hIncoming (le_of_lt hδ) outgoing incoming)
local notation "chooseP" r:max v:max => Exists.choose (choiceAt r v)

/-- A zero in a chart of the original adopted section. The index is
the index at its centre. At neck zero use the chart centred at that
identity solution. At positive neck use a positive centre. -/
def MovingRegularAt (z : Z) : Prop :=
  ∃ (r : Parameter) (v : ContinuationStrip (Fam r) (Lo r) (Hi r) input.val output.val),
    (z.val.1.1 = 0 → point r v = z) ∧ (0 < z.val.1.1 → 0 < r.1) ∧
    let P := chooseP r v
    let State := StripW1p δ P.reference.planes 4
    let read := fun x : State × Parameter ↦
      (relativeMovingTube WB forward P.reference.tube r.1 x.2.1).map x.1
    let D := fderiv ℝ (fun x : State × ℝ ↦ P.sectionMap (x.1,(x.2,r.2))) (0,r.1)
    ∃ (N : Set (State × Parameter)), (0,r) ∈ N ∧
      N ⊆ P.reference.tube.region ×ˢ movingNeckNeighborhood r.1 ∧
      ∃ (C : OriginalZeroChart (nativeTime Fam Lo Hi input.val output.val)
        (nativeParameter Fam Lo Hi input.val output.val)
        (nativeMap Fam Lo Hi input.val output.val) P.sectionMap read N),
        C.RegularAt D.index z

local notation "Reg" => MovingRegularAt hQ W s p b Kplus Kminus bplus bminus
  (input := input) (output := output) S hStage hIncoming hδ outgoing incoming

/-- At every native solution the zero coordinate reads out the entire
original point. This also fixes the centre for the transversality theorem. -/
theorem moving_centre_readout
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
    {N : Set (StripW1p δ P.reference.planes 4 × Parameter)} (h0 : (0,p₀) ∈ N)
    (C : OriginalZeroChart (nativeTime Fam Lo Hi input.val output.val)
      (nativeParameter Fam Lo Hi input.val output.val)
      (nativeMap Fam Lo Hi input.val output.val) P.sectionMap
      (fun x ↦ (relativeMovingTube WB forward P.reference.tube p₀.1 x.2.1).map x.1) N) :
    (C.zeroHomeomorph ⟨(0,p₀),h0,P.properties.2.1⟩).val = centre := by
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,p₀),h0,P.properties.2.1⟩
  apply Subtype.ext
  refine Prod.ext (Prod.ext (C.time_readout q) (C.parameter_readout q)) ?_
  refine (C.map_readout q).trans ?_
  change (relativeMovingTube WB forward P.reference.tube p₀.1 p₀.1).map 0 = u.map
  rw [relativeMovingTube_map_reference,P.reference.map_zero]

/-- Sard–Smale in the original positive-neck chart gives a local test
on the relative parameter alone. -/
theorem moving_local_regular_parameters (ht : 0 < p₀.1) :
    ∃ U ∈ 𝓝 centre, ∃ B : Set (Λ × Λ), IsClosed B ∧ IsNowhereDense B ∧
      ∀ z ∈ U, z.val.1.2 ∉ B → Reg z := by
  let P := chooseP p₀ u
  let State := StripW1p δ P.reference.planes 4
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  obtain ⟨N,h0,hSub,C,_⟩ := moving_original_zero_chart hQ W s p b
    Kplus Kminus bplus bminus p₀ u hδ outgoing incoming P
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,p₀),h0,P.properties.2.1⟩
  have hc : (C.zeroHomeomorph q).val = centre := moving_centre_readout hQ W s p b
    Kplus Kminus bplus bminus p₀ u P h0 C
  have hs : ContDiffOn ℝ ∞ P.sectionMap N :=
    P.properties.1.mono fun _ hx ↦ ⟨(hSub hx).1, mem_univ _⟩
  have hFred := nativeSectionChosen_geometricDerivative_isFredholm hQ W s p b
    Kplus Kminus bplus bminus p₀ u P
  have hOn := (choiceAt p₀ u).choose_spec.2.2.2.2 ht
  obtain ⟨U,hU,B,hB,hThin,hTest⟩ := C.local_regular_parameters q hs hFred hOn
  rw [hc] at hU
  have hPos := (isOpen_positiveNativeCarrier Fam Lo Hi input.val output.val).mem_nhds
    (x := centre) ht
  refine ⟨_,inter_mem hU hPos,B,hB,hThin,?_⟩
  intro z hz hAvoid
  have hp : 0 < z.val.1.1 := hz.2
  exact ⟨p₀,u,fun h ↦ False.elim (hp.ne' h),fun _ ↦ ht,
    N,h0,hSub,C,hTest z hz.1 hAvoid⟩

/-- The state operator is already onto at the retained identity member,
so the operator including the real direction is onto for every c. -/
theorem moving_face_regular (ht : p₀.1 = 0) : Reg centre := by
  let P := chooseP p₀ u
  obtain ⟨N,h0,hSub,C,_⟩ := moving_original_zero_chart hQ W s p b
    Kplus Kminus bplus bminus p₀ u hδ outgoing incoming P
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,p₀),h0,P.properties.2.1⟩
  have hc : (C.zeroHomeomorph q).val = centre := moving_centre_readout hQ W s p b
    Kplus Kminus bplus bminus p₀ u P h0 C
  refine ⟨p₀,u,fun _ ↦ rfl,fun h ↦ h,N,h0,hSub,C,q,hc,rfl,rfl,?_,?_,rfl,?_⟩
  · exact hc ▸ C.map_readout q
  · exact nativeSectionChosen_geometricDerivative_isFredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u P
  · exact geometric_onto_of_state P.properties.2.2.2.1.differentiableAt
      ((choiceAt p₀ u).choose_spec.2.2.2.1 ht)

end JainFirst.Unconditional.RelativeParameterRegularity
