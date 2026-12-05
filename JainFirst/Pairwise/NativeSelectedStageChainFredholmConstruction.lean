module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
import all JainFirst.Floer.StripDomain

/-!
# Actual coherent absolute indices of the original retained proper-stage sections

Every original retained section is read in its own already selected physical
transport, at exactly the retained weight. Shared actual chord charts provide
one prescribed modal correction per full chord. The original boundary frames
are then normalized by a common chordwise physical comparison. This constructs
the absolute index formula and matching full endpoint frames simultaneously;
neither is supplied as a provider or inferred from energy.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "H" => EuclideanSpace ℂ (Fin (dimension (E := E) + 1))
local notation "UGroup" => Matrix.unitaryGroup (Fin (dimension (E := E) + 1)) ℂ
local notation "End" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "U" axes:max u:max => MixedStageCompatibleCoreMap.straightened
  (MixedStageCompatibleCoreMap.ofStrip G u) axes

local instance retainedChainConstructionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual retained operator has one absolute boundary-angle formula whose
endpoint terms depend only on the full original chord. The supplied physical
frames are simultaneously normalized on all common chord faces. -/
theorem exists_retainedReadouts
    {axes : Dt → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E}
    (hs : HeightStage G stage) :
    ∃ q : mixedStageChord G (family.data stage) stage → Fin (dimension (E := E) + 1) → ℝ,
    ∃ R : ∀ (i o : mixedStageChord G (family.data stage) stage)
      (u : Strip (family.data stage) i o),
      BoundaryReadout G φ axes u (selectedSection G φ family hw hs.1 u).frame,
      (∀ (i o : mixedStageChord G (family.data stage) stage)
        (u : Strip (family.data stage) i o),
        ((selectedSection G φ family hw hs.1 u).linearization.index : ℝ) * (2 * Real.pi) =
          ((∑ j, (⌊-q o j / Real.pi⌋ - ⌊-q i j / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
            (R i o u).angle - 2 * (∑ j, q i j) + 2 * ∑ j, q o j) ∧
      ∀ (i o : mixedStageChord G (family.data stage) stage) (u : Strip (family.data stage) i o)
        (i' o' : mixedStageChord G (family.data stage) stage) (v : Strip (family.data stage) i' o')
        (d d' : Bool), (if d then i else o) = (if d' then i' else o') → ∀ y : Fibre,
        stripUnitaryComplexFrame ((R i o u).axial (mixedStageRelativeEdge d)) ((R i o u).coords y) =
          stripUnitaryComplexFrame ((R i' o' v).axial (mixedStageRelativeEdge d'))
            ((R i' o' v).coords (modelComparison
              (selectedSection G φ family hw hs.1 u).frame
              (selectedSection G φ family hw hs.1 v).frame (End d) (End d') y)) := by
  classical
  obtain ⟨edge, _⟩ := Finset.nonempty_iff_ne_empty.mpr hs.1
  let : Nonempty E := ⟨edge⟩
  let : Nonempty Dt := inferInstance
  let A := family.data stage
  have hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian := family.height stage hs
  let T (i o : mixedStageChord G A stage) (u : Strip A i o) :=
    (selectedSection G φ family hw hs.1 u).frame
  have hCert (i o : mixedStageChord G A stage) (u : Strip A i o) :
      ∀ j, SphereStripCertifiedTails (stripSphereCoordinate (U axes u) j) ((T i o u).coords j).matrix := by
    apply (T i o u).certifiedTails_of_constantEnds (fun d ↦ (if d then i else o).val chordStart)
    exact mixedStageRelativeStraightenedEnds G axes u hH
  obtain ⟨c, ψ, hModels⟩ := exists_chordModels G φ family hw hs
  choose ε hδε κ hκ hData using hModels
  choose e hp hDim he heΩ hΩ hComp hLag hQLag hProj hTrans hInv hDecay
    using fun (i o : mixedStageChord G A stage) (u : Strip A i o) ↦
      hData i o u (T i o u) (hCert i o u)
  let reading (i o : mixedStageChord G A stage) (u : Strip A i o) (d : Bool) :
      ChordReading G c ψ (dimension (E := E)) (if d then i else o) :=
    { map := U axes u
      frame := T i o u
      coords := e i o u
      side := d
      point_eq := mixedStageRelativeStraightenedEnds G axes u hH d stripTransportMidpoint
      point_mem := hp i o u d
      complex := he i o u
      symplectic := heΩ i o u
      lagrangian := hQLag i o u d }
  obtain ⟨q, hq⟩ := exists_chordAngles G c ψ (dimension (E := E))
  obtain ⟨B, hB⟩ := exists_chordUnitaryNormalization G c ψ (dimension (E := E))
  choose Z L K hZ _hL _hK hFactor using
    fun (i o : mixedStageChord G A stage) (u : Strip A i o) (d : Bool) ↦
      hq (if d then i else o) (reading i o u d)
  have hPhase (i o : mixedStageChord G A stage) (u : Strip A i o) :
      ∃ (F : Bool → I → H ≃L[ℂ] H)
        (hF : ∀ b : Bool, Continuous fun t ↦ (F b t : H →L[ℂ] H)),
        (∀ (b : Bool) (s : ℝ), (realSubspace (Fin (dimension (E := E) + 1))).map
          ((F b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
            (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) (T i o u) b s).map
              (e i o u).toLinearMap) ∧
        ((selectedSection G φ family hw hs.1 u).linearization.index : ℝ) * (2 * Real.pi) =
          ((∑ j, (⌊-q o j / Real.pi⌋ - ⌊-q i j / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
            complexBoundaryAngle F hF - 2 * (∑ j, q i j) + 2 * ∑ j, q o j := by
    let C := selectedSection G φ family hw hs.1 u
    have hC : C.FredholmRound := selectedSection_fredholm G φ family hw hs.1 u
    let Je := stripEuclideanPrincipal (dimension (E := E) + 1)
    let P' (b : Bool) (s : ℝ) :=
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) (T i o u) b s).map (e i o u).toLinearMap
    let Q (d b : Bool) := (reading i o u d).plane b
    let Ω := (modelSymplecticForm (U axes u)).transport (e i o u).toLinearEquiv
    have he' (y : Fibre) : (e i o u) (modelStructure (u := U axes u) y) = Je (e i o u y) :=
      (he i o u y).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
    have hEquiv := stripConstantPrincipal_properties_of_constantFibreEquiv (e i o u)
      (modelStructure (u := U axes u)) Je he' δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) (T i o u)) 4
    have hFred := hC.2.2
    have hJ := mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes (core u)
    change (stripConstantPrincipal
      (mixedStageCompatibleCoreSpatialReferenceComplex G axes (core u)).toLinearMap.toContinuousLinearMap
      δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) (T i o u)) 4).IsFredholm at hFred
    rw [hJ] at hFred
    have M : StripEuclideanEndModel Ω δ P' Q :=
      ⟨hLag i o u, hProj i o u, κ i o, hκ i o, hDecay i o u, hEquiv.1.mp hFred⟩
    obtain ⟨F, hF, hFP, hFI⟩ := JainFirst.Unconditional.CrossBlock.StripEuclideanEndModel.exists_prescribedBoundaryAngle
      (hΩ i o u) (hComp i o u) M (hQLag i o u) hw.1.le (hδε i o)
      (hInv i o u) (fun b d ↦ Z i o u d b) (L i o u) (K i o u)
      (fun d ↦ q (if d then i else o)) (fun b d ↦ hZ i o u d b) (hFactor i o u)
    refine ⟨F, hF, hFP, ?_⟩
    have hIndex : C.linearization.index = (stripConstantPrincipal Je δ P' 4).index := by
      refine hC.2.1.trans ?_
      dsimp only [CompletedPhysicalSection.roundModel]
      rw [hJ]
      exact hEquiv.2.1.symm
    rw [show (selectedSection G φ family hw hs.1 u).linearization.index =
      (stripConstantPrincipal Je δ P' 4).index from hIndex]
    exact hFI
  choose F hF hFP hIndex using hPhase
  choose axial hAxial using fun (i o : mixedStageChord G A stage) (u : Strip A i o) ↦
    exists_compactAxialGauge (fun d ↦ B (if d then i else o) (reading i o u d))
  let R (i o : mixedStageChord G A stage) (u : Strip A i o) :
      BoundaryReadout G φ axes u (T i o u) :=
    { coords := e i o u
      complex := he i o u
      symplectic := heΩ i o u
      axial := axial i o u
      boundary := axialBoundaryFrames (F i o u) (axial i o u)
      continuous_boundary := continuous_axialBoundaryFrames (F i o u) (hF i o u) (axial i o u)
      plane := fun b s ↦ by
        rw [axialBoundaryFrames_plane, hFP i o u b s] }
  refine ⟨q, R, ?_, ?_⟩
  · intro i o u
    have hAngle : (R i o u).angle = complexBoundaryAngle (F i o u) (hF i o u) :=
      complexBoundaryAngle_axial (F i o u) (hF i o u) (axial i o u)
    rw [hAngle]
    exact hIndex i o u
  · intro i o u i' o' v d d' hSame y
    have hCoherent {x x' : mixedStageChord G A stage}
        (R₀ : ChordReading G c ψ (dimension (E := E)) x)
        (R₁ : ChordReading G c ψ (dimension (E := E)) x') (hx : x = x') :
        stripUnitaryComplexFrame (B x R₀) (R₀.coords y) =
          stripUnitaryComplexFrame (B x' R₁) (R₁.coords
            (modelComparison R₀.frame R₁.frame (End R₀.side) (End R₁.side) y)) := by
      subst x'
      exact hB x R₀ R₁ y
    change stripUnitaryComplexFrame (axial i o u (mixedStageRelativeEdge d)) (e i o u y) =
      stripUnitaryComplexFrame (axial i' o' v (mixedStageRelativeEdge d'))
        (e i' o' v (modelComparison (T i o u) (T i' o' v) (End d) (End d') y))
    have hEndAxial (i o : mixedStageChord G A stage) (u : Strip A i o) (d : Bool) :
        axial i o u (mixedStageRelativeEdge d) = B (if d then i else o) (reading i o u d) := by
      have hEdge : mixedStageRelativeEdge d = (if d then (1 : I) else 0) := by
        cases d <;> apply Subtype.ext <;> norm_num [mixedStageRelativeEdge, chordStart, chordFinish]
      rw [hEdge]
      exact hAxial i o u d
    rw [hEndAxial i o u d, hEndAxial i' o' v d']
    exact hCoherent (reading i o u d) (reading i' o' v d') hSame

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
