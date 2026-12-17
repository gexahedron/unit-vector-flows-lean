module

public import JainFirst.Unconditional.RelativeParameterRegularity.Global
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.RelativeContinuationUniversal.CompactApplication
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Regularity in the original compact charts

Use the section supplied at the native centre for the whole neighbourhood.
The derivative at a represented solution is taken at its actual zero, with
its relative parameter fixed. At the identity the centre is that solution.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 5400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactParameterStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × HilbertParameters


variable (low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br : HilbertParameters) (δ : ℝ)
  (L₀ L₁ : Set (Dart Edge → UnitSphere))
  (input output : C(ChordInterval, Dart Edge → UnitSphere))

local notation "Fam" => (fun q : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₀)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₁)
local notation "Z" => NativeCarrier Fam Lo Hi input output
local notation "point" => nativePoint Fam Lo Hi input output

/-- Retain the two branes, physical solution, section, geometry and index
of the native chart. Regularity tests its derivative at the given point. -/
def CompactRegularAt (z : Z) : Prop :=
  ∃ (r : Parameter) (v : ContinuationStrip (Fam r) (Lo r) (Hi r) input output),
    (z.val.1.1 = 0 → point r v = z) ∧ (0 < z.val.1.1 → 0 < r.1) ∧
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br r.1 r.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (P : RetainedCompactSectionConstruction Qf Qr bf br r j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = v.map ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    P.linearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, r.2))) (0, r.1)).IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, r.2))) (0, r.1)).index = P.linearization.index + 1 ∧
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × Parameter)), (0,r) ∈ N ∧
      N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1 ∧
      ∃ (C : OriginalZeroChart (nativeTime Fam Lo Hi input output)
        (nativeParameter Fam Lo Hi input output) (nativeMap Fam Lo Hi input output)
        P.sectionMap (fun x ↦ P.reference.tube.map x.1) N),
        C.RegularAt (P.linearization.index + 1) z

local notation "Reg" => CompactRegularAt low high Qf Qr bf br δ L₀ L₁ input output

variable (p₀ : ℝ × HilbertParameters)
  (v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ L₀) (fun _ ↦ L₁) input output)

local notation "centre" => point p₀ v

/-- Local test on the positive part of the neck line. The closed
exceptional set belongs to the original relative parameter space. -/
theorem compact_local_regular_parameters
    (h : OriginalCompactLocalZerosAt low high Qf Qr bf br p₀ δ L₀ L₁ v.map input output)
    (ht : 0 < p₀.1) :
    ∃ U ∈ 𝓝 centre, ∃ B : Set HilbertParameters, IsClosed B ∧ IsNowhereDense B ∧
      ∀ z ∈ U, z.val.1.2 ∉ B → Reg z := by
  obtain ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart,hOn⟩ :=
    OriginalCompactLocalZerosAt.positive_joint h ht
  let State := StripW1p δ P.reference.planes 4
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  obtain ⟨_,hSmooth,hZero,_⟩ := P.nativeSection
  obtain ⟨N,h0,hSub,C,_⟩ := CompactJointZeroChart.original P hChart
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,p₀),h0,hZero⟩
  have hc : (C.zeroHomeomorph q).val = centre := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext (C.time_readout q) (C.parameter_readout q)) ?_
    exact (C.map_readout q).trans (P.reference.map_zero.trans hu)
  have hs : ContDiffOn ℝ ∞ P.sectionMap N :=
    hSmooth.mono fun _ hx ↦ ⟨(hSub hx).1, mem_univ _⟩
  obtain ⟨U,hU,B,hB,hThin,hTest⟩ := C.local_regular_parameters q hs hNeck hOn
  rw [hc] at hU
  have hPos := (isOpen_positiveNativeCarrier Fam Lo Hi input output).mem_nhds
    (x := centre) ht
  refine ⟨_,inter_mem hU hPos,B,hB,hThin,?_⟩
  intro z hz hAvoid
  have hp : 0 < z.val.1.1 := hz.2
  refine ⟨p₀,v,fun h ↦ False.elim (hp.ne' h),fun _ ↦ ht,
    j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,N,h0,hSub,C,?_⟩
  rw [← hIndex]
  exact hTest z hz.1 hAvoid

/-- State surjectivity on this identity chart already gives regularity
of the block including the real direction. -/
theorem compact_face_regular
    (h : CompactIdentityRegularAt low high Qf Qr bf br p₀ δ L₀ L₁ v.map input output) :
    Reg centre := by
  obtain ⟨j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,hChart,hOn⟩ := h
  obtain ⟨_,_,hZero,_,hD,_⟩ := P.nativeSection
  obtain ⟨N,h0,hSub,C,_⟩ := CompactJointZeroChart.original P hChart
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,p₀),h0,hZero⟩
  have hc : (C.zeroHomeomorph q).val = centre := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext (C.time_readout q) (C.parameter_readout q)) ?_
    exact (C.map_readout q).trans (P.reference.map_zero.trans hu)
  refine ⟨p₀,v,fun _ ↦ rfl,fun ht ↦ ht,j₀,j₁,u',P,h₀,h₁,hu,hGeom,hFred,hNeck,hIndex,
    N,h0,hSub,C,q,hc,rfl,rfl,?_,hNeck,hIndex,?_⟩
  · exact hc ▸ C.map_readout q
  · exact geometric_onto_of_state hD.differentiableAt hOn

end Compact
end JainFirst.Unconditional.RelativeParameterRegularity
