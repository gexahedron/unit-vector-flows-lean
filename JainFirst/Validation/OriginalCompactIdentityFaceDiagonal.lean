module

public import JainFirst.Validation.OriginalCompactRelativeMatchedIndex
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Floer.HamiltonianStationaryClassCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SimplexEdgeCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# The diagonal of the original compact identity face

Take the literal chord strip at neck zero. Its integral labelled class
vanishes. Using the very same measured row twice gives k − (k + k) = 0
with the two full end keys unchanged. The count is of native solutions,
not of the choices of a Fredholm packet or of a translation orbit.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData JainFirst.Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.CompactCompositionInverse (Weights)
open JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.ContinuationBoundaryWeights (compactPhysicalClassWeight)
open JainFirst.Unconditional.AutonomousContinuationWeights.Compact (physical_stationary)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14800000
set_option synthInstance.maxSize 1024

attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Model" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
variable {A B : StripData (sphereProductForm (Dart E))}

/-- A state-index predicate on the given native solution, at zero neck
and the same relative parameter. The quantifier over actual charts is
inside the predicate, not part of the carrier of the count. -/
def CompactIdentityCentreIndex
    (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters) (δ : ℝ)
    {L₀ L₁ : Set (Dart E → UnitSphere)} (i o : HamiltonianChord A L₀ L₁)
    (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val) (k : ℤ) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u.map = w.map ∧ P.linearization.IsFredholm ∧
    k = (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (y,(0,c))) 0).index

/-- Read the very same labelled square, not just its real area. -/
private theorem diagonal_signed_class
    {L₀ L₁ U₀ U₁ : Set (Dart E → UnitSphere)} (hl : U₀ = L₀) (hh : U₁ = L₁)
    (x : HamiltonianChord A L₀ L₁) (m : C(Square, Target))
    (hm : m = (chordStationaryStrip A x).map)
    (hL : ∀ t, m (t,chordStart) ∈ U₀) (hU : ∀ t, m (t,chordFinish) ∈ U₁) :
    signedSquareClass (stripLabels U₀ U₁) false true m hL hU = 0 := by
  subst U₀
  subst U₁
  subst m
  change (chordStationaryStrip A x).polygonClass = 0
  exact chordStationaryStrip_polygonClass_zero A x

/-- Both copies have the same complete path and linearized flow at
both faces. No vanishing of an analytic index is assumed. -/
private theorem diagonal_measured_index
    (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    [Nonempty (Dart E)] [low.model.Boundaryless] [high.model.Boundaryless]
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters) (δ : ℝ)
    {L₀ L₁ : Set (Dart E → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high L₀ L₁ δ)
    (x : HamiltonianChord A L₀ L₁) (k : ℤ)
    (hk : BasedFiniteLevel low high Qf Qr bf br c δ hl hh
      (endKey A x.val) (endKey A x.val) 0 k) : k = 0 := by
  let key := endKey A x.val
  obtain ⟨z,hz,_,h⟩ := compact_relative_matched_index low high Qf Qr bf br c δ
    hl hh h₀ h₁ hw (Zf := ℝ) (Zr := ℝ) (N := 1) (o := key) (i := key)
    (left := fun _ ↦ key) (right := fun _ ↦ key) (S := 0) (T := fun _ ↦ 0)
    (k := k) (l := fun _ ↦ k) rfl rfl (fun _ ↦ rfl) hk (fun _ ↦ Or.inl hk)
  rw [Fin.sum_univ_two,add_zero,sub_zero] at hz
  have hz0 : z = 0 := Subtype.ext hz
  rw [Fin.sum_univ_two,hz0,map_zero] at h
  omega

variable {V K : Type} [DecidableEq E] [Field K]

/-- At the equal supports and equal data the native continuation
is the actual stationary strip. Never pass to a translation quotient. -/
private theorem diagonal_weight
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (small : R < 1 / 8) (edge : E)
    (tag : Finset E × Bool) (f : E → Kˣ)
    {U : Set (Dart E → UnitSphere)} (hU : U = nativeTraceEndUpperSupport hR small edge tag)
    (x : HamiltonianChord A G.vertexConstraint U)
    (D : Floer.ContinuationData (sphereProductForm (Dart E)))
    (hD : D = Floer.ContinuationData.ofStripData A) :
    ∃ w : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) x.val x.val,
      w.map = (chordStationaryStrip A x).map ∧
      compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass = 1 ∧
      ∀ g : HamiltonianChord A G.vertexConstraint U → Kˣ,
        g x * compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass *
          (g x)⁻¹ = 1 := by
  subst U
  subst D
  let v := chordStationaryStrip A x
  have hn : ¬ v.Nonstationary :=
    (SplitProduct.stationaryStrip_iff_not_nonstationary A v).mp
      (chordStationaryStrip_stationary A x)
  refine ⟨v.toContinuation,rfl,?_,?_⟩
  · exact (physical_stationary G φ hR small edge f tag A v hn (fun _ ↦ 1)).2.1
  · intro g
    exact (physical_stationary G φ hR small edge f tag A v hn g).2.2

/-- Inclusion of each prescribed generator in its own zero-neck fibre.
The first index witness is centred on this precise native solution.
The universal clause also covers any retained displaced readout admitted
on these same keys and class. The actual installed weight, and each
common choice of cap gauge at the chord, give the unit coefficient. -/
theorem compact_identity_diagonal
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (small : R < 1 / 8) (edge : E)
    (tag : Finset E × Bool) (f : E → Kˣ)
    (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters) (δ : ℝ)
    {U : Set (Dart E → UnitSphere)} (hU : U = nativeTraceEndUpperSupport hR small edge tag)
    (hl : low.support = G.vertexConstraint) (hh : high.support = U)
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high G.vertexConstraint U δ)
    (x : HamiltonianChord A G.vertexConstraint U)
    (hReg : ∀ w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) x.val x.val,
      CompactIdentityRegularAt low high Qf Qr bf br (0,c) δ G.vertexConstraint U w.map
        x.val x.val) :
    ∃ w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) x.val x.val,
      w.map = (chordStationaryStrip A x).map ∧
      CompactIdentityCentreIndex low high Qf Qr bf br c δ x x w 0 ∧
      (∀ k : ℤ, BasedFiniteLevel low high Qf Qr bf br c δ hl hh
        (endKey A x.val) (endKey A x.val)
        (signedSquareClass (stripLabels low.support high.support) false true w.map
          (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
          (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))) k → k = 0) ∧
      compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass = 1 ∧
      ∀ g : HamiltonianChord A G.vertexConstraint U → Kˣ,
        g x * compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass *
          (g x)⁻¹ = 1 := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  obtain ⟨w,hm,hWeight,hGauge⟩ := diagonal_weight G φ hR small edge tag f hU x _
    (selectedCompactRelativeData_identity Qf Qr bf br c)
  let S := signedSquareClass (stripLabels low.support high.support) false true w.map
    (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
    (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))
  have hS : S = 0 := diagonal_signed_class hl hh x w.map hm
    (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
    (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))
  have hk (k : ℤ) (h : BasedFiniteLevel low high Qf Qr bf br c δ hl hh
      (endKey A x.val) (endKey A x.val) S k) : k = 0 := by
    rw [hS] at h
    exact diagonal_measured_index low high Qf Qr bf br c δ hl hh h₀ h₁ hw x k h
  refine ⟨w,hm,?_,hk,hWeight,hGauge⟩
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,_,_⟩ := hReg w
  let k := (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
    P.sectionMap (y,(0,c))) 0).index
  have hk0 : k = 0 :=
    hk k ⟨0,x,x,w,rfl,rfl,rfl,(0,c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  exact ⟨j₀,j₁,u,P,hj₀,hj₁,hu,hF,hk0.symm⟩

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.compact_identity_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.compact_identity_diagonal
