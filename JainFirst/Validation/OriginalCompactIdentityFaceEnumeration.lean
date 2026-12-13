module

public import JainFirst.Validation.OriginalCompactIdentityFaceConverse
public import JainFirst.Validation.OriginalCompactIdentityFaceDiagonal
public import JainFirst.Validation.OriginalCompactRelativeMatchedIndex
public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# The three compact identity faces

Count native solutions, not representatives of a translation quotient or
choices of a zero chart. The set counted is cut out by the actual state
derivative at the fixed pair of parameters. The same membership test works
with every admissible measured readout on the given full keys and square.
The sums in the coefficient field are evaluated before and after a common
change of reference at the complete chords.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction Classical ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.CompactCompositionInverse (Endpoint)
open JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.ContinuationBoundaryWeights (compactPhysicalClassWeight)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

section Count

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Model" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
variable {A B : StripData (sphereProductForm (Dart E))}

private theorem native_identity_map_injective
    {D : Floer.ContinuationData (sphereProductForm (Dart E))}
    {L U : ChordInterval → Set (Dart E → UnitSphere)} {i o : C(ChordInterval, Target)}
    (u v : ContinuationStrip D L U i o) (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem native_identity_class_zero
    {L U : Set (Dart E → UnitSphere)} (i : HamiltonianChord A L U)
    {D : Floer.ContinuationData (sphereProductForm (Dart E))}
    (hD : D = Floer.ContinuationData.ofStripData A)
    (w : ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U) i.val i.val)
    (hw : w.map = (chordStationaryStrip A i).map) : w.polygonClass = 0 := by
  subst D
  have he := native_identity_map_injective w (chordStationaryStrip A i).toContinuation hw
  rw [he, Strip.toContinuation_polygonClass, chordStationaryStrip_polygonClass_zero]

variable {V K : Type} [DecidableEq E] [Field K]

/-- Entry by entry on the finite full-chord carrier: the set consists of
all native zero-neck solutions with state index zero, with no duplication
by chart or proof witnesses. Both weighted sums are over this same set. -/
def CompactIdentityCount
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (small : R < 1 / 8) (edge : E)
    (tag : Finset E × Bool) (f : E → Kˣ)
    (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters) (δ : ℝ)
    {U : Set (Dart E → UnitSphere)} (hU : U = nativeTraceEndUpperSupport hR small edge tag)
    (hl : low.support = G.vertexConstraint) (hh : high.support = U) : Prop :=
  Finite (HamiltonianChord A G.vertexConstraint U) ∧
  ∀ i o : HamiltonianChord A G.vertexConstraint U,
    ∃ s : Finset (ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val o.val),
      (∀ w, w ∈ s ↔ CompactIdentityCentreIndex low high Qf Qr bf br c δ i o w 0) ∧
      (∀ w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
        (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val o.val, ∀ k : ℤ,
        BasedFiniteLevel low high Qf Qr bf br c δ hl hh (endKey A o.val) (endKey A i.val)
          (signedSquareClass (stripLabels low.support high.support) false true w.map
            (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
            (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))) k →
          (w ∈ s ↔ k = 0)) ∧
      (∀ w ∈ s, i = o ∧ (∀ z : Square, w.map z = i.val z.2) ∧
        w.polygonClass = 0 ∧
        compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass = 1 ∧
        ∀ g : HamiltonianChord A G.vertexConstraint U → Kˣ,
          g o * compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass *
            (g i)⁻¹ = 1) ∧
      s.card = (if i = o then 1 else 0) ∧
      (∑ w ∈ s, (compactPhysicalClassWeight G φ hR small edge tag f hU w.polygonClass : K)) =
        (if i = o then 1 else 0) ∧
      ∀ g : HamiltonianChord A G.vertexConstraint U → Kˣ,
        (∑ w ∈ s, ((g o * compactPhysicalClassWeight G φ hR small edge tag f hU
          w.polygonClass * (g i)⁻¹ : Kˣ) : K)) = (if i = o then 1 else 0)

private theorem enumerate_native_identity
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
    (hEndpoint : Endpoint A low high G.vertexConstraint U δ)
    (hReg : ∀ i o : HamiltonianChord A G.vertexConstraint U,
      ∀ w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
        (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val o.val,
        CompactIdentityRegularAt low high Qf Qr bf br (0,c) δ G.vertexConstraint U w.map
          i.val o.val) :
    CompactIdentityCount G φ hR small edge tag f low high Qf Qr bf br c δ hU hl hh := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  refine ⟨hEndpoint.2,?_⟩
  intro i o
  have stationary (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val o.val)
      (hm : BasedFiniteLevel low high Qf Qr bf br c δ hl hh
        (endKey A o.val) (endKey A i.val)
        (signedSquareClass (stripLabels low.support high.support) false true w.map
          (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
          (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))) 0) :
      i = o ∧ ∀ z : Square, w.map z = i.val z.2 :=
    compact_identity_stationary_of_measured_zero (i := i) (o := o) low high Qf Qr bf br
      c δ hl hh h₀ h₁ hEndpoint.1 w (hReg i o w) hm
  have fromCentre (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val o.val)
      (hw : CompactIdentityCentreIndex low high Qf Qr bf br c δ i o w 0) :
      i = o ∧ ∀ z : Square, w.map z = i.val z.2 := by
    obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,hF,hk⟩ := hw
    exact stationary w ⟨0,i,o,w,rfl,rfl,rfl,(0,c),j₀,j₁,u,P,hj₀,hj₁,
      Or.inl ⟨rfl,hu,hF,hk⟩⟩
  by_cases e : i = o
  · subst o
    obtain ⟨v,hv,hIndex,hMeasured,hWeight,hGauge⟩ :=
      compact_identity_diagonal G φ hR small edge tag f low high Qf Qr bf br c δ
        hU hl hh h₀ h₁ hEndpoint.1 i (hReg i i)
    have hMap : ∀ z : Square, v.map z = i.val z.2 := (fromCentre v hIndex).2
    have sameNative (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
        (fun _ ↦ G.vertexConstraint) (fun _ ↦ U) i.val i.val)
        (hw : ∀ z : Square, w.map z = i.val z.2) : w = v :=
      native_identity_map_injective w v (ContinuousMap.ext fun z ↦ (hw z).trans (hMap z).symm)
    refine ⟨{v},?_,?_,?_,?_,?_,?_⟩
    · intro w
      rw [Finset.mem_singleton]
      constructor
      · intro he
        subst w
        exact hIndex
      · exact fun hw ↦ sameNative w (fromCentre w hw).2
    · intro w k h
      rw [Finset.mem_singleton]
      constructor
      · intro he
        subst w
        exact hMeasured k h
      · intro hk
        subst k
        exact sameNative w (stationary w h).2
    · intro w hw
      have he := Finset.mem_singleton.mp hw
      subst w
      exact ⟨rfl,hMap,native_identity_class_zero i
        (selectedCompactRelativeData_identity Qf Qr bf br c) v hv,hWeight,hGauge⟩
    · rw [Finset.card_singleton,ite_eq_left rfl]
    · rw [Finset.sum_singleton,hWeight,Units.val_one,ite_eq_left rfl]
    · intro g
      rw [Finset.sum_singleton,hGauge g,Units.val_one,ite_eq_left rfl]
  · refine ⟨∅,?_,?_,?_,?_,?_,?_⟩
    · intro w
      exact iff_of_false (by simp) (fun hw ↦ e (fromCentre w hw).1)
    · intro w k h
      refine iff_of_false (by simp) ?_
      intro hk
      subst k
      exact e (stationary w h).1
    · intro w hw
      simp at hw
    · rw [Finset.card_empty,ite_eq_right e]
    · rw [Finset.sum_empty,ite_eq_right e]
    · intro g
      rw [Finset.sum_empty,ite_eq_right e]

end Count

section Graph

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.CompactCompositionInverse (selected_endpoint ordinary_endpoint)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (stage : {s : Finset E // edge ∉ s})
    (RU : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 1)) (P₀.data stage.val))
    (IU : CompactContinuationFamily (E := E)
      (P₀.data stage.val) (Q.data p (endIndex edge stage.val 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 0)) (imageDatum G φ edge hR P₀ stage.val))
    (IO : CompactContinuationFamily (E := E)
      (imageDatum G φ edge hR P₀ stage.val) (Q.data p (endIndex edge stage.val 0)))
    (IW : CompactContinuationFamily (E := E)
      (P₀.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P₀.data (insert edge stage.val)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 2)

local notation "Vertex" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Torus" => nativeStageBrane stage.val

variable {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ)

include hQ hSpec hRate hOrd
/-- The identity face of each of the three required based compact
homotopies, with the original six families and parameters. No regularity
or spectral condition at a newly chosen member is used. -/
theorem selected_compact_identity_face_count
    {K : Type} [Field K] (f : E → Kˣ)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hStage : AllStripsRegular G φ P₀ hw) :
    CompactIdentityCount G φ hR small edge (endIndex edge stage.val 2) f
      Vertex Y₂ RW IW bt' bt c.1 δ
      ((nativeTraceEndStageBrane_support hR small edge (endIndex edge stage.val 2)).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge (endIndex edge stage.val 2)).symm)
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl ∧
    CompactIdentityCount G φ hR small edge (endIndex edge stage.val 0) f
      Vertex Y₀ RO IO bo bo' c.2.1 δ
      ((nativeTraceEndStageBrane_support hR small edge (endIndex edge stage.val 0)).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge (endIndex edge stage.val 0)).symm)
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl ∧
    CompactIdentityCount G φ hR small edge (stage.val,false) f Vertex Torus IU RU bu' bu c.2.2 δ
      (U := edgeStage stage.val) rfl (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageBrane_support stage.val) := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : (Y₂).model.Boundaryless :=
    inferInstanceAs (nativeStageModel (endIndex edge stage.val 2).1).Boundaryless
  let _ : (Y₀).model.Boundaryless :=
    inferInstanceAs (nativeStageModel (endIndex edge stage.val 0).1).Boundaryless
  let _ : (Torus).model.Boundaryless := inferInstanceAs (nativeStageModel stage.val).Boundaryless
  have hs := selected_endpoint G φ edge hQ p hSpec hRate
  have ht := ordinary_endpoint G φ P₀ hOrd stage.val
  have hl := graphBranes_support G φ JainFirst.Floer.V2.Label.vertex
  have hV := Floer.V4.graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex
  refine ⟨?_,?_,?_⟩
  · refine enumerate_native_identity G φ hR small edge (endIndex edge stage.val 2) f
      Vertex Y₂ RW IW bt' bt c.1 δ
      ((nativeTraceEndStageBrane_support hR small edge (endIndex edge stage.val 2)).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge (endIndex edge stage.val 2)).symm)
      hl rfl hV (nativeTraceEndStageBrane_valid hR small edge (endIndex edge stage.val 2))
      (hs (endIndex edge stage.val 2)) ?_
    intro i o w
    exact selected_sphere_identity G φ edge hSpec hRate p (endIndex edge stage.val 2)
      hEnd stage.val 2 rfl RW IW bt' bt (0,c.1) (input := i) (output := o) w rfl
  · refine enumerate_native_identity G φ hR small edge (endIndex edge stage.val 0) f
      Vertex Y₀ RO IO bo bo' c.2.1 δ
      ((nativeTraceEndStageBrane_support hR small edge (endIndex edge stage.val 0)).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge (endIndex edge stage.val 0)).symm)
      hl rfl hV (nativeTraceEndStageBrane_valid hR small edge (endIndex edge stage.val 0))
      (hs (endIndex edge stage.val 0)) ?_
    intro i o w
    exact selected_sphere_identity G φ edge hSpec hRate p (endIndex edge stage.val 0)
      hEnd stage.val 0 rfl RO IO bo bo' (0,c.2.1) (input := i) (output := o) w rfl
  · refine enumerate_native_identity G φ hR small edge (stage.val,false) f
      Vertex Torus IU RU bu' bu c.2.2 δ (U := edgeStage stage.val) rfl
      hl (nativeStageBrane_support stage.val) hV (nativeStageBrane_valid stage.val) ht ?_
    intro i o w
    exact selected_torus_identity G φ P₀ hOrd stage.val hPacket hw hStage IU RU bu' bu
      (0,c.2.2) (input := i) (output := o) w rfl

end Graph

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.selected_compact_identity_face_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.selected_compact_identity_face_count
