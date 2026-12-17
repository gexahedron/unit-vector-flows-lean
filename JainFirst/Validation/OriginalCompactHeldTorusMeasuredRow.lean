module

public import JainFirst.Validation.OriginalCompactFiniteNeckCertifiedHasIndex
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Unconditional.FixedContinuationChain.CompactRepresentative
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.ParametricTransversality
public import TauCeti.Analysis.Fredholm.Stabilization
public import TauCeti.Analysis.Fredholm.Parametric
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet

/-!
# Measured index on the represented finite torus homotopy strip

The certificate at the supplied centre calibrates its original state
operator by comparison at that same native solution. The represented
zero can have different neck and parameter from the centre. We remove
the real column at that zero, and retain its signed labelled square and
both complete outer flows. No auxiliary parameter is selected.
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
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 1024

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.FixedContinuationChain.Compact

local instance matchedTorusNeckLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance matchedTorusNeckStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy
open RetainedCompactSectionConstruction
open JainFirst.Unconditional.ContinuationActualIndexAttachment

section Branes

variable {Edge : Type} [Fintype Edge]

local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)

private theorem matchedTorusCentre_brane (L : BraneData Model Target)
    (j : SmoothEmbedding L.model Model ∞ L.carrier Target)
    (hj : (j : L.carrier → Target) = L.embedding) :
    cobordismFixedBoundary_embeddingBrane j = L := by
  cases L
  simp only [cobordismFixedBoundary_embeddingBrane,hj]

end Branes

/-- Remove the real neck column. The base operator is not assumed onto. -/
private theorem matchedTorusNeck_remove_real {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : X × ℝ →L[ℝ] Y} {k : ℤ} (hD : D.IsFredholm) (hi : D.index = k + 1) :
    (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).IsFredholm ∧
    (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).index = k := by
  let I := ContinuousLinearMap.id ℝ X
  let S := ContinuousLinearMap.inl ℝ X ℝ
  let R := I.coprod (0 : ℝ →L[ℝ] X)
  have hI : I.IsFredholm := ContinuousLinearMap.IsFredholm.id
  have hR : R.IsFredholm := hI.coprod_of_finiteDimensional (0 : ℝ →L[ℝ] X)
  have hRS : R.comp S = I := by
    apply ContinuousLinearMap.ext
    intro x
    change x + (0 : X) = x
    exact add_zero x
  have hS : S.IsFredholm := by
    apply hR.comp_iff_right.mp
    rw [hRS]
    exact hI
  have hRI : R.index = I.index + 1 := by
    have := hI.finite_ker
    have := hI.finite_coker
    simpa [R] using I.index_coprod (0 : ℝ →L[ℝ] X)
  have hRSidx : (R.comp S).index = R.index + S.index := by
    simpa only [ContinuousLinearMap.index_def] using hR.index_comp hS
  have hsum : I.index = R.index + S.index :=
    (congrArg ContinuousLinearMap.index hRS.symm).trans hRSidx
  have hDSidx : (D.comp S).index = D.index + S.index := by
    simpa only [ContinuousLinearMap.index_def] using hD.index_comp hS
  refine ⟨hD.comp hS, ?_⟩
  change (D.comp S).index = k
  rw [hDSidx]
  omega

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "Target" => Dart E → UnitSphere
local notation "Model" => sphereProductModel (Dart E)
local notation "Fibre" => Dart E → R²
local notation "Parameter" => ℝ × HilbertParameters
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

variable (edge : E) (s : {t : Finset E // edge ∉ t})
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (p : HilbertParameters)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P₀ : OrdinaryStageFamily G φ axes F aL)

local notation "HeldStage" => (insert edge (Subtype.val s))
local notation "Torus" => (nativeStageBrane HeldStage)
local notation "OuterData" => (P₀.data HeldStage)

variable (IW : CompactContinuationFamily (E := E)
    (P₀.data (insert edge (Subtype.val s))) (Q.data p (endIndex edge (Subtype.val s) 2)))
  (RW : CompactContinuationFamily (E := E)
    (Q.data p (endIndex edge (Subtype.val s) 2)) (P₀.data (insert edge (Subtype.val s))))
  (bt bt' : HilbertParameters) (δ : ℝ)
  (i o : mixedStageChord G (P₀.data (insert edge (Subtype.val s))) (insert edge (Subtype.val s)))

local notation "Fam" => (fun b : Parameter ↦
  selectedCompactRelativeData IW RW bt bt' (Prod.fst b) (Prod.snd b))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ G.vertexConstraint)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ edgeStage HeldStage)

/-- The measured representative is read at the calibrated centre, but
its signed class and the index on the right are those of the represented
torus solution. The two end keys keep the complete chord paths and their
entire linearized flows for the inserted ordinary stage. -/
theorem torus_held_calibrated_finite_neck_represents
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    (c : HilbertParameters × HilbertParameters × HilbertParameters) (τ : ℝ)
    (w : ContinuationStrip (Fam (τ,c.2.2)) (Lo (τ,c.2.2)) (Hi (τ,c.2.2)) i.val o.val)
    (r : Parameter)
    (j₀ : SmoothEmbedding (Vertex).model Model ∞ (Vertex).carrier Target)
    (j₁ : SmoothEmbedding (Torus).model Model ∞ (Torus).carrier Target)
    (u : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction IW RW bt bt' r j₀ j₁ u δ)
    (hj₀ : (j₀ : (Vertex).carrier → Target) = (Vertex).embedding)
    (hj₁ : (j₁ : (Torus).carrier → Target) = (Torus).embedding)
    (N : Set ((StripW1p δ P.reference.planes 4) × Parameter))
    (hN : N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1)
    (C : OriginalZeroChart (nativeTime Fam Lo Hi i.val o.val)
      (nativeParameter Fam Lo Hi i.val o.val) (nativeMap Fam Lo Hi i.val o.val)
      P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
        P.reference.tube.map x.1) N)
    (hz : C.RegularAt (P.linearization.index + 1) (nativePoint Fam Lo Hi i.val o.val (τ,c.2.2) w)) :
    ∃ q : {x : (StripW1p δ P.reference.planes 4) × Parameter // x ∈ N ∧ P.sectionMap x = 0},
      (C.zeroHomeomorph q).val = nativePoint Fam Lo Hi i.val o.val (τ,c.2.2) w ∧
      q.val.2 = (τ,c.2.2) ∧ P.reference.tube.map q.val.1 = w.map ∧
      let L : StripW1p δ P.reference.planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
          P.sectionMap (y,(τ,c.2.2))) q.val.1
      L.IsFredholm ∧ L.index = P.linearization.index ∧
        Represents Vertex Torus (endKey OuterData o.val) (endKey OuterData i.val)
          (signedSquareClass (stripLabels (Vertex).support (Torus).support) false true w.map
            (fun t ↦ (graphBranes_support G φ Floer.V2.Label.vertex).symm.subset (w.atLower t))
            (fun t ↦ (nativeStageBrane_support HeldStage).symm.subset (w.atUpper t))) L.index := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  have hIndex : HasIndex Vertex Torus OuterData OuterData i.val o.val u.map
      P.linearization.index := by
    let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
    let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
    let _ : (Torus).model.Boundaryless := inferInstanceAs (nativeStageModel HeldStage).Boundaryless
    let _ : IsManifold (Torus).model ∞ (Torus).carrier := (nativeStageBrane_valid HeldStage).1
    obtain ⟨gPlus, hWeightPlus, hSPlus⟩ :=
      ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight HeldStage
        (ordinaryStage_is_base_or_height_of_chord G φ P₀ HeldStage i) i
    obtain ⟨gMinus, hWeightMinus, hSMinus⟩ :=
      ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight HeldStage
        (ordinaryStage_is_base_or_height_of_chord G φ P₀ HeldStage o) o
    have hLowBrane := matchedTorusCentre_brane Vertex j₀ hj₀
    have hHighBrane := matchedTorusCentre_brane Torus j₁ hj₁
    have hLowRange : range ⇑j₀ = G.vertexConstraint :=
      (congrArg (fun f : (Vertex).carrier → Target ↦ Set.range f) hj₀).trans
        (graphBranes_support G φ Floer.V2.Label.vertex)
    have hHighRange : range ⇑j₁ = edgeStage HeldStage :=
      (congrArg (fun f : (Torus).carrier → Target ↦ Set.range f) hj₁).trans
        (nativeStageBrane_support HeldStage)
    let input' : HamiltonianChord OuterData (range j₀) (range j₁) :=
      ⟨i.val, hLowRange.symm ▸ i.property.1,
        hHighRange.symm ▸ i.property.2.1, i.property.2.2⟩
    let output' : HamiltonianChord OuterData (range j₀) (range j₁) :=
      ⟨o.val, hLowRange.symm ▸ o.property.1,
        hHighRange.symm ▸ o.property.2.1, o.property.2.2⟩
    have hJets : EndpointEndJets OuterData (range j₀) (range j₁) δ := by
      rw [hLowRange,hHighRange]
      exact ordinaryEndpointEndJets G φ P₀ HeldStage hWeight
    have hEnd := compactRelative_fullEndJets_of_endpointSupplier IW RW bt bt' r hJets
      (input := input') (output := output') u
    have hSpecPlus' : EndSpectralRealization OuterData (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow OuterData 0) input' gPlus := by
      rw [hLowBrane, hHighBrane]
      exact hSPlus
    have hSpecMinus' : EndSpectralRealization OuterData (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow OuterData 0) output' gMinus := by
      rw [hLowBrane, hHighBrane]
      exact hSMinus
    have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding (Vertex).model
        (j₀ : (Vertex).carrier → Target) := by
      rw [hj₀]
      exact (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1
    have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding (Torus).model
        (j₁ : (Torus).carrier → Target) := by
      rw [hj₁]
      exact (nativeStageBrane_valid HeldStage).2.1
    obtain ⟨cert,P',hRef,_⟩ :=
      exists_retainedCompactSectionConstruction_with_certifiedGeometry
        (Qf := IW) (Qr := RW) (bf := bt) (br := bt') (p₀ := r)
        (j₀ := j₀) (j₁ := j₁) (u := u) hWeightPlus.1.le hEnd
    obtain ⟨hFred',hAttached⟩ :=
      finiteNeck_certified_hasIndex
        (Qf := IW) (Qr := RW) (bf := bt) (br := bt') (p₀ := r)
        hLow' hHigh' input' output' u P' cert hRef
        hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd
    rw [hLowBrane,hHighBrane] at hAttached
    let physical (X : FixedSphereProductReadout j₀ j₁ u δ (|r.1| + 2)) :
        PhysicalReadout incl X.tube (CompactReadoutFeature (Dart E)) :=
      ⟨X.feature,X.feature_smooth,X.readout,X.readout_smooth,X.readout_eq,
        X.background,X.background_jet,fun b hb ↦
          (X.coefficientDomain
            (show (b,(0 : Fibre)) ∈ X.backgroundDomain ×ˢ Metric.ball 0 X.tube.radius from
              ⟨X.background_mem hb,Metric.mem_ball_self X.tube.radius_pos⟩)).1⟩
    have hTrace : SameTraces P'.reference.tube P.reference.tube := by
      intro z
      constructor
      · intro a
        have h := P.reference.lower_tangent 0 P.reference.tube.zero_mem_core z a
        have h' := P'.reference.lower_tangent 0 P'.reference.tube.zero_mem_core z a
        rw [P.reference.map_zero] at h
        rw [P'.reference.map_zero] at h'
        exact h'.trans h.symm
      intro a
      have h := P.reference.upper_tangent 0 P.reference.tube.zero_mem_core z a
      have h' := P'.reference.upper_tangent 0 P'.reference.tube.zero_mem_core z a
      rw [P.reference.map_zero] at h
      rw [P'.reference.map_zero] at h'
      exact h'.trans h.symm
    obtain ⟨_,_,_,_,_,hState,_⟩ := P.nativeSection
    obtain ⟨_,_,_,_,_,hState',_⟩ := P'.nativeSection
    obtain ⟨_,hComparison⟩ := physicalFrame_index (physical P'.reference) (physical P.reference)
      (selectedCompactRelativeData IW RW bt bt' r.1 r.2)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u
      P'.reference.map_zero P.reference.map_zero hTrace hWeightPlus.1.le
      (L := P'.linearization) (L' := P.linearization) hState' hState hFred'
    rw [hComparison]
    exact hAttached
  let b : Parameter := (τ,c.2.2)
  obtain ⟨q,hq,ht,hc,hmap,hreg⟩ := hz
  have hp : b = q.val.2 := Prod.ext ht hc
  have hm : w.map = P.reference.tube.map q.val.1 := hmap
  have ha := hN q.property.1
  obtain ⟨_,hs,_,_⟩ := P.nativeSection
  have hsN : ContDiffOn ℝ ∞ P.sectionMap N :=
    hs.mono fun _ hx ↦ ⟨(hN hx).1,mem_univ _⟩
  have hd : DifferentiableAt ℝ P.sectionMap q.val :=
    (hsN.contDiffAt (C.sourceDomain_open.mem_nhds q.property.1)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ P.sectionMap (q.val.1,b) := by
    rw [hp]
    exact hd
  let g : (StripW1p δ P.reference.planes 4) × ℝ → StripLp (E := Fibre) 4 :=
    fun x ↦ P.sectionMap (x.1,(x.2,b.2))
  have hj : DifferentiableAt ℝ
      (fun x : StripW1p δ P.reference.planes 4 × ℝ ↦ (x.1,(x.2,b.2))) (q.val.1,b.1) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const b.2))
  have hg : DifferentiableAt ℝ g (q.val.1,b.1) := hd'.comp (q.val.1,b.1) hj
  have heq : fderiv ℝ (fun y ↦ P.sectionMap (y,b)) q.val.1 =
      (fderiv ℝ g (q.val.1,b.1)).comp (ContinuousLinearMap.inl ℝ (StripW1p δ P.reference.planes 4) ℝ) :=
    JainFirst.fderiv_fixedParameter (f := g) (x := q.val.1) (p := b.1) hg
  have hF : (fderiv ℝ g (q.val.1,b.1)).IsFredholm := hreg.1
  have hI : (fderiv ℝ g (q.val.1,b.1)).index = P.linearization.index + 1 := hreg.2.1
  have hState := matchedTorusNeck_remove_real hF hI
  rw [← heq] at hState
  refine ⟨q,hq,hp.symm,hm.symm,hState.1,hState.2,?_⟩
  have hL : range ⇑j₀ = (Vertex).support :=
    congrArg (fun f : (Vertex).carrier → Target ↦ Set.range f) hj₀
  have hU : range ⇑j₁ = (Torus).support :=
    congrArg (fun f : (Torus).carrier → Target ↦ Set.range f) hj₁
  have hc₀ (t) : u.map (t,chordStart) ∈ (Vertex).support := hL.subset (u.atLower t)
  have hc₁ (t) : u.map (t,chordFinish) ∈ (Torus).support := hU.subset (u.atUpper t)
  have hw₀ (t) : w.map (t,chordStart) ∈ (Vertex).support :=
    (graphBranes_support G φ Floer.V2.Label.vertex).symm.subset (w.atLower t)
  have hw₁ (t) : w.map (t,chordFinish) ∈ (Torus).support :=
    (nativeStageBrane_support HeldStage).symm.subset (w.atUpper t)
  have hcls := signedSquareClass_eq_of_regional_native_readout P.reference.tube
    (lo := fun _ ↦ range j₀) (hi := fun _ ↦ range j₁)
    (low := (Vertex).support) (high := (Torus).support) (fun _ ↦ hL.subset) (fun _ ↦ hU.subset)
    P.reference.ends P.compact_sides ha.1 P.reference.map_zero hm.symm hc₀ hc₁ hw₀ hw₁
  have hrow := JainFirst.Unconditional.FixedContinuationChain.Compact.of_index
    Vertex Torus OuterData OuterData i.val o.val u.map hc₀ hc₁
    u.atOutput u.atInput hIndex
  rw [hcls, ← hState.2] at hrow
  exact hrow

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.torus_held_calibrated_finite_neck_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torus_held_calibrated_finite_neck_represents

end JainFirst.Unconditional.RelativeParameterRegularity
