module

public import JainFirst.Validation.OriginalCompactFiniteNeckCertifiedHasIndex
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Unconditional.FixedContinuationChain.CompactRepresentative
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound
public import JainFirst.Unconditional.FixedContinuationChain.CompactChain
public import JainFirst.Unconditional.CompactCompositionInverse.Weights
import all JainFirst.Validation.OriginalCompactHeldTorusMeasuredRow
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
# State-index debit for the original compact relative comparison

One based comparison, its literal two ordered fixed members, one relative
parameter, one weight, and its two physical branes.  A finite row records
either the original centred Fredholm packet or the actual represented zero
of an original regular chart.  The certified comparison frame is used only
to calculate the index of that same packet.  The signed class is taken
from the represented strip, not from an unrelated solution.

The other four possible row kinds are the public fixed and autonomous
levels. An arbitrary nonempty string is allowed; the same complete paths
and their linearized flows must agree at every junction. No extraction,
surjectivity of the finite state block, or vanishing of the debit is used.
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

open CategoryTheory
open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.CompactCompositionInverse (Weights)
open scoped unitInterval

local instance matchedBasedNeckLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance matchedBasedNeckStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy
open RetainedCompactSectionConstruction
open JainFirst.Unconditional.ContinuationActualIndexAttachment

variable {Edge : Type} [Fintype Edge]
local notation "Target" => (Dart Edge → UnitSphere)
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => (Dart Edge → R²)
local notation "Parameter" => ℝ × HilbertParameters
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)

variable (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br c : HilbertParameters) (δ : ℝ)
  {L₀ L₁ : Set (Dart Edge → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)

local notation "Fam" => (fun b : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst b) (Prod.snd b))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₀)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₁)
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "labels" => stripLabels low.support high.support
local notation "Cl" => PolygonClass (TopCat.of Target) labels

/-- In the first branch the actual state derivative is evaluated at the
centre. In the second it is evaluated at the supplied zero of the same
section, after freezing both parameters. Neither branch postulates the
index formula or an equality between indices at different points. -/
def BasedFiniteLevel (left right : Key) (S : Cl) (k : ℤ) : Prop :=
  ∃ (τ : ℝ) (i o : HamiltonianChord A L₀ L₁)
    (w : ContinuationStrip (Fam (τ,c)) (Lo (τ,c)) (Hi (τ,c)) i.val o.val),
    left = endKey A o.val ∧ right = endKey A i.val ∧
    S = signedSquareClass labels false true w.map
      (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
      (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t)) ∧
  ∃ (r : Parameter)
    (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br r j₀ j₁ u δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    ((r = (τ,c) ∧ u.map = w.map ∧ P.linearization.IsFredholm ∧
      k = (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (y,r)) 0).index) ∨
    (∃ (N : Set ((StripW1p δ P.reference.planes 4) × Parameter)),
      N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1 ∧
      ∃ (C : OriginalZeroChart (nativeTime Fam Lo Hi i.val o.val)
        (nativeParameter Fam Lo Hi i.val o.val) (nativeMap Fam Lo Hi i.val o.val)
        P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
          P.reference.tube.map x.1) N),
        C.RegularAt (P.linearization.index + 1) (nativePoint Fam Lo Hi i.val o.val (τ,c) w) ∧
        ∃ q : {x : (StripW1p δ P.reference.planes 4) × Parameter // x ∈ N ∧ P.sectionMap x = 0},
          (C.zeroHomeomorph q).val = nativePoint Fam Lo Hi i.val o.val (τ,c) w ∧
          k = (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
            P.sectionMap (y,(τ,c))) q.val.1).index))

/-- Relative measured row at the original state index.  The two spectral
receipts are for the same outer datum A, not the inner datum B. -/
theorem represents_based_finite [Nonempty (Dart Edge)]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high L₀ L₁ δ)
    {left right : Key} {S : Cl} {k : ℤ}
    (h : BasedFiniteLevel low high Qf Qr bf br c δ hl hh left right S k) :
    Represents low high left right S k := by
  obtain ⟨τ,i,o,w,rfl,rfl,rfl,r,j₀,j₁,u,P,hj₀,hj₁,hr⟩ := h
  obtain ⟨x,hx,hm,hk⟩ :
      ∃ x ∈ P.reference.tube.region,
        P.reference.tube.map x = w.map ∧ k = P.linearization.index := by
    rcases hr with ⟨_,hmap,_,hi⟩ | ⟨N,hN,C,hz,q,hq,hi⟩
    · obtain ⟨_,_,_,hd,_⟩ := P.nativeSection
      rw [hd.fderiv] at hi
      exact ⟨0,P.reference.tube.zero_mem_region,P.reference.map_zero.trans hmap,hi⟩
    obtain ⟨q',hq',_,hm',hs⟩ :=
      compact_finite_neck_state_index_lower_bound low high Qf Qr bf br δ L₀ L₁ i o
        τ c w r j₀ j₁ u P N hN C hz
    have hqq : q' = q := C.zeroHomeomorph.injective (Subtype.ext (hq'.trans hq.symm))
    subst q'
    exact ⟨q.val.1,(hN q.property.1).1,hm',hi.trans hs.2.2.2.2.2.1⟩
  have hIndex : HasIndex low high A A i.val o.val u.map P.linearization.index := by
    let _ : IsManifold low.model ∞ low.carrier := h₀.1
    let _ : IsManifold high.model ∞ high.carrier := h₁.1
    obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := hw.1 i
    obtain ⟨gapMinus,hWeightMinus,hSpecMinus⟩ := hw.1 o
    have hLowBrane := matchedTorusCentre_brane low j₀ hj₀
    have hHighBrane := matchedTorusCentre_brane high j₁ hj₁
    have hLowRange : range ⇑j₀ = L₀ :=
      (congrArg (fun f : low.carrier → Target ↦ Set.range f) hj₀).trans hl
    have hHighRange : range ⇑j₁ = L₁ :=
      (congrArg (fun f : high.carrier → Target ↦ Set.range f) hj₁).trans hh
    let input' : HamiltonianChord A (range j₀) (range j₁) :=
      ⟨i.val, hLowRange.symm ▸ i.property.1,
        hHighRange.symm ▸ i.property.2.1, i.property.2.2⟩
    let output' : HamiltonianChord A (range j₀) (range j₁) :=
      ⟨o.val, hLowRange.symm ▸ o.property.1,
        hHighRange.symm ▸ o.property.2.1, o.property.2.2⟩
    have hJets : EndpointEndJets A (range j₀) (range j₁) δ := by
      rw [hLowRange,hHighRange]
      intro K lower upper input output out s₀ he hL hU v g hg
      exact hw.2 out (s₀ := s₀) he hL hU v g hg
    have hEnd := compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br r hJets
      (input := input') (output := output') u
    have hSpecPlus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input' gapPlus := by
      rw [hLowBrane, hHighBrane]
      exact hSpecPlus
    have hSpecMinus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output' gapMinus := by
      rw [hLowBrane, hHighBrane]
      exact hSpecMinus
    have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model
        (j₀ : low.carrier → Target) := by
      rw [hj₀]
      exact h₀.2.1
    have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model
        (j₁ : high.carrier → Target) := by
      rw [hj₁]
      exact h₁.2.1
    obtain ⟨cert,P',hRef,_⟩ :=
      exists_retainedCompactSectionConstruction_with_certifiedGeometry
        (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := r)
        (j₀ := j₀) (j₁ := j₁) (u := u) hWeightPlus.1.le hEnd
    obtain ⟨hFred',hAttached⟩ :=
      finiteNeck_certified_hasIndex
        (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := r)
        hLow' hHigh' input' output' u P' cert hRef
        hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd
    rw [hLowBrane,hHighBrane] at hAttached
    let physical (X : FixedSphereProductReadout j₀ j₁ u δ (|r.1| + 2)) :
        PhysicalReadout incl X.tube (CompactReadoutFeature (Dart Edge)) :=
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
      (selectedCompactRelativeData Qf Qr bf br r.1 r.2)
      (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate u
      P'.reference.map_zero P.reference.map_zero hTrace hWeightPlus.1.le
      (L := P'.linearization) (L' := P.linearization) hState' hState hFred'
    rw [hComparison]
    exact hAttached
  have hL : range ⇑j₀ = low.support :=
    congrArg (fun f : low.carrier → Target ↦ Set.range f) hj₀
  have hU : range ⇑j₁ = high.support :=
    congrArg (fun f : high.carrier → Target ↦ Set.range f) hj₁
  have hc₀ (t) : u.map (t,chordStart) ∈ low.support := hL.subset (u.atLower t)
  have hc₁ (t) : u.map (t,chordFinish) ∈ high.support := hU.subset (u.atUpper t)
  have hw₀ (t) : w.map (t,chordStart) ∈ low.support :=
    hl.symm.subset (w.atLower t)
  have hw₁ (t) : w.map (t,chordFinish) ∈ high.support := hh.symm.subset (w.atUpper t)
  have hcls := signedSquareClass_eq_of_regional_native_readout P.reference.tube
    (lo := fun _ ↦ range j₀) (hi := fun _ ↦ range j₁)
    (low := low.support) (high := high.support) (fun _ ↦ hL.subset) (fun _ ↦ hU.subset)
    P.reference.ends P.compact_sides hx P.reference.map_zero hm hc₀ hc₁ hw₀ hw₁
  have hrow := JainFirst.Unconditional.FixedContinuationChain.Compact.of_index
    low high A A i.val o.val u.map hc₀ hc₁
    u.atOutput u.atInput hIndex
  rw [hcls] at hrow
  rw [hk]
  exact hrow

/-- The signed Maslov debit for any matched physical string of this one
based trip.  No row is evaluated at a newly chosen parameter or weight.
At each junction the key contains the entire chord and linearized flow.
The cap identity is simultaneous for every fixed reference assignment. -/
theorem compact_relative_matched_index [Nonempty (Dart Edge)]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high L₀ L₁ δ)
    {Zf Zr : Type}
    [NormedAddCommGroup Zf] [NormedSpace ℝ Zf] [ProperSpace Zf]
    [NormedAddCommGroup Zr] [NormedSpace ℝ Zr] [ProperSpace Zr]
    {N : ℕ} {o i : Key} {left right : Fin (N+1) → Key}
    {S : Cl} {T : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : left 0 = o) (hi : right (Fin.last N) = i)
    (hm : ∀ t : Fin N, right t.castSucc = left t.succ)
    (hu : BasedFiniteLevel low high Qf Qr bf br c δ hl hh o i S k)
    (hv : ∀ t,
       BasedFiniteLevel low high Qf Qr bf br c δ hl hh (left t) (right t) (T t) (l t) ∨
       FixedLevel (Z := Zf) low high Qf.family bf δ hl hh (left t) (right t) (T t) (l t) ∨
       FixedLevel (Z := Zr) low high Qr.family br δ hl hh (left t) (right t) (T t) (l t) ∨
       AutonomousLevel low high δ hl hh A (left t) (right t) (T t) (l t) ∨
       AutonomousLevel low high δ hl hh B (left t) (right t) (T t) (l t)) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
      Z.val = S - ∑ t, T t ∧
      (∀ cap : Key → Cl, Z.val =
        (S + cap i - cap o) - ∑ t, (T t + cap (right t) - cap (left t))) ∧
      k - ∑ t, l t = compactMaslov low high h₀ h₁ Z := by
  refine matched_indices_with_caps low high h₀ h₁ ho hi hm
    (represents_based_finite low high Qf Qr bf br c δ hl hh h₀ h₁ hw hu) ?_
  intro t
  rcases hv t with h | h | h | h | h
  · exact represents_based_finite low high Qf Qr bf br c δ hl hh h₀ h₁ hw h
  · exact represents_fixed (Z := Zf) low high Qf.family bf δ hl hh h
  · exact represents_fixed (Z := Zr) low high Qr.family br δ hl hh h
  · exact represents_autonomous low high δ hl hh A h
  · exact represents_autonomous low high δ hl hh B h

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.represents_based_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.represents_based_finite

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.compact_relative_matched_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.compact_relative_matched_index
