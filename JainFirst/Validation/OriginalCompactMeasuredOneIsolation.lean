module

public import JainFirst.Unconditional.CompactEndInverse.Measured
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Native.StripShiftQuotientTopology
import JainFirst.Analysis.NativeCurveLocalFullness
import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
import JainFirst.Floer.StripShiftSeparation
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The actual index-one orbit is isolated in the translation quotient

Freeze both coordinates in the original identity-face chart. Its onto
state derivative has index one by comparison on the very same native
square. Actual translations fill a neighbourhood in this one-dimensional
zero set; the open native projection then isolates the quotient point.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactEndInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuation JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 400000

/-- Read nearby members through the inverse of the original joint chart.
Only their images in the fixed state zero set need a real coordinate. -/
private theorem fixed_readout_full
    {X Y Λ M A : Type} [TopologicalSpace X] [Zero X] [Zero Y]
    [TopologicalSpace Λ] [TopologicalSpace M] [TopologicalSpace A]
    (p : Λ) (f : X × Λ → Y) (g : X → M) (native : Λ × M → Prop)
    {N : Set (X × Λ)} {O : Set (Λ × M)}
    (h0 : ((0 : X),p) ∈ N) (hz : f (0,p) = 0) (hO : IsOpen O)
    (e : {x : X × Λ // x ∈ N ∧ f x = 0} ≃ₜ {y : Λ × M // y ∈ O ∧ native y})
    (he : ∀ x, (e x).val = (x.val.2, g x.val.1))
    (chart : OpenPartialHomeomorph {x : X // f (x,p) = 0} ℝ)
    (hbase : (⟨0,hz⟩ : {x : X // f (x,p) = 0}) ∈ chart.source)
    (read : A → M) (hr : Continuous read) (hn : ∀ a, native (p,read a))
    (γ : ℝ → A) (hc : Continuous γ) (hi : Injective (fun t ↦ read (γ t)))
    (hm : read (γ 0) = g 0) :
    {a : A | ∃ t, read a = read (γ t)} ∈ 𝓝 (γ 0) := by
  let E := {a : A | (p,read a) ∈ O}
  have hE : IsOpen E := hO.preimage
    (show Continuous (fun a : A ↦ (p,read a)) from continuous_const.prodMk hr)
  let Z := {x : X × Λ // x ∈ N ∧ f x = 0}
  let z₀ : Z := ⟨(0,p),h0,hz⟩
  have h₀ : (e z₀).val = (p,read (γ 0)) := (he z₀).trans (Prod.ext rfl hm.symm)
  have ha : γ 0 ∈ E := by
    change (p,read (γ 0)) ∈ O
    rw [← h₀]
    exact (e z₀).property.1
  let lift : E → {y : Λ × M // y ∈ O ∧ native y} :=
    fun a ↦ ⟨(p,read a.val),a.property,hn a.val⟩
  have hl : Continuous lift := by
    have hp : Continuous (fun a : E ↦ (p,read a.val)) :=
      continuous_const.prodMk (hr.comp continuous_subtype_val)
    exact hp.subtype_mk (fun a : E ↦ (lift a).property)
  let y : E → Z := e.symm ∘ lift
  have hy (a : E) : ((y a).val.2,g (y a).val.1) = (p,read a.val) :=
    (he (y a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply (lift a)))
  let state : E → {x : X // f (x,p) = 0} := fun a ↦ ⟨(y a).val.1,by
    have hp : (y a).val.2 = p := congrArg Prod.fst (hy a)
    rw [← hp]
    exact (y a).property.2⟩
  have hs : Continuous state :=
    (continuous_fst.comp (continuous_subtype_val.comp (e.symm.continuous.comp hl))).subtype_mk
      (fun a : E ↦ (state a).property)
  have hread (a : E) : g (state a).val = read a.val := congrArg Prod.snd (hy a)
  let U := γ ⁻¹' E
  let t₀ : U := ⟨0,ha⟩
  let c : U → E := fun t ↦ ⟨γ t.val,t.property⟩
  have hcont : Continuous c := (hc.comp continuous_subtype_val).subtype_mk
    (fun t : U ↦ t.property)
  have hinj : Injective (state ∘ c) := by
    intro a b hab
    apply Subtype.ext
    apply hi
    exact (hread (c a)).symm.trans
      ((congrArg (fun z : {x : X // f (x,p) = 0} ↦ g z.val) hab).trans (hread (c b)))
  have hy₀ : y (c t₀) = z₀ :=
    e.injective ((e.apply_symm_apply (lift (c t₀))).trans (Subtype.ext h₀.symm))
  have hs₀ : state (c t₀) = ⟨0,hz⟩ :=
    Subtype.ext (congrArg (fun z : Z ↦ z.val.1) hy₀)
  have hmem : (state ∘ c) t₀ ∈ chart.source := by
    change state (c t₀) ∈ chart.source
    rw [hs₀]
    exact hbase
  have hfull := JainFirst.Analysis.NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate
    (hE.preimage hc) (hs.comp hcont) hinj t₀ chart hmem (V := univ) univ_mem
  have hnear : {a : E | ∃ t, read a.val = read (γ t)} ∈ 𝓝 (c t₀) := by
    filter_upwards [(hs.tendsto (c t₀)) hfull] with a ha'
    obtain ⟨t,_,ht⟩ := ha'
    refine ⟨t.val,(hread a).symm.trans ?_⟩
    exact (congrArg (fun z : {x : X // f (x,p) = 0} ↦ g z.val) ht.symm).trans (hread (c t))
  apply Filter.mem_of_superset (hE.isOpenMap_subtype_val.image_mem_nhds hnear)
  rintro _ ⟨a,h,rfl⟩
  exact h

attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}
local notation "Param" => (ℝ × HilbertParameters)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Target" => (Dart E → UnitSphere)

/-- Apply to the original orbit of either sign with its full ordered
chords. The measured index is the represented index, not the index of
an independently chosen sliced or cylindrical operator. -/
theorem compact_measured_one_isolated [Nonempty (Dart E)]
    (hs : Supplied R δ) {i o : R.Outer}
    (hId : ∀ w : CompactEndResidual.Relative R 0 i o,
      CompactIdentityRegularAt R.transverse.low R.transverse.high R.forward R.reverse
        R.bf R.br (0,R.c) δ R.lower R.upper w.map i.val o.val)
    (v : Strip R.base i o) (hn : v.Nonstationary)
    (hk : MeasuredAt R i o v.toContinuation 1) :
    IsOpen ({stripPoint R.base i o ⟨v,hn⟩} : Set (StripModuli i o)) := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  have h₀ : R.transverse.low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate :=
    ⟨R.transverse.low_manifold,R.transverse.nondegenerate.1,
      by rw [R.transverse.low_support]; exact hs.1⟩
  have h₁ : R.transverse.high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate :=
    ⟨R.transverse.high_manifold,R.transverse.nondegenerate.2.1,
      by rw [R.transverse.high_support]; exact hs.2.1⟩
  have hd : R.datum 0 = Floer.ContinuationData.ofStripData R.base :=
    selectedCompactRelativeData_identity R.forward R.reverse R.bf R.br R.c
  obtain ⟨w,hw,hwk⟩ : ∃ w : CompactEndResidual.Relative R 0 i o,
      w.map = v.map ∧ MeasuredAt R i o w 1 := by
    unfold CompactEndResidual.Relative
    rw [hd]
    exact ⟨v.toContinuation,rfl,hk⟩
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,hChart,hon⟩ := hId w
  let f := fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,R.c))
  let D := fderiv ℝ f 0
  have hDk : MeasuredAt R i o w D.index :=
    represents_based_finite R.transverse.low R.transverse.high R.forward R.reverse R.bf R.br
      R.c δ R.transverse.low_support R.transverse.high_support h₀ h₁ hs.2.2.1.1
      ⟨0,i,o,w,rfl,rfl,rfl,(0,R.c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  have hOne : D.index = 1 := measured_unique h₀ h₁ i o w hDk hwk
  obtain ⟨_,hSmooth,hZero,hD,_⟩ := P.nativeSection
  let _ : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  have hDiff : ContDiffOn ℝ ∞ f P.reference.tube.region :=
    hSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  have heq : D = P.linearization := hD.fderiv
  have hFred : D.IsFredholm := by rw [heq]; exact hF
  have hderiv : HasFDerivAt f D 0 := by rw [heq]; exact hD
  have hDim : Module.finrank ℝ D.ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hon).2 hOne
  obtain ⟨model⟩ := exists_implicitCurveData f D 0 hZero P.reference.tube.region
    P.reference.tube.region_isOpen P.reference.tube.zero_mem_region hDiff hderiv hFred hon hDim
  obtain ⟨N,O,_,h0,_,hO,_,e,he⟩ := hChart
  let native := fun y : Param × C(Square,Target) ↦
    ∃ b : ContinuationStrip (selectedCompactRelativeData R.forward R.reverse R.bf R.br
      y.1.1 y.1.2) (fun _ ↦ R.lower) (fun _ ↦ R.upper) i.val o.val, b.map = y.2
  let A := {a : Strip R.base i o // a.Nonstationary}
  let a₀ : A := ⟨v,hn⟩
  let read : A → C(Square,Target) := fun a ↦ a.val.map
  let γ : ℝ → A := fun t ↦ shiftNativeStrip R.base i o t a₀
  have hr : Continuous read := by
    have hr' : Continuous (fun a : Strip R.base i o ↦ a.map) := continuous_induced_dom
    exact hr'.comp continuous_subtype_val
  have hv : ∀ a, native ((0,R.c),read a) := by
    intro a
    change ∃ b : CompactEndResidual.Relative R 0 i o, b.map = read a
    unfold CompactEndResidual.Relative
    rw [hd]
    exact ⟨a.val.toContinuation,rfl⟩
  have hc : Continuous γ :=
    (continuous_shiftNativeStrip R.base i o).comp (continuous_id.prodMk continuous_const)
  have hγ (t : ℝ) : read (γ t) = compactStripShift t v.map :=
    shiftNativeStrip_map R.base i o t a₀
  have hi : Injective (fun t ↦ read (γ t)) := by
    intro a b hab
    have hsft : compactStripShift a v.map = compactStripShift b v.map :=
      (hγ a).symm.trans (hab.trans (hγ b))
    have hh : compactStripShift (a-b) v.map = v.map := by
      rw [sub_eq_add_neg,add_comm a,compactStripShift_add,hsft,
        ← compactStripShift_add,neg_add_cancel,compactStripShift_zero]
    exact sub_eq_zero.mp ((v.compactStripShift_eq_self_iff hn (a-b)).1 hh)
  have hm : read (γ 0) = P.reference.tube.map 0 :=
    (hγ 0).trans ((compactStripShift_zero v.map).trans
      (hw.symm.trans (P.reference.map_zero.trans hu).symm))
  have hnear := fixed_readout_full ((0,R.c) : Param) P.sectionMap P.reference.tube.map
    native h0 hZero hO e he model.chart model.center_mem read hr hv γ hc hi hm
  have hγ₀ : γ 0 = a₀ := shiftNativeStrip_zero R.base i o a₀
  rw [hγ₀] at hnear
  let q := stripPoint R.base i o a₀
  have hopen : ({q} : Set (StripModuli i o)) ∈ 𝓝 q := by
    apply Filter.mem_of_superset ((isOpenMap_stripPoint R.base i o).image_mem_nhds hnear)
    rintro _ ⟨a,⟨t,ht⟩,rfl⟩
    change stripPoint R.base i o a = stripPoint R.base i o a₀
    have ha : a.val.map = compactStripShift t a₀.val.map := ht.trans (hγ t)
    refine Quotient.sound ⟨t,fun s r ↦ ?_⟩
    rw [ha,compactStripShift_finite]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have : z = q := hz
  rw [this]
  exact hopen

end JainFirst.Unconditional.CompactEndInverse

/-- info: 'JainFirst.Unconditional.CompactEndInverse.compact_measured_one_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndInverse.compact_measured_one_isolated
