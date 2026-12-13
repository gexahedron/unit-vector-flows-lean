module

public import JainFirst.Validation.OriginalCompactMeasuredOneIsolation
public import JainFirst.Floer.IsolatedStripCore
import JainFirst.Validation.OriginalCompactIdentityFaceConverse
import JainFirst.Unconditional.CompactRelativeEnergy.Energy
import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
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
import all TauCeti.Analysis.Fredholm.LevelSet.Basic
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Isolated native orbits have the represented compact index one

At the fixed identity parameter a neighbourhood of the actual state
zero embeds openly into the kernel. If the native quotient point is
isolated, the same neighbourhood embeds into the translation line.
Invariance of dimension gives the upper bound; the index-zero theorem
rules out the only smaller possibility for a nonstationary strip.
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
  JainFirst.Unconditional.RelativeIdentityRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 400000

/-- Both embeddings use the same neighbourhood. In particular the
fixed parameter is not being treated as an open joint domain. -/
private theorem fixed_readout_dimension_le_one
    {X Y Λ M K : Type} [TopologicalSpace X] [Zero X] [Zero Y]
    [TopologicalSpace Λ] [TopologicalSpace M]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (p : Λ) (f : X × Λ → Y) (g : X → M) (native : Λ × M → Prop)
    {N : Set (X × Λ)} {O : Set (Λ × M)}
    (hN : IsOpen N) (h0 : ((0 : X),p) ∈ N) (hz : f (0,p) = 0)
    (e : {x : X × Λ // x ∈ N ∧ f x = 0} ≃ₜ {y : Λ × M // y ∈ O ∧ native y})
    (he : ∀ x, (e x).val = (x.val.2, g x.val.1))
    (chart : OpenPartialHomeomorph {x : X // f (x,p) = 0} K)
    (hbase : (⟨0,hz⟩ : {x : X // f (x,p) = 0}) ∈ chart.source)
    (γ : ℝ → M) (hγ : IsEmbedding γ)
    (hnear : ∀ᶠ m in 𝓝 (g 0), native (p,m) → m ∈ range γ) :
    Module.finrank ℝ K ≤ 1 := by
  let B := {x : X // f (x,p) = 0}
  let E := {b : B | (b.val,p) ∈ N}
  have hE : IsOpen E := hN.preimage
    (show Continuous (fun b : B ↦ (b.val,p)) from continuous_subtype_val.prodMk continuous_const)
  let a₀ : E := ⟨⟨0,hz⟩,h0⟩
  let Z := {x : X × Λ // x ∈ N ∧ f x = 0}
  let up : E → Z := fun a ↦ ⟨(a.val.val,p),a.property,a.val.property⟩
  have hup : IsEmbedding up := by
    have hc : Continuous up := by
      have hpair : Continuous (fun a : E ↦ (a.val.val,p)) :=
        (continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const
      exact hpair.subtype_mk (fun a : E ↦ (up a).property)
    have hj : Continuous (fun z : Z ↦ z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    apply IsEmbedding.of_comp hc hj
    exact (show IsEmbedding (Subtype.val : B → X) from .subtypeVal).comp
      (show IsEmbedding (Subtype.val : E → B) from .subtypeVal)
  let read : E → M := fun a ↦ (e (up a)).val.2
  have hp (a : E) : (e (up a)).val = (p,read a) :=
    by
      have hfst := congrArg Prod.fst (he (up a))
      exact Prod.ext hfst rfl
  have hr : IsEmbedding read := by
    have hc : Continuous read :=
      continuous_snd.comp (continuous_subtype_val.comp (e.continuous.comp hup.continuous))
    apply IsEmbedding.of_comp hc
      (show Continuous (fun m : M ↦ (p,m)) from continuous_const.prodMk continuous_id)
    have hEq : (fun m : M ↦ (p,m)) ∘ read = Subtype.val ∘ e ∘ up :=
      funext fun a ↦ (hp a).symm
    rw [hEq]
    exact IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hup)
  have hread₀ : read a₀ = g 0 := congrArg Prod.snd (he (up a₀))
  rw [← hread₀] at hnear
  have hpre : read ⁻¹' range γ ∈ 𝓝 a₀ := by
    filter_upwards [(hr.continuous.tendsto a₀).eventually hnear] with a ha
    apply ha
    rw [← hp a]
    exact (e (up a)).property.2
  have hdom : (Subtype.val : E → B) ⁻¹' chart.source ∈ 𝓝 a₀ :=
    (chart.open_source.preimage continuous_subtype_val).mem_nhds hbase
  obtain ⟨V,hsub,hV,hv⟩ := mem_nhds_iff.mp (inter_mem hpre hdom)
  let _ : Nonempty V := ⟨⟨a₀,hv⟩⟩
  let j : V → chart.source := fun a ↦ ⟨a.val.val,(hsub a.property).2⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp j chart.open_source.isOpenEmbedding_subtypeVal
    exact hE.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  let k : V → range γ := fun a ↦ ⟨read a.val,(hsub a.property).1⟩
  have hk : IsEmbedding k := by
    apply (show IsEmbedding (Subtype.val : range γ → M) from .subtypeVal).of_comp_iff.mp
    exact hr.comp (show IsEmbedding (Subtype.val : V → E) from .subtypeVal)
  have hK := chart.isOpenEmbedding_restrict.comp hj
  have hR := hγ.toHomeomorph.symm.isEmbedding.comp hk
  simpa only [Module.finrank_self] using hK.finrank_le_of_isEmbedding hR

attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}
local notation "Param" => (ℝ × HilbertParameters)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Target" => (Dart E → UnitSphere)

private theorem shift_embedding {i o : R.Outer} (v : Strip R.base i o)
    (hn : v.Nonstationary) :
    IsEmbedding (fun a : ℝ ↦ compactStripShift a v.map) := by
  let γ := fun a : ℝ ↦ compactStripShift a v.map
  have hc : Continuous γ :=
    continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)
  have hinj : Injective γ := by
    intro a b hab
    change compactStripShift a v.map = compactStripShift b v.map at hab
    have h : compactStripShift (a-b) v.map = v.map := by
      rw [sub_eq_add_neg,add_comm a,compactStripShift_add,hab,
        ← compactStripShift_add,neg_add_cancel,compactStripShift_zero]
    exact sub_eq_zero.mp ((v.compactStripShift_eq_self_iff hn (a-b)).1 h)
  apply IsEmbedding.mk' γ hinj
  intro a
  refine le_antisymm ?_ (hc.tendsto a).le_comap
  intro S hS
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨d,hd,hbound⟩ := (v.longitudinalShift a).exists_dist_compactStripShift_ge
    (v.longitudinalShift_nonstationary hn a) hε
  rw [v.longitudinalShift_map a] at hbound
  refine mem_comap.mpr ⟨Metric.ball (γ a) d,Metric.ball_mem_nhds _ hd,?_⟩
  intro b hb
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq]
  apply lt_of_not_ge
  intro h
  have hh := hbound (b-a) h
  rw [← compactStripShift_add,sub_add_cancel] at hh
  exact not_lt_of_ge hh (show dist (γ b) (γ a) < d from hb)

/-- The quotient is only defined on nonstationary strips. Keep a
specific pair of distinct probes to put every nearby native solution
back in that same domain before invoking singleton openness. -/
private theorem nearby_identity_translates {i o : R.Outer} (v : Strip R.base i o)
    (hn : v.Nonstationary)
    (hiso : IsOpen ({stripPoint R.base i o ⟨v,hn⟩} : Set (StripModuli i o))) :
    ∀ᶠ m in 𝓝 v.map, (∃ w : CompactEndResidual.Relative R 0 i o, w.map = m) →
      m ∈ range (fun t : ℝ ↦ compactStripShift t v.map) := by
  let A := {a : Strip R.base i o // a.Nonstationary}
  let a₀ : A := ⟨v,hn⟩
  let read : A → C(Square,Target) := fun a ↦ a.val.map
  have hind : IsInducing read := by
    have hi : IsInducing (fun a : Strip R.base i o ↦ a.map) := ⟨rfl⟩
    exact hi.comp (show IsInducing (Subtype.val : A → Strip R.base i o) from ⟨rfl⟩)
  have hopen := hiso.preimage (isQuotientMap_stripPoint R.base i o).continuous
  obtain ⟨V,hV,he⟩ := hind.isOpen_iff.mp hopen
  have hv : v.map ∈ V := by
    change a₀ ∈ read ⁻¹' V
    rw [he]
    exact rfl
  have hn' := hn
  obtain ⟨s,t,r,hne⟩ := hn'
  have hsep : IsOpen {m : C(Square,Target) |
      m (stripParameter s,r) ≠ m (stripParameter t,r)} :=
    isOpen_ne_fun (continuous_eval_const (stripParameter s,r))
      (continuous_eval_const (stripParameter t,r))
  have hd : R.datum 0 = Floer.ContinuationData.ofStripData R.base :=
    selectedCompactRelativeData_identity R.forward R.reverse R.bf R.br R.c
  have hsep₀ : {m : C(Square,Target) | m (stripParameter s,r) ≠ m (stripParameter t,r)} ∈
      𝓝 v.map := hsep.mem_nhds hne
  filter_upwards [hV.mem_nhds hv,hsep₀] with m hm hneq
  intro h
  unfold CompactEndResidual.Relative at h
  rw [hd] at h
  obtain ⟨w,rfl⟩ := h
  let b := identityToStrip (input := i) (output := o) w
  let a : A := ⟨b,s,t,r,hneq⟩
  have hq : stripPoint R.base i o a = stripPoint R.base i o a₀ := by
    have ha : a ∈ read ⁻¹' V := hm
    rw [he] at ha
    exact ha
  have hrel : (stripTranslation i o).r a a₀ := Quotient.exact hq
  obtain ⟨l,hl⟩ := hrel
  refine ⟨l,compactStripMap_ext ?_⟩
  intro x y
  exact (compactStripShift_finite l v.map x y).trans (hl x y).symm

/-- The index is represented at the exact original nonstationary
strip, even when its native quotient class was the source of the
isolation information. -/
theorem compact_measured_one_of_isolated [Nonempty (Dart E)]
    (hs : Supplied R δ) {i o : R.Outer}
    (hId : ∀ w : CompactEndResidual.Relative R 0 i o,
      CompactIdentityRegularAt R.transverse.low R.transverse.high R.forward R.reverse
        R.bf R.br (0,R.c) δ R.lower R.upper w.map i.val o.val)
    (v : Strip R.base i o) (hn : v.Nonstationary)
    (hiso : IsOpen ({stripPoint R.base i o ⟨v,hn⟩} : Set (StripModuli i o))) :
    MeasuredAt R i o v.toContinuation 1 := by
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
  obtain ⟨w,hw,hback⟩ : ∃ w : CompactEndResidual.Relative R 0 i o, w.map = v.map ∧
      (MeasuredAt R i o w 1 → MeasuredAt R i o v.toContinuation 1) := by
    unfold CompactEndResidual.Relative
    rw [hd]
    exact ⟨v.toContinuation,rfl,id⟩
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,hChart,hon⟩ := hId w
  let f := fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,R.c))
  let D := fderiv ℝ f 0
  have hLev := CompactRelativeEnergy.measured_level R.transverse.low R.transverse.high
    R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
    i o 0 w D.index ⟨(0,R.c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  have hne : D.index ≠ 0 := by
    intro h
    rw [h] at hLev
    obtain ⟨_,hstat⟩ := compact_identity_stationary_of_measured_zero
      (i := i) (o := o) R.transverse.low R.transverse.high
      R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
      h₀ h₁ hs.2.2.1.1 w (hId w) hLev
    obtain ⟨s,t,r,hprop⟩ := hn
    apply hprop
    rw [← hw]
    exact (hstat (stripParameter s,r)).trans (hstat (stripParameter t,r)).symm
  obtain ⟨_,hSmooth,hZero,hD,_⟩ := P.nativeSection
  let _ : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  have hDiff : ContDiffOn ℝ ∞ f P.reference.tube.region :=
    hSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  have heq : D = P.linearization := hD.fderiv
  have hFred : D.IsFredholm := by rw [heq]; exact hF
  have hderiv : HasFDerivAt f D 0 := by rw [heq]; exact hD
  have hstrict : HasStrictFDerivAt f D 0 :=
    (hDiff.contDiffAt (P.reference.tube.region_isOpen.mem_nhds
      P.reference.tube.zero_mem_region)).hasStrictFDerivAt hderiv (by simp)
  have honto : D.range = ⊤ := LinearMap.range_eq_top.mpr hon
  let hker := hFred.closedComplemented_ker
  let chart := levelSetChart hstrict honto hker hZero
  obtain ⟨N,O,hN,h0,_,_,_,e,he⟩ := hChart
  let native := fun y : Param × C(Square,Target) ↦
    ∃ b : ContinuationStrip (selectedCompactRelativeData R.forward R.reverse R.bf R.br
      y.1.1 y.1.2) (fun _ ↦ R.lower) (fun _ ↦ R.upper) i.val o.val, b.map = y.2
  have hclose : ∀ᶠ m in 𝓝 (P.reference.tube.map 0), native ((0,R.c),m) →
      m ∈ range (fun t : ℝ ↦ compactStripShift t v.map) := by
    rw [P.reference.map_zero,hu,hw]
    exact nearby_identity_translates (R := R) v hn hiso
  have hle : Module.finrank ℝ D.ker ≤ 1 :=
    fixed_readout_dimension_le_one ((0,R.c) : Param) P.sectionMap P.reference.tube.map
      native hN h0 hZero e he chart (mem_levelSetChart_source hstrict honto hker hZero)
      _ (shift_embedding (R := R) v hn) hclose
  have hk : D.index = 1 := by
    rw [D.index_of_surjective hon] at hne ⊢
    omega
  apply hback
  rw [← hk]
  exact represents_based_finite R.transverse.low R.transverse.high R.forward R.reverse
    R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support h₀ h₁ hs.2.2.1.1 hLev

/-- Count the same quotient points: the representative witness is in
Prop, not an extra summation variable. Both directions preserve q. -/
def compact_isolated_equiv_measured_one [Nonempty (Dart E)]
    (hs : Supplied R δ) (i o : R.Outer)
    (hId : ∀ w : CompactEndResidual.Relative R 0 i o,
      CompactIdentityRegularAt R.transverse.low R.transverse.high R.forward R.reverse
        R.bf R.br (0,R.c) δ R.lower R.upper w.map i.val o.val) :
    SplitProduct.IsolatedStrip i o ≃
      {q : StripModuli i o // ∃ a : {v : Strip R.base i o // v.Nonstationary},
        stripPoint R.base i o a = q ∧ MeasuredAt R i o a.val.toContinuation 1} :=
  Equiv.subtypeEquivRight fun q ↦ by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Quotient.exists_rep q
      have he : stripPoint R.base i o a = q := ha
      refine ⟨a,he,compact_measured_one_of_isolated hs hId a.val a.property ?_⟩
      rw [he]
      exact h
    · rintro ⟨a,rfl,hk⟩
      exact compact_measured_one_isolated hs hId a.val a.property hk

end JainFirst.Unconditional.CompactEndInverse

/-- info: 'JainFirst.Unconditional.CompactEndInverse.compact_measured_one_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndInverse.compact_measured_one_of_isolated

/-- info: 'JainFirst.Unconditional.CompactEndInverse.compact_isolated_equiv_measured_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndInverse.compact_isolated_equiv_measured_one
