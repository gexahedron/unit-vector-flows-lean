module

public import JainFirst.Validation.OriginalCompactRelativeMatchedIndex
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros
public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.SplitProductStripsCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# No nonstationary index-zero strip in a compact identity face

Use the native unquotiented topology. At the same neck and parameter
the inverse function theorem isolates the zero, so its continuous
translation orbit is locally constant. The one-row index debit transfers
a supplied measured index to this centre on the identical full keys
and signed class. No comparison between parameterized indices is made.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.FixedContinuationFiniteness (isolated_regular_zero)
open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData JainFirst.Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.CompactCompositionInverse (Weights)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14800000
set_option synthInstance.maxSize 1024

attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace

/-- The physical curve lies in the original fixed-parameter slice. The
open set on which the state section is injective need not be a domain
of joint injectivity. -/
private theorem fixed_native_curve_at_zero
    {X Y Λ M : Type} [TopologicalSpace X] [Zero X] [Zero Y]
    [TopologicalSpace Λ] [TopologicalSpace M] (p : Λ) (f : X × Λ → Y) (g : X → M)
    (native : Λ × M → Prop) {N : Set (X × Λ)} {O : Set (Λ × M)}
    (h0 : ((0 : X),p) ∈ N) (hz : f (0,p) = 0) (hO : IsOpen O)
    (e : {x : X × Λ // x ∈ N ∧ f x = 0} ≃ₜ {y : Λ × M // y ∈ O ∧ native y})
    (he : ∀ x, (e x).val = (x.val.2, g x.val.1))
    {U : Set X} (hU : IsOpen U) (h0U : (0 : X) ∈ U)
    (hinj : InjOn (fun x : X ↦ f (x,p)) U)
    (γ : ℝ → M) (hc : Continuous γ) (hm : γ 0 = g 0) (hv : ∀ a, native (p,γ a)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), γ a = γ 0 := by
  let Z := {x : X × Λ // x ∈ N ∧ f x = 0}
  let z₀ : Z := ⟨(0,p),h0,hz⟩
  let S : Set Z := (fun x : Z ↦ x.val.1) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_fst.comp continuous_subtype_val)
  have hImage := e.isOpenMap S hS
  rw [isOpen_induced_iff] at hImage
  obtain ⟨V,hV,hPre⟩ := hImage
  have hv0 : (e z₀).val ∈ V := by
    change e z₀ ∈ Subtype.val ⁻¹' V
    rw [hPre]
    exact ⟨z₀,h0U,rfl⟩
  have hbase : (p,γ 0) ∈ O ∩ V := by
    have hz₀ : (e z₀).val = (p,γ 0) := (he z₀).trans (Prod.ext rfl hm.symm)
    rw [← hz₀]
    exact ⟨(e z₀).property.1,hv0⟩
  have hc' : Continuous (fun a : ℝ ↦ (p,γ a)) := continuous_const.prodMk hc
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), (p,γ a) ∈ O ∩ V :=
    (hc'.tendsto 0) ((hO.inter hV).mem_nhds hbase)
  filter_upwards [hNear] with a ha
  let y : {t : Λ × M // t ∈ O ∧ native t} := ⟨(p,γ a),ha.1,hv a⟩
  have hy : y ∈ e '' S := by
    rw [← hPre]
    exact ha.2
  obtain ⟨x,hx,hxy⟩ := hy
  have hr : (x.val.2, g x.val.1) = (p,γ a) :=
    (he x).symm.trans (congrArg Subtype.val hxy)
  have hp : x.val.2 = p := congrArg Prod.fst hr
  have hf : f (x.val.1,p) = 0 := by
    rw [← hp]
    exact x.property.2
  have hxU : x.val.1 ∈ U := hx
  have hstate : x.val.1 = 0 := hinj hxU h0U (hf.trans hz.symm)
  exact (congrArg Prod.snd hr).symm.trans ((congrArg g hstate).trans hm.symm)

variable {Edge : Type} [Fintype Edge]
local notation "Target" => (Dart Edge → UnitSphere)
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Parameter" => ℝ × HilbertParameters
local notation "Square" => ChordInterval × ChordInterval
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)

variable {A B : StripData (sphereProductForm (Dart Edge))}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)} {i o : HamiltonianChord A L₀ L₁}

/-- Equality near the zero translate forces equality at every real
translate. No derivative of the translation action is needed. -/
private theorem stationary_of_nearby_translates (v : Strip A i o)
    (h : ∀ᶠ a in 𝓝 (0 : ℝ), compactStripShift a v.map = v.map) :
    SplitProduct.StationaryStrip A v := by
  have hc : IsLocallyConstant (fun a : ℝ ↦ compactStripShift a v.map) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro s
    have hs : Continuous (fun a : ℝ ↦ a - s) := continuous_id.sub continuous_const
    have ht : Tendsto (fun a : ℝ ↦ a - s) (𝓝 s) (𝓝 0) := by
      simpa only [sub_self] using hs.tendsto s
    filter_upwards [ht.eventually h] with a ha
    change compactStripShift (a - s) v.map = v.map at ha
    calc
      compactStripShift a v.map = compactStripShift (s + (a - s)) v.map := by
        rw [add_comm s,sub_add_cancel]
      _ = compactStripShift s v.map := by rw [compactStripShift_add,ha]
  apply (SplitProduct.stationaryStrip_iff_not_nonstationary A v).2
  rintro ⟨s,t,r,hne⟩
  have he : compactStripShift (t - s) v.map = compactStripShift 0 v.map :=
    hc.apply_eq_of_preconnectedSpace _ _
  have ha := DFunLike.congr_fun he (stripParameter s,r)
  rw [compactStripShift_zero,compactStripShift_finite,add_comm s,sub_add_cancel] at ha
  exact hne ha.symm

/-- The measured row may come from a retained centre or from the actual
displaced zero of the retained regular chart. Only the common fixed
state index is used. The conclusion holds on the full compactified map,
not merely on a quotient, on the interior or at its corners. -/
theorem compact_identity_stationary_of_measured_zero
    (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
    [Nonempty (Dart Edge)] [low.model.Boundaryless] [high.model.Boundaryless]
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters) (δ : ℝ)
    (hl : low.support = L₀) (hh : high.support = L₁)
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high L₀ L₁ δ)
    (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val)
    (hReg : CompactIdentityRegularAt low high Qf Qr bf br (0,c) δ L₀ L₁ w.map i.val o.val)
    (hMeasured : BasedFiniteLevel low high Qf Qr bf br c δ hl hh
      (endKey A o.val) (endKey A i.val)
      (signedSquareClass (stripLabels low.support high.support) false true w.map
        (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
        (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))) 0) :
    i = o ∧ ∀ z : Square, w.map z = i.val z.2 := by
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,hChart,hOnto⟩ := hReg
  let S := signedSquareClass (stripLabels low.support high.support) false true w.map
    (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
    (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))
  let left := endKey A o.val
  let right := endKey A i.val
  let f := fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,c))
  let k := (fderiv ℝ f 0).index
  have hs : BasedFiniteLevel low high Qf Qr bf br c δ hl hh left right S k :=
    ⟨0,i,o,w,rfl,rfl,rfl,(0,c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  obtain ⟨z,hz,_,hk⟩ := compact_relative_matched_index low high Qf Qr bf br c δ
    hl hh h₀ h₁ hw (Zf := ℝ) (Zr := ℝ) (N := 0) (o := left) (i := right)
    (left := fun _ ↦ left) (right := fun _ ↦ right) (S := S) (T := fun _ ↦ S)
    (k := k) (l := fun _ ↦ 0) rfl rfl (fun j ↦ Fin.elim0 j) hs
    (fun _ ↦ Or.inl hMeasured)
  rw [Fin.sum_univ_one,sub_self] at hz
  have hz0 : z = 0 := Subtype.ext hz
  rw [Fin.sum_univ_one,sub_zero,hz0,map_zero] at hk
  obtain ⟨_,hSmooth,hZero,hD,_⟩ := P.nativeSection
  let _ : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  have hDiff : ContDiffOn ℝ ∞ f P.reference.tube.region :=
    hSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  have hFred : (fderiv ℝ f 0).IsFredholm := by
    rw [show fderiv ℝ f 0 = P.linearization from hD.fderiv]
    exact hF
  obtain ⟨U,hU,h0U,hinj⟩ := isolated_regular_zero
    (hDiff.contDiffAt (P.reference.tube.region_isOpen.mem_nhds P.reference.tube.zero_mem_region))
    hFred hOnto hk
  obtain ⟨N,O,_,h0,_,hO,_,e,he⟩ := hChart
  obtain ⟨v,hv⟩ := identity_base_strip (input := i) (output := o)
    (selectedCompactRelativeData_identity Qf Qr bf br c) w
  let native := fun y : Parameter × C(Square,Target) ↦
    ∃ b : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br y.1.1 y.1.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val, b.map = y.2
  let γ := fun a : ℝ ↦ compactStripShift a v.map
  have hc : Continuous γ :=
    continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)
  have hm : γ 0 = P.reference.tube.map 0 :=
    (compactStripShift_zero v.map).trans (hv.symm.trans (P.reference.map_zero.trans hu).symm)
  have hγ : ∀ a, native ((0,c),γ a) := by
    intro a
    change ∃ b : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val, b.map = compactStripShift a v.map
    rw [selectedCompactRelativeData_identity]
    exact ⟨(v.longitudinalShift a).toContinuation,v.longitudinalShift_map a⟩
  have hNear := fixed_native_curve_at_zero ((0,c) : Parameter) P.sectionMap P.reference.tube.map
    native h0 hZero hO e he hU h0U hinj γ hc hm hγ
  have hStat := stationary_of_nearby_translates v
    (hNear.mono fun a ha ↦ ha.trans (compactStripShift_zero v.map))
  exact ⟨(SplitProduct.stationaryStrip_endpoints A v hStat).symm,
    fun y ↦ (DFunLike.congr_fun hv y).trans (hStat y)⟩

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.compact_identity_stationary_of_measured_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.compact_identity_stationary_of_measured_zero
