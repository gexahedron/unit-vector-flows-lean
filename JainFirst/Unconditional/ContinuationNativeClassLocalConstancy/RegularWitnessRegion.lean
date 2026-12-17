module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData

/-! Read the represented regional states by restricting the *existing*
native zero homeomorphism at a fixed parameter and fixed full chords. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance regularWitnessRegionFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval,M)}
  (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)

local notation "X" => StripW1p δ C.planes 4

/-- The neighbourhood concerns the original compact-open topology even away
from the chart centre. Its recovered states are in the *same* region and are
the original nonlinear zeros at the originally fixed member parameter. -/
theorem exists_native_neighborhood_of_retained_regular_witness
    {a : Λ} (u : ContinuationStrip (family.data a) lower upper input output)
    {x : X} (hx : x ∈ C.tube.region) (hDom : (x,a) ∈ C.stateDomain)
    (hZero : C.sectionMap (x,a) = 0) (hMap : C.tube.map x = u.map) :
    ∃ U : Set C(Square,M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (family.data a) lower upper input output, v.map ∈ U →
        ∃ y ∈ C.tube.region, C.tube.map y = v.map ∧ C.sectionMap (y,a) = 0 := by
  let A := {q : X × Λ // q ∈ C.stateDomain ∧ C.sectionMap q = 0}
  let B := {q : Λ × C(Square,M) // q ∈ C.nativeDomain ∧
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2}
  let e : A ≃ₜ B := C.zeroHomeomorph
  let xn : A := ⟨(x,a),hDom,hZero⟩
  let un : B := e xn
  have hUn : un.val = (a,u.map) := (C.zeroHomeomorph_readout xn).trans (Prod.ext rfl hMap)
  let W : Set B := (fun q ↦ (e.symm q).val.1) ⁻¹' C.tube.region
  have hW : IsOpen W := C.tube.region_isOpen.preimage
    (continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous))
  have hUnW : un ∈ W := by
    change (e.symm (e xn)).val.1 ∈ C.tube.region
    rw [Homeomorph.symm_apply_apply]
    exact hx
  obtain ⟨V,hV,hVW⟩ := isOpen_induced_iff.mp hW
  have hUnV : un.val ∈ V := by
    have hh : un ∈ (Subtype.val ⁻¹' V : Set B) := hVW.symm ▸ hUnW
    exact hh
  let U : Set C(Square,M) := (fun q ↦ (a,q)) ⁻¹' (V ∩ C.nativeDomain)
  have hU : IsOpen U := (hV.inter C.nativeDomain_open).preimage (continuous_const.prodMk continuous_id)
  have huU : u.map ∈ U := by
    change (a,u.map) ∈ V ∩ C.nativeDomain
    rw [← hUn]
    exact ⟨hUnV,un.property.1⟩
  refine ⟨U,hU,huU,fun v hv ↦ ?_⟩
  have hv' : (a,v.map) ∈ V ∧ (a,v.map) ∈ C.nativeDomain := hv
  let vn : B := ⟨(a,v.map),hv'.2,⟨v,rfl⟩⟩
  have hVnV : vn ∈ (Subtype.val ⁻¹' V : Set B) := hv'.1
  have hVnW : vn ∈ W := hVW ▸ hVnV
  let yn := e.symm vn
  have heq : C.zeroHomeomorph yn = vn := e.apply_symm_apply vn
  have hRead := C.zeroHomeomorph_readout yn
  rw [heq] at hRead
  have hPar : yn.val.2 = a := (congrArg Prod.fst hRead).symm
  refine ⟨yn.val.1,hVnW,(congrArg Prod.snd hRead).symm,?_⟩
  rw [← hPar]
  exact yn.property.2

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_neighborhood_of_retained_regular_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_neighborhood_of_retained_regular_witness
