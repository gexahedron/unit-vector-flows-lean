module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection

/-!
# Retain a property of the same regularity chart through Sard selection

UNCOMPILED SOURCE CANDIDATE. This file is outside the production module tree,
contribution manifests, and compiler acceptance.

The extra property is indexed by the literal chart selected in the regularity
witness. The local proof uses the original chart and its original represented
state. It neither compares a newly selected chart with an old choice nor
upgrades an arbitrary existing NativeRegularAt witness.

For geometric readouts, use Property C := Nonempty (ChartReadoutGeometry incl C)
after the concrete chart producer has supplied that certificate on its C.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
local notation "Square" => ChordInterval × ChordInterval

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval,M)}

/-- All original regularity facts, together with a property of their very
same chart. The state, physical map, zero, Fredholm index and onto operator
are retained together, under the same two existential binders. -/
def NativeRegularAtWithChart
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M))
    (Property : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop)
    (q : Λ × C(Square, M)) : Prop :=
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
    Property C ∧ ∃ x : StripW1p δ C.planes 4,
      (x, q.1) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = q.2 ∧
      C.sectionMap (x, q.1) = 0 ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x).IsFredholm ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x).index = C.stateLinearization.index ∧
      Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x)

/-- Forget only the extra property. In particular this projection does not
select a different original regularity witness. -/
theorem NativeRegularAtWithChart.toNativeRegularAt
    {Property : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop}
    {q : Λ × C(Square, M)}
    (h : NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
      input output Property q) :
    NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output q := by
  obtain ⟨C, _, x, hx⟩ := h
  exact ⟨C, x, hx⟩

/-- Weaken the retained property without changing either existential witness. -/
theorem NativeRegularAtWithChart.mono
    {Property Property' : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop}
    {q : Λ × C(Square, M)}
    (h : NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
      input output Property q)
    (hProperty : ∀ C, Property C → Property' C) :
    NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
      input output Property' q := by
  obtain ⟨C, hC, x, hx⟩ := h
  exact ⟨C, hProperty C hC, x, hx⟩

/-- The same local Sard argument retains a property already proved on C.
It uses the literal C and q.1 in every resulting regularity witness. -/
theorem RetainedNativeChart.exists_localRegularParameters_withChartProperty
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    (Property : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop)
    (hProperty : Property C) :
    ∃ U : Set (NativeCarrier family.data lower upper input output), IsOpen U ∧
      (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
        NativeCarrier family.data lower upper input output) ∈ U ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q ∈ U, q.val.1 ∉ Bad →
          NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
            input output Property q.val := by
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let Native (q : Λ × C(Square,M)) : Prop :=
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2
  let Regular := NativeRegularAtWithChart (Z := Z) family δ lower upper
    lowerBrane upperBrane input output Property
  let A (q : StripW1p δ C.planes 4 × Λ) :=
    (fderiv ℝ C.sectionMap q).comp (ContinuousLinearMap.inl ℝ (StripW1p δ C.planes 4) Λ)
  have hA₀ : A (0,C.centreParameter) = C.stateLinearization := by
    dsimp [A]
    rw [C.joint_derivative.fderiv,ContinuousLinearMap.coprod_comp_inl]
  have hFred : (A (0,C.centreParameter)).IsFredholm := by
    rw [hA₀]
    exact C.state_fredholm
  have hRegion : IsOpen (C.tube.region ×ˢ (univ : Set Λ)) :=
    C.tube.region_isOpen.prod isOpen_univ
  have hzRegion : (0,C.centreParameter) ∈ C.tube.region ×ˢ (univ : Set Λ) :=
    ⟨C.tube.zero_mem_region,mem_univ _⟩
  have hc : ContinuousAt A (0,C.centreParameter) :=
    ((C.section_smooth.continuousOn_fderiv_of_isOpen hRegion (by simp)).continuousAt
      (hRegion.mem_nhds hzRegion)).clm_comp continuousAt_const
  obtain ⟨H,hH,hHo,hzH⟩ :=
    eventually_nhds_iff.1 (hc.eventually hFred.eventually_isFredholm_and_index_eq)
  let W := (C.stateDomain ∩ (C.tube.region ×ˢ (univ : Set Λ))) ∩ H
  have hW : IsOpen W := (C.stateDomain_open.inter hRegion).inter hHo
  have hzW : (0,C.centreParameter) ∈ W :=
    ⟨⟨C.centre_mem_stateDomain,hzRegion⟩,hzH⟩
  have hOnto : Surjective (fderiv ℝ C.sectionMap (0,C.centreParameter)) := by
    rw [C.joint_derivative.fderiv]
    exact C.joint_surjective
  have hRegular (q : StripW1p δ C.planes 4 × Λ) (hq : q ∈ W)
      (hZero : C.sectionMap q = 0)
      (hOn : Surjective (fderiv ℝ (fun x ↦ C.sectionMap (x,q.2)) q.1)) :
      Regular (q.2,C.tube.map q.1) := by
    have hNative : ∃ v : ContinuationStrip (family.data q.2) lower upper input output,
        v.map = C.tube.map q.1 := by
      have h := (C.zeroHomeomorph ⟨q,hq.1.1,hZero⟩).property.2
      rw [C.zeroHomeomorph_readout] at h
      exact h
    obtain ⟨v,hv⟩ := hNative
    have hFixed : fderiv ℝ (fun x ↦ C.sectionMap (x,q.2)) q.1 = A q :=
      JainFirst.fderiv_fixedParameter
        ((C.section_smooth.contDiffAt (hRegion.mem_nhds hq.1.2)).differentiableAt (by simp))
    refine ⟨C,hProperty,q.1,hq.1.1,
      C.core_of_native q.1 hq.1.2.1 q.2 v hv.symm,rfl,hZero,?_,?_,hOn⟩
    · rw [hFixed]
      exact (hH q hq.2).1
    · rw [hFixed]
      simpa only [hA₀] using (hH q hq.2).2
  obtain ⟨U,hU,hCentre,Bad,hBc,hBn,hGood⟩ :=
    exists_nativeLocalRegularParameters C.tube.map Native Regular
      ⟨C.centre,C.centre_map.symm⟩ hW hzW
      (C.section_smooth.mono (fun _ hq ↦ hq.1.2))
      C.centre_zero hFred hOnto C.centre_mem_stateDomain C.nativeDomain_open
      C.zeroHomeomorph C.zeroHomeomorph_readout hRegular
  refine ⟨U,hU,?_,Bad,hBc,hBn,hGood⟩
  simpa only [C.centre_map] using hCentre

/-- A certified chart at every original centre supplies a dense Gδ set with
that certificate on each resulting solution's same regularity witness. -/
theorem exists_dense_nativeRegularAtWithChart_of_retainedCharts [SecondCountableTopology M]
    (Property : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop)
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map ∧ Property C) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧
      ∀ a ∈ Good, ∀ u : ContinuationStrip (family.data a) lower upper input output,
        NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
          input output Property (a,u.map) := by
  apply exists_dense_nativeRegularParameters family.data lower upper input output
    (NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
      input output Property)
  intro a u
  obtain ⟨C,hCa,hCu,hProperty⟩ := hChart a u
  obtain ⟨U,hU,hC,Bad,hBc,hBn,hGood⟩ :=
    C.exists_localRegularParameters_withChartProperty Property hProperty
  have hCentre : (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
      NativeCarrier family.data lower upper input output) = ⟨(a,u.map),u,rfl⟩ :=
    Subtype.ext (Prod.ext hCa hCu)
  refine ⟨U,hU.mem_nhds (hCentre ▸ hC),Bad,hBc,hBn,hGood⟩

/-- Residual form, with the same stronger regularity predicate throughout. -/
theorem residual_nativeRegularAtWithChart_of_retainedCharts [SecondCountableTopology M]
    (Property : RetainedNativeChart (Z := Z) family δ
      lower upper lowerBrane upperBrane input output → Prop)
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map ∧ Property C) :
    ∀ᶠ a in residual Λ,
      ∀ u : ContinuationStrip (family.data a) lower upper input output,
        NativeRegularAtWithChart (Z := Z) family δ lower upper lowerBrane upperBrane
          input output Property (a,u.map) := by
  obtain ⟨Good,hDense,hGδ,hGood⟩ :=
    exists_dense_nativeRegularAtWithChart_of_retainedCharts Property hChart
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with a ha
  exact hGood a ha

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
