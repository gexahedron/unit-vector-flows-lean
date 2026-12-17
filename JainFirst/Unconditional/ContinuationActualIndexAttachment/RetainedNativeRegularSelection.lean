module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection

/-!
# Regular selection retains its exact native chart

The maintained local Sard--Smale argument already uses one fixed chart.
This strengthening keeps that chart in the conclusion, together with the
represented state and its actual derivative. A geometric certificate can
therefore survive the countable native-cover selection instead of being
discarded when the ordinary native regularity proposition is formed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity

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

/-- The native regularity witnesses with the chart kept as a parameter.
In particular the physical tube, original weight, state derivative and
the centre whose Fredholm index is retained all belong to this same C. -/
def RetainedNativeRegularAt
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    (q : Λ × C(Square,M)) : Prop :=
  ∃ x : StripW1p δ C.planes 4,
    (x,q.1) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = q.2 ∧
    C.sectionMap (x,q.1) = 0 ∧
    (fderiv ℝ (fun y ↦ C.sectionMap (y,q.1)) x).IsFredholm ∧
    (fderiv ℝ (fun y ↦ C.sectionMap (y,q.1)) x).index = C.stateLinearization.index ∧
    Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,q.1)) x)

/-- Forgetting the retained chart yields the maintained native regularity
statement, with exactly the same state and actual operator. -/
theorem RetainedNativeRegularAt.nativeRegularAt
    {C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output}
    {q : Λ × C(Square,M)} (h : RetainedNativeRegularAt C q) :
    NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output q := by
  obtain ⟨x,hx⟩ := h
  exact ⟨C,x,hx⟩

/-- The local exceptional-set construction retains this exact chart in
every resulting regularity witness. Its zero homeomorphism and openness
of the Fredholm locus produce the represented state and same-centre index
internally; neither is added as an assumption. -/
theorem exists_localRegularParameters_retainingChart
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output) :
    ∃ U : Set (NativeCarrier family.data lower upper input output), IsOpen U ∧
      (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
        NativeCarrier family.data lower upper input output) ∈ U ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q ∈ U, q.val.1 ∉ Bad → RetainedNativeRegularAt C q.val := by
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let Native (q : Λ × C(Square,M)) : Prop :=
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2
  let Regular := RetainedNativeRegularAt C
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
    refine ⟨q.1,hq.1.1,C.core_of_native q.1 hq.1.2.1 q.2 v hv.symm,rfl,hZero,?_,?_,hOn⟩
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

/-- Every chosen chart's certificate survives the full native-carrier
selection. This is the same countable-open-cover argument, now with the
chart retained in the regularity property instead of existentially erased. -/
theorem exists_dense_nativeRegularAt_retainingCertificate [SecondCountableTopology M]
    (certified : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output → Prop)
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map ∧ certified C) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧
      ∀ a ∈ Good, ∀ u : ContinuationStrip (family.data a) lower upper input output,
        ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
          certified C ∧ RetainedNativeRegularAt C (a,u.map) := by
  let Regular (q : Λ × C(Square,M)) : Prop :=
    ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
      certified C ∧ RetainedNativeRegularAt C q
  apply exists_dense_nativeRegularParameters family.data lower upper input output Regular
  intro a u
  obtain ⟨C,hCa,hCu,hCert⟩ := hChart a u
  obtain ⟨U,hU,hC,Bad,hBc,hBn,hGood⟩ := exists_localRegularParameters_retainingChart C
  have hCentre : (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
      NativeCarrier family.data lower upper input output) = ⟨(a,u.map),u,rfl⟩ :=
    Subtype.ext (Prod.ext hCa hCu)
  refine ⟨U,hU.mem_nhds (hCentre ▸ hC),Bad,hBc,hBn,?_⟩
  intro q hq hqBad
  exact ⟨C,hCert,hGood q hq hqBad⟩

/-- Residual form, retaining the exact certified chart for every original
native solution at each selected parameter. -/
theorem residual_nativeRegularAt_retainingCertificate [SecondCountableTopology M]
    (certified : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output → Prop)
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map ∧ certified C) :
    ∀ᶠ a in residual Λ,
      ∀ u : ContinuationStrip (family.data a) lower upper input output,
        ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
          certified C ∧ RetainedNativeRegularAt C (a,u.map) := by
  obtain ⟨Good,hDense,hGδ,hGood⟩ := exists_dense_nativeRegularAt_retainingCertificate certified hChart
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with a ha
  exact hGood a ha

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt.nativeRegularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedNativeRegularAt.nativeRegularAt

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_localRegularParameters_retainingChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_localRegularParameters_retainingChart

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_dense_nativeRegularAt_retainingCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_dense_nativeRegularAt_retainingCertificate

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_nativeRegularAt_retainingCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_nativeRegularAt_retainingCertificate

end JainFirst.Unconditional.ContinuationActualIndexAttachment
