module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal
public import TauCeti.Analysis.Fredholm.SmallPerturbation

/-!
# Global selection in the retained original continuation charts

One original chart supplies a native exceptional-set neighborhood through
its own zero homeomorphism. The smooth representative at every nearby
zero comes from that same chart's native inverse; no comparison with a
second chart or replacement of the continuation family is used.

The family-wide conclusions cover every native solution with its full
fixed endpoints. Their only local input is a retained chart at every
original centre, which the compact and moving producers construct.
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

/-- The local exceptional set for this exact native chart. Every resulting
regularity witness retains `C`, its section, original planes and full ends;
its represented state belongs to `C`'s smooth core. -/
theorem RetainedNativeChart.exists_localRegularParameters
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output) :
    ∃ U : Set (NativeCarrier family.data lower upper input output), IsOpen U ∧
      (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
        NativeCarrier family.data lower upper input output) ∈ U ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q ∈ U, q.val.1 ∉ Bad →
          NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output q.val := by
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let Native (q : Λ × C(Square,M)) : Prop :=
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2
  let Regular := NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output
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
    refine ⟨C,q.1,hq.1.1,C.core_of_native q.1 hq.1.2.1 q.2 v hv.symm,rfl,hZero,?_,?_,hOn⟩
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

/-- The retained chart at every native centre gives one dense Gδ set of
parameters regular at every solution in the full original carrier. -/
theorem exists_dense_nativeRegularAt_of_retainedCharts [SecondCountableTopology M]
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧
      ∀ a ∈ Good, ∀ u : ContinuationStrip (family.data a) lower upper input output,
        NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output (a,u.map) := by
  apply exists_dense_nativeRegularParameters family.data lower upper input output
    (NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output)
  intro a u
  obtain ⟨C,hCa,hCu⟩ := hChart a u
  obtain ⟨U,hU,hC,Bad,hBc,hBn,hGood⟩ := C.exists_localRegularParameters
  have hCentre : (⟨(C.centreParameter,C.centre.map),C.centre,rfl⟩ :
      NativeCarrier family.data lower upper input output) = ⟨(a,u.map),u,rfl⟩ :=
    Subtype.ext (Prod.ext hCa hCu)
  refine ⟨U,hU.mem_nhds (hCentre ▸ hC),Bad,hBc,hBn,hGood⟩

/-- Residual form of the same full-carrier theorem, ready for a single
selection across all required endpoint and continuation families. -/
theorem residual_nativeRegularAt_of_retainedCharts [SecondCountableTopology M]
    (hChart : ∀ a (u : ContinuationStrip (family.data a) lower upper input output),
      ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
        C.centreParameter = a ∧ C.centre.map = u.map) :
    ∀ᶠ a in residual Λ,
      ∀ u : ContinuationStrip (family.data a) lower upper input output,
        NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane input output (a,u.map) := by
  obtain ⟨Good,hDense,hGδ,hGood⟩ := exists_dense_nativeRegularAt_of_retainedCharts hChart
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with a ha
  exact hGood a ha

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
