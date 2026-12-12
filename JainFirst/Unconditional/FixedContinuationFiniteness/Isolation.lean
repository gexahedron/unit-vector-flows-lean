module

public import JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic
import all JainFirst.Floer.ContinuationCore

/-! At a regular zero of fixed state index zero the original weighted section is locally injective. The retained fixed-parameter homeomorphism transfers isolation to the full native solution space. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationLocalFullness
  JainFirst.Pairwise.NativeSelectedContinuationRegularity

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem isolated_regular_zero {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hs : ContDiffAt ℝ ∞ f x)
    (hf : (fderiv ℝ f x).IsFredholm) (ho : Surjective (fderiv ℝ f x))
    (hk : (fderiv ℝ f x).index = 0) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  have hb := (fderiv ℝ f x).bijective_of_surjective_of_index_eq_zero hf.finite_ker ho hk
  obtain ⟨e,he⟩ := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr ⟨hf,hb⟩
  have hd : HasFDerivAt f (e : X →L[ℝ] Y) x := by
    rw [he]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hs.toOpenPartialHomeomorph f hd hn
  exact ⟨L.source,L.open_source,hs.mem_toOpenPartialHomeomorph_source hd hn,L.injOn⟩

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
  {input output : C(ChordInterval, M)}
  (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
  {a : HilbertParameters}

local notation "X" => StripW1p δ C.planes 4

theorem isolated_native_map
    (u : ContinuationStrip (family.data a) lower upper input output)
    {x : X} (hD : (x,a) ∈ C.stateDomain) (hx : x ∈ C.tube.core)
    (hm : C.tube.map x = u.map) (hz : C.sectionMap (x,a) = 0)
    (hf : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).IsFredholm)
    (ho : Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x))
    (hk : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).index = 0) :
    IsOpen ({⟨u.map,u,rfl⟩} : Set (NativeFibre family a lower upper input output)) := by
  let : CompleteSpace X := Submodule.topologicalClosure.completeSpace _
  have hs : ContDiffAt ℝ ∞ (fun y ↦ C.sectionMap (y,a)) x :=
    (C.section_smooth.contDiffAt
      ((C.tube.region_isOpen.prod isOpen_univ).mem_nhds
        (show (x,a) ∈ _ from ⟨C.tube.core_subset_region hx,mem_univ _⟩))).comp x
          (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨U,hU,hxU,hinj⟩ := isolated_regular_zero hs hf ho hk
  let p : FixedRegionalZeros C a := ⟨⟨x,hz⟩,hD⟩
  have hp : IsOpen ({p} : Set (FixedRegionalZeros C a)) := by
    have eq : ({p} : Set (FixedRegionalZeros C a)) =
        (fun q ↦ q.val.val) ⁻¹' U := by
      ext q
      constructor
      · rintro rfl
        exact hxU
      · intro h
        exact Subtype.ext (Subtype.ext (hinj h hxU (q.val.property.trans hz.symm)))
    rw [eq]
    exact hU.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have he := (fixedRegionalNative_isOpen C a).isOpenMap_subtype_val.comp
    (fixedParameterZeroHomeomorph C a).isOpenMap
  have hh := he _ hp
  rw [Set.image_singleton] at hh
  have heq : ((fixedParameterZeroHomeomorph C a) p).val =
      (⟨u.map,u,rfl⟩ : NativeFibre family a lower upper input output) :=
    Subtype.ext ((fixedParameterZeroHomeomorph_readout C a p).trans hm)
  simpa only [Function.comp_apply,heq] using hh

end JainFirst.Unconditional.FixedContinuationFiniteness
