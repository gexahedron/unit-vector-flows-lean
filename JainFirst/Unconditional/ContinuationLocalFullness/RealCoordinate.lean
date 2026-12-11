module

public import JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Real coordinates at regular index-one continuation solutions

The derivative is the literal state derivative at the represented state of
the retained native chart. Its Fredholm property, index one and surjectivity
all concern this same operator. The complemented-kernel implicit-function
theorem gives a real chart on its zero set. The exact fixed-parameter native
homeomorphism transfers it to the full native solution carrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  Pairwise.NativeSelectedContinuationRegularity
  Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters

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

/-- A regular index-one solution has a real coordinate in the full native
fixed-parameter solution space. The three operator hypotheses refer to the
same actual derivative at `x` in `C`, rather than to independent charts. -/
theorem exists_native_realCoordinate
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    (a : Λ) (x : StripW1p δ C.planes 4)
    (hxDomain : (x, a) ∈ C.stateDomain) (hxRegion : x ∈ C.tube.region)
    (hZero : C.sectionMap (x, a) = 0)
    (hFred : (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x).IsFredholm)
    (hIndex : (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x).index = 1)
    (hOnto : Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x))
    (m : NativeFibre family a lower upper input output) (hMap : C.tube.map x = m.val) :
    ∃ e : OpenPartialHomeomorph (NativeFibre family a lower upper input output) ℝ,
      m ∈ e.source ∧ e m = 0 := by
  let W := StripW1p δ C.planes 4
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  let f : W → StripLp (E := E) 4 := fun y ↦ C.sectionMap (y, a)
  let D : W →L[ℝ] StripLp (E := E) 4 := fderiv ℝ f x
  have hf : ContDiffOn ℝ ∞ f C.tube.region :=
    C.section_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y hy ↦ ⟨hy, mem_univ a⟩)
  have hD : HasFDerivAt f D x :=
    ((hf.contDiffAt (C.tube.region_isOpen.mem_nhds hxRegion)).differentiableAt
      (by simp)).hasFDerivAt
  have hDim : Module.finrank ℝ D.ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hOnto).2 hIndex
  obtain ⟨model⟩ := exists_implicitCurveData f D x hZero C.tube.region
    C.tube.region_isOpen hxRegion hf hD hFred hOnto hDim
  let B := FixedRegionalZeros C a
  let b₀ : B := ⟨⟨x, hZero⟩, hxDomain⟩
  let lift : B → FixedStateZeros C a := Subtype.val
  let physical : B → NativeFibre family a lower upper input output :=
    fun b ↦ (fixedParameterZeroHomeomorph C a b).val
  have hLift : IsOpenEmbedding lift := (fixedRegionalZeros_isOpen C a).isOpenEmbedding_subtypeVal
  have hPhysical : IsOpenEmbedding physical :=
    (fixedRegionalNative_isOpen C a).isOpenEmbedding_subtypeVal.comp
      (fixedParameterZeroHomeomorph C a).isOpenEmbedding
  have hPhysical₀ : physical b₀ = m :=
    Subtype.ext ((fixedParameterZeroHomeomorph_readout C a b₀).trans hMap)
  let : Nonempty B := ⟨b₀⟩
  let L := hLift.toOpenPartialHomeomorph lift
  let P := hPhysical.toOpenPartialHomeomorph physical
  let e := P.symm.trans (L.trans model.chart)
  have hLs (b : B) : b ∈ L.source := by simp [L]
  have hPs (b : B) : b ∈ P.source := by simp [P]
  have hL (b : B) : L b = lift b := by simp [L]
  have hP (b : B) : P b = physical b := by simp [P]
  have hmem : physical b₀ ∈ e.source := by
    rw [← hP]
    change P b₀ ∈ P.target ∧ P.symm (P b₀) ∈ (L.trans model.chart).source
    rw [P.left_inv (hPs b₀)]
    refine ⟨P.map_source (hPs b₀), hLs b₀, ?_⟩
    change L b₀ ∈ model.chart.source
    rw [hL]
    exact model.center_mem
  have hzero : e (physical b₀) = 0 := by
    change model.chart (L (P.symm (physical b₀))) = 0
    rw [← hP b₀, P.left_inv (hPs b₀), hL]
    exact model.center_zero
  exact ⟨e, hPhysical₀ ▸ hmem, hPhysical₀ ▸ hzero⟩

end JainFirst.Unconditional.ContinuationLocalFullness
