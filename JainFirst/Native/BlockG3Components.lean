module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripGluingInverse
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Algebra.Module.Submodule.Defs
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Native component inverses for the generic strip datum

The regularity input is exactly `V2.PairRegularityAcceptance`, including its
stationary clause. The operators below are derivatives of the realized native
sections on the literal growing weighted completions. No Fredholm, splitting,
or right inverse hypothesis is added to that acceptance proposition.

For a nonstationary component, a right inverse is obtained on its actual orbit
slice and then lifted to the full state space. For a stationary component, the
full derivative is bijective since its accepted Fredholm index is zero. These
are component statements. Identifying a patched derivative with a derivative
at a preglued map is a separate neck construction.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open NativeInterface NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  {lower upper : BraneData I M}

/-- The inherited slice norm, retaining the literal subtype group and topology
used by the native chart interface. -/
@[instance_reducible] def sliceNormedAddCommGroup
    (c : StripChart A input output p δ) : NormedAddCommGroup c.slice.ker := by
  let N := c.slice.ker.normedAddCommGroup
  have htop : (inferInstance : TopologicalSpace c.slice.ker) =
      N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
  exact
    { toNorm := N.toNorm
      toAddCommGroup := c.slice.ker.addCommGroup
      toMetricSpace := N.toMetricSpace.replaceTopology htop
      dist_eq := N.dist_eq }

attribute [local instance] sliceNormedAddCommGroup

/-- The inherited real scalar action in the same literal slice norm. -/
@[instance_reducible] def sliceNormedSpace (c : StripChart A input output p δ) :
    NormedSpace ℝ c.slice.ker := by
  exact
    { __ := c.slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : StripW1p δ c.planes p) }

attribute [local instance] sliceNormedSpace

/-- The derivative in the actual full native strip completion. -/
def fullSectionOperator (c : StripSectionChart A input output p δ) (b : StripW1p δ c.planes p) :
    StripW1p δ c.planes p →L[ℝ] StripLp (E := E) p :=
  fderiv ℝ c.sectionMap b

/-- The full derivative underlying the nonstationary quotient chart. -/
abbrev fullOperator (c : StripChart A input output p δ) (b : StripW1p δ c.planes p) :
    StripW1p δ c.planes p →L[ℝ] StripLp (E := E) p :=
  fullSectionOperator c.toStripSectionChart b

/-- Restriction of that same derivative to the actual translation slice. -/
def slicedOperator (c : StripChart A input output p δ) (b : StripW1p δ c.planes p) :
    c.slice.ker →L[ℝ] StripLp (E := E) p :=
  (fullOperator c b).comp c.slice.ker.subtypeL

/-- At every realized zero the sliced derivative is surjective and Fredholm, and
its index is the full-state index minus one. -/
theorem slicedOperator_regular (c : StripChart A input output p δ)
    (hc : c.Realized A input output lower upper)
    (b : StripW1p δ c.planes p) (hb : b ∈ c.region) (hz : c.sectionMap b = 0) :
    HasFDerivAt c.sectionMap (fullOperator c b) b ∧
      (fullOperator c b).IsFredholm ∧
      ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := c.slice.ker)
        (F := StripLp (E := E) p) (slicedOperator c b) ∧
      Surjective (slicedOperator c b) ∧
      ContinuousLinearMap.index (𝕜 := ℝ) (E := c.slice.ker) (F := StripLp (E := E) p)
        (slicedOperator c b) = (fullOperator c b).index - 1 := by
  obtain ⟨_, _, hd, hs, hi⟩ := hc.2.2.2.2 b hb hz
  obtain ⟨_, _, _, hf, hfs, hindex, _⟩ := hi
  exact ⟨hd, hf, hfs, hs, hindex⟩

/-- Component regularity supplies an actual bounded right inverse on the orbit
slice, with a lifted right inverse in the full native completion. -/
theorem exists_component_rightInverse (c : StripChart A input output p δ)
    (hc : c.Realized A input output lower upper)
    (b : StripW1p δ c.planes p) (hb : b ∈ c.region) (hz : c.sectionMap b = 0) :
    ∃ (Q : StripLp (E := E) p →L[ℝ] c.slice.ker)
      (Qfull : StripLp (E := E) p →L[ℝ] StripW1p δ c.planes p),
      (slicedOperator c b).comp Q = ContinuousLinearMap.id ℝ _ ∧
      Qfull = c.slice.ker.subtypeL.comp Q ∧
      (fullOperator c b).comp Qfull = ContinuousLinearMap.id ℝ _ ∧
      c.slice.comp Qfull = 0 ∧ ‖Qfull‖ ≤ ‖Q‖ := by
  obtain ⟨_, _, hf, hs, _⟩ := slicedOperator_regular c hc b hb hz
  obtain ⟨Q, hQ⟩ := StripGluing.exists_rightInverse_of_surjective_fredholm
    (E := c.slice.ker) (F := StripLp (E := E) p) (slicedOperator c b) hf hs
  refine ⟨Q, c.slice.ker.subtypeL.comp Q, hQ, rfl, ?_, ?_, ?_⟩
  · exact hQ
  · ext y
    exact (Q y).property
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    exact Q.le_opNorm y

/-- An index-one component has a bijective derivative after the actual orbit
slice. The index assumption refers to the realized derivative itself. -/
theorem slicedOperator_bijective_of_index_one (c : StripChart A input output p δ)
    (hc : c.Realized A input output lower upper)
    (b : StripW1p δ c.planes p) (hb : b ∈ c.region) (hz : c.sectionMap b = 0)
    (hindex : (fullOperator c b).index = 1) : Bijective (slicedOperator c b) := by
  obtain ⟨_, _, hf, hs, hi⟩ := slicedOperator_regular c hc b hb hz
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero
    (𝕜 := ℝ) (E := c.slice.ker) (F := StripLp (E := E) p)
    (slicedOperator c b) hf.finite_ker hs (by rw [hi, hindex, sub_self])

/-- Every actual native quotient point has a realized chart and a bounded sliced
right inverse. The sole analytic premise is prior pair regularity. -/
theorem pairRegularity_component_rightInverse (hform : form.IsNondegenerate)
    (flow : ℝ → M → M) (gap : Chord A L₀ L₁ → ℝ)
    (hreg : PairRegularityAcceptance A hform lower upper p δ flow gap)
    (u : StripModuli input output) :
    ∃ (c : StripChart A input output p δ)
      (b : {b : c.slice.ker // c.sectionMap b.val = 0}),
      c.Realized A input output lower upper ∧ b.val.val ∈ c.region ∧
      c.quotientChart b = u ∧
      ∃ Q : StripLp (E := E) p →L[ℝ] c.slice.ker,
        (slicedOperator c b.val.val).comp Q = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcharts, _⟩ := hreg
  obtain ⟨c, hc, hu⟩ := hcharts input output u
  let b := c.quotientChart.symm u
  have hb : b ∈ c.quotientChart.source := c.quotientChart.map_target hu
  have hregion : b.val.val ∈ c.region := by
    rwa [hc.2.2.1] at hb
  obtain ⟨Q, _, hQ, _⟩ := exists_component_rightInverse c hc b.val.val hregion b.property
  exact ⟨c, b, hc, hregion, c.quotientChart.right_inv hu, Q, hQ⟩

/-- The stationary clause yields a full-state bijective derivative and a bounded
two-sided inverse at the actual stationary map. No free orbit is removed. -/
theorem pairRegularity_stationary_inverse (hform : form.IsNondegenerate)
    (flow : ℝ → M → M) (gap : Chord A L₀ L₁ → ℝ)
    (hreg : PairRegularityAcceptance A hform lower upper p δ flow gap)
    (u : Strip input output) (hu : ¬u.Nonstationary) :
    ∃ (c : StripSectionChart A input output p δ) (b : StripW1p δ c.planes p),
      c.SectionRealized A input output lower upper ∧ b ∈ c.core ∧
      c.map b = u.map ∧ c.sectionMap b = 0 ∧
      HasFDerivAt c.sectionMap (fullSectionOperator c b) b ∧
      (fullSectionOperator c b).IsFredholm ∧ (fullSectionOperator c b).index = 0 ∧
      Bijective (fullSectionOperator c b) ∧
      ∃ Q : StripLp (E := E) p →L[ℝ] StripW1p δ c.planes p,
        (fullSectionOperator c b).comp Q = ContinuousLinearMap.id ℝ _ ∧
        Q.comp (fullSectionOperator c b) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hstationary⟩ := hreg
  obtain ⟨c, hc, b, hb, hm, hz, hd, hf, hs, hi⟩ := hstationary input output u hu
  have hbij : Bijective (fullSectionOperator c b) :=
    (fullSectionOperator c b).bijective_of_surjective_of_index_eq_zero hf.finite_ker hs hi
  obtain ⟨Q, hQ⟩ := StripGluing.exists_rightInverse_of_surjective_fredholm _ hf hs
  refine ⟨c, b, hc, hb, hm, hz, hd, hf, hi, hbij, Q, hQ, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply hbij.injective
  exact DFunLike.congr_fun hQ (fullSectionOperator c b x)

end JainFirst.Native.BlockG3
