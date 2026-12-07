module

public import JainFirst.Unconditional.DiscRightInverse.Canonical
public import JainFirst.Unconditional.DiscRightInverse.NodeEvaluationGeneral
public import JainFirst.Unconditional.DiscRightInverse.EndpointChart
import all JainFirst.Native.GluingNodalMatching

/-!
# Nodal inverse data over a regular strip chart (lane `disc_right_inverse`, part 2, D6, generic)

For a strip chart `R : StationaryRegularChart A x x lower upper δ u` (Agent S, part 2: a realized
chart whose full derivative at its centre is onto, Fredholm and of index zero, hence invertible
with two-sided inverse `R.inverse`) and a disc operator `D` (onto, Fredholm) whose evaluation `ev`
is onto on its kernel:

* `exists_nodalInverseData_regularChart`: the bundle `NodalInverseData D R.derivative ev ev'` exists
  for every evaluation `ev'`, with strip inverse `R.inverse` (through
  `nodalPair_rightInverse_norm`);
* `NodalInverseData.isomorphism_regularChart`: if moreover `ev` vanishes on no nonzero element of
  the kernel of `D` (from the index: `eq_zero_of_kernel_of_index`),
  the node-matched operator is a continuous linear isomorphism with inverse the stored `R`;
* `StationaryRegularChart.lowerNodeEvaluation_unique_spec`, `…upper…`: the node evaluation of `R` is
  the UNIQUE continuous linear map with its defining property (`lower/upperChartNodeEvaluation_spec`)
  for every element of the source.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.Gluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance nodalRegularExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {A : PairData (form := form)} {L₀ L₁ : Set M} {input output : Chord A L₀ L₁}
  {lower upper : BraneData I M} {δ : ℝ} {u : Floer.Strip A input output}

section Abstract

variable {X Y P₁ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]

/-- **The nodal inverse data over a regular strip chart exist**, with strip inverse `R.inverse`. -/
theorem exists_nodalInverseData_regularChart [FiniteDimensional ℝ P₁]
    (R : StationaryRegularChart A input output lower upper δ u) (D : X →L[ℝ] Y) (ev : X →L[ℝ] P₁)
    (ev' : StripW1p δ R.chart.planes 4 →L[ℝ] P₁) (hF : D.IsFredholm) (hS : Surjective D)
    (hev : ∀ v : P₁, ∃ x : X, D x = 0 ∧ ev x = v) :
    ∃ N : NodalInverseData D R.derivative ev ev', N.stripInverse = R.inverse :=
  exists_nodalInverseData D R.derivative ev ev' hF hS hev R.inverse R.inverse_spec.1

/-- The matched operator is injective when `D'` has a left inverse and `ev` vanishes on no nonzero
element of `ker D` (elementwise form of `matched_injective_of_leftInverse`). -/
theorem matched_injective_of_eq_zero (D : X →L[ℝ] Y) {E' Y' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (D' : E' →L[ℝ] Y')
    (ev : X →L[ℝ] P₁) (ev' : E' →L[ℝ] P₁) (L' : Y' →L[ℝ] E')
    (hL' : L'.comp D' = ContinuousLinearMap.id ℝ E')
    (hev : ∀ x : X, D x = 0 → ev x = 0 → x = 0) :
    Injective ((D.prodMap D').domRestrict (nodeDifference ev ev').ker) := by
  intro p q hpq
  have h1 : D p.val.1 = D q.val.1 := congrArg Prod.fst hpq
  have h2 : D' p.val.2 = D' q.val.2 := congrArg Prod.snd hpq
  have e2 : p.val.2 = q.val.2 := by
    have hp2 : L' (D' p.val.2) = p.val.2 := DFunLike.congr_fun hL' p.val.2
    have hq2 : L' (D' q.val.2) = q.val.2 := DFunLike.congr_fun hL' q.val.2
    rw [← hp2, ← hq2, h2]
  have hp : ev p.val.1 - ev' p.val.2 = 0 := p.property
  have hq : ev q.val.1 - ev' q.val.2 = 0 := q.property
  have hk : D (p.val.1 - q.val.1) = 0 := by rw [map_sub, h1, sub_self]
  have he : ev (p.val.1 - q.val.1) = 0 := by
    rw [map_sub, sub_eq_zero.1 hp, sub_eq_zero.1 hq, e2, sub_self]
  have e1 : p.val.1 = q.val.1 := sub_eq_zero.1 (hev _ hk he)
  exact Subtype.ext (Prod.ext e1 e2)

/-- **The node-matched operator over a regular strip chart is an isomorphism** as soon as the disc
evaluation vanishes on no nonzero element of the disc kernel: bijective, the stored `R` is its
inverse on both sides, and it underlies a continuous linear equivalence whose inverse is `R`. -/
theorem NodalInverseData.isomorphism_regularChart
    (R : StationaryRegularChart A input output lower upper δ u) {D : X →L[ℝ] Y}
    {ev : X →L[ℝ] P₁} {ev' : StripW1p δ R.chart.planes 4 →L[ℝ] P₁}
    (N : NodalInverseData D R.derivative ev ev') (hev : ∀ x : X, D x = 0 → ev x = 0 → x = 0) :
    Bijective ((D.prodMap R.derivative).domRestrict (nodeDifference ev ev').ker) ∧
      ((D.prodMap R.derivative).domRestrict (nodeDifference ev ev').ker).comp N.inverse =
        ContinuousLinearMap.id ℝ (Y × StripLp (E := E) 4) ∧
      N.inverse.comp ((D.prodMap R.derivative).domRestrict (nodeDifference ev ev').ker) =
        ContinuousLinearMap.id ℝ (nodeDifference ev ev').ker ∧
      ∃ e : (nodeDifference ev ev').ker ≃L[ℝ] (Y × StripLp (E := E) 4),
        (e : (nodeDifference ev ev').ker →L[ℝ] (Y × StripLp (E := E) 4)) =
            (D.prodMap R.derivative).domRestrict (nodeDifference ev ev').ker ∧
          (e.symm : (Y × StripLp (E := E) 4) →L[ℝ] (nodeDifference ev ev').ker) = N.inverse :=
  N.isomorphism_of_injective (matched_injective_of_eq_zero D R.derivative ev ev' R.inverse
    R.inverse_spec.2 hev)

end Abstract

namespace StationaryRegularChart

variable {symp : SmoothTwoForm I M} {hsymp : symp.IsNondegenerate}

/-- **Uniqueness of the lower node evaluation**, for every element of the source: a continuous
linear map with the defining property of `lowerChartNodeEvaluation_spec` IS the node evaluation. -/
theorem lowerNodeEvaluation_unique_spec (R : StationaryRegularChart A input output lower upper δ u)
    (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier}
    (hy : lower.embedding y = stripMap (R.chart.map R.centre) (s₀, 0))
    (L : StripW1p δ R.chart.planes 4 →L[ℝ] lower.modelSpace)
    (hL : ∀ x, tangentSpaceCast I (lower.embedding y) (stripMap (R.chart.map R.centre) (s₀, 0))
        (mfderiv lower.model I lower.embedding y (L x)) =
      (R.chart.frame R.centre (s₀, 0)).symm
        (stripPointValue δ R.chart.planes (s₀, 0) (lowerPoint_mem s₀) x)) :
    L = R.lowerNodeEvaluation s₀ y := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h2 := lowerChartNodeEvaluation_spec R.realized R.centre_mem hV s₀ hy x
  have hinj : Injective (mfderiv lower.model I lower.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL x).trans h2.symm))

/-- **Uniqueness of the upper node evaluation**, for every element of the source. -/
theorem upperNodeEvaluation_unique_spec (R : StationaryRegularChart A input output lower upper δ u)
    (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier}
    (hy : upper.embedding y = stripMap (R.chart.map R.centre) (s₀, 1))
    (L : StripW1p δ R.chart.planes 4 →L[ℝ] upper.modelSpace)
    (hL : ∀ x, tangentSpaceCast I (upper.embedding y) (stripMap (R.chart.map R.centre) (s₀, 1))
        (mfderiv upper.model I upper.embedding y (L x)) =
      (R.chart.frame R.centre (s₀, 1)).symm
        (stripPointValue δ R.chart.planes (s₀, 1) (upperPoint_mem s₀) x)) :
    L = R.upperNodeEvaluation s₀ y := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h2 := upperChartNodeEvaluation_spec R.realized R.centre_mem hV s₀ hy x
  have hinj : Injective (mfderiv upper.model I upper.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL x).trans h2.symm))

end StationaryRegularChart

end JainFirst.Unconditional.DiscRightInverse
