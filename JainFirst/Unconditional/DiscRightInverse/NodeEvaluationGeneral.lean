module

public import JainFirst.Unconditional.DiscRightInverse.NodeEvaluation

/-!
# The node evaluation of a general realized strip chart (lane `disc_right_inverse`, part 2, (S4))

The proper-stage node evaluation (`NodeEvaluation.lean`) read values through the tube of the
retained section. Here the same construction is made for an ARBITRARY full-state strip chart
`c : StripSectionChart A input output 4 δ` over any finite-dimensional manifold, at any centre
`b₀`, from what the realization `c.SectionRealized A input output lower upper` itself provides:

* the value of an element of the completion at a point of the closed strip is read by the
  chart-independent bounded continuous representative of the completion
  (`exists_growingStrip_vanishingRepresentative`,
  Floer/V4/PairExistence/StationaryStripRepresentatives.lean:308;
  `stripValueReader`, `stripPointValue`): it is the value of the field for every smooth field
  whose weighted jet is the element, and it lies in the boundary plane at every boundary point,
  for every element;
* the frame of the chart at the centre takes the boundary planes exactly to the brane tangent
  spaces at the centre's boundary points (plane clauses of `SectionRealized`, for `b₀` in the core);
* the brane reading at a base point `y`: `mfderiv (extChartAt B.model y) y` after a left inverse of
  the tangent map of the embedding at `y` (`braneReading`), injective for a valid brane.

`chartNodeEvaluation c b₀ B y w hw = braneReading B y ∘ (c.frame b₀ w)⁻¹ ∘ stripPointValue … w`,
and its lower/upper versions at `(s₀, 0)` / `(s₀, 1)` with the properties
`_spec` (every element), `_smooth` (smooth variations), `_unique` (the unique continuous linear
map with the `_smooth` property on the generating jets), `_eq_mfderiv_extChartAt` (the reading
in the brane chart at `y`) and `_variation` (derivative of the actual node map of the states
`b₀ + t • x`).

`StationaryRegularChart`: one realized chart of a strip with a centre over the strip at which the
section vanishes and whose full derivative is Fredholm, onto and of index zero; its derivative is
invertible (`StationaryRegularChart.isInvertible`), with two-sided inverse
`StationaryRegularChart.inverse`, and its lower/upper node evaluations. Every
`PairRegularityAcceptance` provides one for every stationary strip
(`nonempty_stationaryRegularChart_of_acceptance`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance nodeEvaluationGeneralExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### The generating jets of the completion -/

section Generators

variable {Eₘ : Type} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₘ}

/-- Two continuous linear maps on the completion that agree on its generating jets (smooth,
compactly supported fields satisfying the boundary planes) are equal. -/
theorem ext_of_jetGenerators {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f g : StripW1p δ planes 4 →L[ℝ] F'}
    (h : ∀ (ξ : ℝ × ℝ → Eₘ) (x : StripW1p δ planes 4), ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      HasCompactSupport ξ → (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) →
      (x.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      f x = g x) :
    f = g := by
  let S : Submodule ℝ (StripW1p δ planes 4) := (⊥ : Submodule ℝ F').comap (f - g).toLinearMap
  have hS : IsClosed (S : Set (StripW1p δ planes 4)) := by
    rw [Submodule.comap_coe, Submodule.bot_coe]
    exact isClosed_singleton.preimage (f - g).continuous
  let S' := S.map (StripW1p δ planes 4).subtype
  have hS' : IsClosed (S' : Set (Lp (Eₘ × Eₘ × Eₘ) 4 (volume.restrict Floer.openStrip))) := by
    have h' := (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (stripCore δ planes 4))).isClosedMap_subtype_val _ hS
    rw [Submodule.map_coe, Submodule.coe_subtype]
    exact h'
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S' := by
    apply Submodule.span_le.mpr
    rintro v ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hv : v ∈ StripW1p δ planes 4 :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    change (f - g) ⟨v, hv⟩ ∈ (⊥ : Submodule ℝ F')
    rw [Submodule.mem_bot, sub_apply, h ξ ⟨v, hv⟩ hξ hsupp hplanes hreal,
      sub_self]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.mp
    (Submodule.topologicalClosure_minimal _ hspan hS' x.property)
  have hx : x' = x := Subtype.ext hxx
  subst hx
  have h0 : (f - g) x' ∈ (⊥ : Submodule ℝ F') := hx'
  rwa [Submodule.mem_bot, sub_apply, sub_eq_zero] at h0

end Generators

/-! ### The chart-independent value reader of the completion -/

section Reader

variable {Eₘ : Type} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ] [FiniteDimensional ℝ Eₘ]

open scoped Classical in
/-- The bounded continuous (vanishing at infinity) value reader of the weighted completion, for
`0 ≤ δ` the published representative `exists_growingStrip_vanishingRepresentative` (zero for a
negative weight, never used). -/
def stripValueReader (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Eₘ) :
    StripW1p δ planes 4 →L[ℝ] C₀(ClosedStripDomain, Eₘ) :=
  if hδ : 0 ≤ δ then (exists_growingStrip_vanishingRepresentative δ hδ planes).choose else 0

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₘ}

theorem stripValueReader_spec (hδ : 0 ≤ δ) :
    (∀ (ξ : ℝ × ℝ → Eₘ) (v : StripW1p δ planes 4),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z : ClosedStripDomain, stripValueReader δ planes v z = ξ z.val) ∧
      ∀ (v : StripW1p δ planes 4) (side : Bool) (s : ℝ),
        stripValueReader δ planes v ⟨(s, if side then 1 else 0), by
          cases side <;> simp [Floer.closedStrip]⟩ ∈ planes side s := by
  rw [stripValueReader, dite_eq_left_of_eq_true (eq_true hδ)]
  exact (exists_growingStrip_vanishingRepresentative δ hδ planes).choose_spec

/-- The value of an element of the completion at a point of the closed strip. -/
def stripPointValue (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Eₘ) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) : StripW1p δ planes 4 →L[ℝ] Eₘ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ stripValueReader δ planes x ⟨w, hw⟩
      map_add' := fun x x' ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [map_smul]; rfl }
    ‖stripValueReader δ planes‖
    (fun x ↦ by
      change ‖stripValueReader δ planes x ⟨w, hw⟩‖ ≤ _
      calc ‖stripValueReader δ planes x ⟨w, hw⟩‖ ≤ ‖stripValueReader δ planes x‖ := by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact (stripValueReader δ planes x).toBCF.norm_coe_le_norm _
        _ ≤ ‖stripValueReader δ planes‖ * ‖x‖ := (stripValueReader δ planes).le_opNorm x)

theorem stripPointValue_apply (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip)
    (x : StripW1p δ planes 4) :
    stripPointValue δ planes w hw x = stripValueReader δ planes x ⟨w, hw⟩ :=
  rfl

/-- On a smooth represented variation the value is the value of the field. -/
theorem stripPointValue_smooth (hδ : 0 ≤ δ) (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip)
    (ξ : ℝ × ℝ → Eₘ) (x : StripW1p δ planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    stripPointValue δ planes w hw x = ξ w :=
  (stripValueReader_spec hδ).1 ξ x hξ hjet ⟨w, hw⟩

/-- The value at a lower boundary point lies in the lower plane, for every element. -/
theorem stripPointValue_mem_lower (hδ : 0 ≤ δ) (s₀ : ℝ) (x : StripW1p δ planes 4) :
    stripPointValue δ planes (s₀, 0) (lowerPoint_mem s₀) x ∈ planes false s₀ :=
  (stripValueReader_spec hδ).2 x false s₀

/-- The value at an upper boundary point lies in the upper plane, for every element. -/
theorem stripPointValue_mem_upper (hδ : 0 ≤ δ) (s₀ : ℝ) (x : StripW1p δ planes 4) :
    stripPointValue δ planes (s₀, 1) (upperPoint_mem s₀) x ∈ planes true s₀ :=
  (stripValueReader_spec hδ).2 x true s₀

theorem norm_stripPointValue_le (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
    ‖stripPointValue δ planes w hw‖ ≤ ‖stripValueReader δ planes‖ :=
  LinearMap.mkContinuous_norm_le _ (stripValueReader δ planes).opNorm_nonneg _

end Reader

/-! ### The brane reading on a general ambient manifold -/

section BraneReading

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tangent map of the brane embedding at `y`, read between the two model spaces. -/
def braneTangentMap (B : BraneData I M) (y : B.carrier) : B.modelSpace →L[ℝ] E :=
  ((tangentSpaceCastModel I (B.embedding y)).toContinuousLinearMap.comp
    (mfderiv B.model I B.embedding y)).comp
    (tangentSpaceCastModel B.model y).symm.toContinuousLinearMap

open scoped Classical in
/-- A left inverse of `braneTangentMap B y` (zero if it is not injective; it is injective for
every valid brane, `injective_braneTangentMap`). -/
def braneTangentLeftInverse (B : BraneData I M) (y : B.carrier) : E →L[ℝ] B.modelSpace :=
  if h : Injective (braneTangentMap B y) then
    LinearMap.toContinuousLinearMap (Classical.choose
      (LinearMap.exists_leftInverse_of_injective (braneTangentMap B y).toLinearMap
        (LinearMap.ker_eq_bot.mpr h)))
  else 0

/-- The reading of a model vector in the brane chart `extChartAt B.model y`. -/
def braneReading (B : BraneData I M) (y : B.carrier) : E →L[ℝ] B.modelSpace :=
  ((tangentSpaceCastModel 𝓘(ℝ, B.modelSpace) (extChartAt B.model y y)).toContinuousLinearMap.comp
    (mfderiv B.model 𝓘(ℝ, B.modelSpace) (extChartAt B.model y) y)).comp
    ((tangentSpaceCastModel B.model y).symm.toContinuousLinearMap.comp
      (braneTangentLeftInverse B y))

variable {symp : SmoothTwoForm I M} {hsymp : symp.IsNondegenerate}

/-- The tangent map of a valid brane is injective. -/
theorem injective_braneTangentMap {B : BraneData I M} (hV : B.Valid hsymp) (y : B.carrier) :
    Injective (braneTangentMap B y) := by
  have h : Injective (mfderiv B.model I B.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  intro a b hab
  exact h hab

theorem braneTangentLeftInverse_apply {B : BraneData I M} (hV : B.Valid hsymp) (y : B.carrier)
    (v : B.modelSpace) : braneTangentLeftInverse B y (braneTangentMap B y v) = v := by
  have h := injective_braneTangentMap hV y
  rw [braneTangentLeftInverse, dite_eq_left_of_eq_true (eq_true h),
    LinearMap.coe_toContinuousLinearMap']
  exact LinearMap.congr_fun (Classical.choose_spec
    (LinearMap.exists_leftInverse_of_injective (braneTangentMap B y).toLinearMap
      (LinearMap.ker_eq_bot.mpr h))) v

/-- The brane chart reading is the left inverse of the tangent map (the derivative of the chart at
its own centre is the identity). -/
theorem braneReading_eq {B : BraneData I M} (hV : B.Valid hsymp) (y : B.carrier) :
    braneReading B y = braneTangentLeftInverse B y := by
  have := hV.1
  ext v
  simp only [braneReading, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, mfderiv_extChartAt_self]
  rfl

/-- The base point over a point of the support of a valid brane exists and is unique. -/
theorem existsUnique_basePoint {B : BraneData I M} (hV : B.Valid hsymp) {p : M}
    (hp : p ∈ B.support) : ∃! y : B.carrier, B.embedding y = p := by
  obtain ⟨y, hy⟩ := hp
  exact ⟨y, hy, fun y' hy' ↦ hV.2.1.isEmbedding.injective (hy'.trans hy.symm)⟩

/-- **Reading of a brane-tangent vector.** If `v` is tangent to the brane at `B.embedding y`, the
tangent map at `y` sends its reading back to `v`. -/
theorem braneReading_tangent {B : BraneData I M} (hV : B.Valid hsymp) {y : B.carrier}
    {x : M} (hy : B.embedding y = x) {v : TangentSpace I x} (hv : B.TangentAt x v) :
    tangentSpaceCast I (B.embedding y) x
      (mfderiv B.model I B.embedding y (braneReading B y (tangentSpaceCastModel I x v))) = v := by
  subst hy
  obtain ⟨y', hy', hmem⟩ := hv
  have hyy : y' = y := hV.2.1.isEmbedding.injective hy'
  subst hyy
  obtain ⟨t, ⟨w, rfl⟩, hw⟩ := Submodule.mem_map.mp hmem
  have hcast : tangentSpaceCastModel I (B.embedding y') v = braneTangentMap B y' w := by
    rw [← hw]
    rfl
  rw [braneReading_eq hV, hcast, braneTangentLeftInverse_apply hV]
  exact hw

/-- The reading of `v` is every brane vector whose image under the tangent map is `v`, and it is
`mfderiv (extChartAt B.model y) y` of it. -/
theorem braneReading_eq_mfderiv_extChartAt {B : BraneData I M} (hV : B.Valid hsymp)
    {y : B.carrier} {x : M} {v : TangentSpace I x} (w : TangentSpace B.model y)
    (hw : tangentSpaceCast I (B.embedding y) x (mfderiv B.model I B.embedding y w) = v) :
    braneReading B y (tangentSpaceCastModel I x v) =
      mfderiv B.model 𝓘(ℝ, B.modelSpace) (extChartAt B.model y) y w := by
  have := hV.1
  have hcast : tangentSpaceCastModel I x v = braneTangentMap B y w := by
    rw [← hw]
    rfl
  rw [braneReading_eq hV, hcast, braneTangentLeftInverse_apply hV, mfderiv_extChartAt_self]
  rfl

end BraneReading

/-! ### The node evaluation of a realized chart -/

section Chart

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {δ : ℝ}

/-- **(S4) The node evaluation of a chart at the centre `b₀`**, at the point `w` of the closed
strip, in the brane `B` read in its chart at `y`: the value of the variation at `w`, the inverse
of the frame of the chart at the centre, the brane reading. -/
def chartNodeEvaluation (c : StripSectionChart A input output 4 δ) (b₀ : StripW1p δ c.planes 4)
    (B : BraneData I M) (y : B.carrier) (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
    StripW1p δ c.planes 4 →L[ℝ] B.modelSpace :=
  (braneReading B y).comp
    (((tangentSpaceCastModel I (stripMap (c.map b₀) w)).toContinuousLinearMap.comp
      (c.frame b₀ w).symm.toContinuousLinearMap).comp (stripPointValue δ c.planes w hw))

theorem chartNodeEvaluation_apply (c : StripSectionChart A input output 4 δ)
    (b₀ : StripW1p δ c.planes 4) (B : BraneData I M) (y : B.carrier) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) (x : StripW1p δ c.planes 4) :
    chartNodeEvaluation c b₀ B y w hw x =
      braneReading B y (tangentSpaceCastModel I (stripMap (c.map b₀) w)
        ((c.frame b₀ w).symm (stripPointValue δ c.planes w hw x))) :=
  rfl

/-- The lower node evaluation, at `(s₀, 0)`. -/
abbrev lowerChartNodeEvaluation (c : StripSectionChart A input output 4 δ)
    (b₀ : StripW1p δ c.planes 4) (B : BraneData I M) (s₀ : ℝ) (y : B.carrier) :
    StripW1p δ c.planes 4 →L[ℝ] B.modelSpace :=
  chartNodeEvaluation c b₀ B y (s₀, 0) (lowerPoint_mem s₀)

/-- The upper node evaluation, at `(s₀, 1)`. -/
abbrev upperChartNodeEvaluation (c : StripSectionChart A input output 4 δ)
    (b₀ : StripW1p δ c.planes 4) (B : BraneData I M) (s₀ : ℝ) (y : B.carrier) :
    StripW1p δ c.planes 4 →L[ℝ] B.modelSpace :=
  chartNodeEvaluation c b₀ B y (s₀, 1) (upperPoint_mem s₀)

theorem norm_chartNodeEvaluation_le (c : StripSectionChart A input output 4 δ)
    (b₀ : StripW1p δ c.planes 4) (B : BraneData I M) (y : B.carrier) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) :
    ‖chartNodeEvaluation c b₀ B y w hw‖ ≤
      ‖braneReading B y‖ *
        (‖(tangentSpaceCastModel I (stripMap (c.map b₀) w)).toContinuousLinearMap.comp
          (c.frame b₀ w).symm.toContinuousLinearMap‖ * ‖stripValueReader δ c.planes‖) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_stripPointValue_le w hw) (norm_nonneg _))) (norm_nonneg _))

variable {lower upper : BraneData I M} {symp : SmoothTwoForm I M} {hsymp : symp.IsNondegenerate}

/-- **(S4) Defining property, lower side, every element.** -/
theorem lowerChartNodeEvaluation_spec {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier}
    (hy : lower.embedding y = stripMap (c.map b₀) (s₀, 0)) (x : StripW1p δ c.planes 4) :
    tangentSpaceCast I (lower.embedding y) (stripMap (c.map b₀) (s₀, 0))
        (mfderiv lower.model I lower.embedding y (lowerChartNodeEvaluation c b₀ lower s₀ y x)) =
      (c.frame b₀ (s₀, 0)).symm (stripPointValue δ c.planes (s₀, 0) (lowerPoint_mem s₀) x) := by
  obtain ⟨-, -, -, hδ, -, -, -, -, -, -, hlower, -⟩ := hc
  have hv : lower.TangentAt (stripMap (c.map b₀) (s₀, 0))
      ((c.frame b₀ (s₀, 0)).symm (stripPointValue δ c.planes (s₀, 0) (lowerPoint_mem s₀) x)) := by
    refine (hlower b₀ hb₀ s₀ _).1 ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact stripPointValue_mem_lower hδ.le s₀ x
  exact braneReading_tangent hV hy hv

/-- **(S4) Defining property, upper side, every element.** -/
theorem upperChartNodeEvaluation_spec {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier}
    (hy : upper.embedding y = stripMap (c.map b₀) (s₀, 1)) (x : StripW1p δ c.planes 4) :
    tangentSpaceCast I (upper.embedding y) (stripMap (c.map b₀) (s₀, 1))
        (mfderiv upper.model I upper.embedding y (upperChartNodeEvaluation c b₀ upper s₀ y x)) =
      (c.frame b₀ (s₀, 1)).symm (stripPointValue δ c.planes (s₀, 1) (upperPoint_mem s₀) x) := by
  obtain ⟨-, -, -, hδ, -, -, -, -, -, -, -, hupper, -⟩ := hc
  have hv : upper.TangentAt (stripMap (c.map b₀) (s₀, 1))
      ((c.frame b₀ (s₀, 1)).symm (stripPointValue δ c.planes (s₀, 1) (upperPoint_mem s₀) x)) := by
    refine (hupper b₀ hb₀ s₀ _).1 ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact stripPointValue_mem_upper hδ.le s₀ x
  exact braneReading_tangent hV hy hv

/-- **(S4) Smooth variations, lower side.** For every smooth field `ξ` on the closed strip whose
weighted jet is `x`, the tangent map of the lower brane at `y` sends the node evaluation of `x`
to `(c.frame b₀ (s₀, 0))⁻¹ (ξ (s₀, 0))`. -/
theorem lowerChartNodeEvaluation_smooth {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier}
    (hy : lower.embedding y = stripMap (c.map b₀) (s₀, 0)) (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    tangentSpaceCast I (lower.embedding y) (stripMap (c.map b₀) (s₀, 0))
        (mfderiv lower.model I lower.embedding y (lowerChartNodeEvaluation c b₀ lower s₀ y x)) =
      (c.frame b₀ (s₀, 0)).symm (ξ (s₀, 0)) := by
  rw [lowerChartNodeEvaluation_spec hc hb₀ hV s₀ hy x,
    stripPointValue_smooth hc.2.2.2.1.le _ _ ξ x hξ hjet]

/-- **(S4) Smooth variations, upper side.** -/
theorem upperChartNodeEvaluation_smooth {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier}
    (hy : upper.embedding y = stripMap (c.map b₀) (s₀, 1)) (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    tangentSpaceCast I (upper.embedding y) (stripMap (c.map b₀) (s₀, 1))
        (mfderiv upper.model I upper.embedding y (upperChartNodeEvaluation c b₀ upper s₀ y x)) =
      (c.frame b₀ (s₀, 1)).symm (ξ (s₀, 1)) := by
  rw [upperChartNodeEvaluation_spec hc hb₀ hV s₀ hy x,
    stripPointValue_smooth hc.2.2.2.1.le _ _ ξ x hξ hjet]

/-- **(S4) Uniqueness, lower side.** The lower node evaluation is the unique continuous linear map
whose image under the tangent map of the brane at `y` is the frame-inverse of the value of the
field at the node, on the generating jets of the completion. -/
theorem lowerChartNodeEvaluation_unique {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier}
    (hy : lower.embedding y = stripMap (c.map b₀) (s₀, 0))
    (L : StripW1p δ c.planes 4 →L[ℝ] lower.modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → E) (x : StripW1p δ c.planes 4), ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      HasCompactSupport ξ → (∀ s, ξ (s, 0) ∈ c.planes false s ∧ ξ (s, 1) ∈ c.planes true s) →
      (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      tangentSpaceCast I (lower.embedding y) (stripMap (c.map b₀) (s₀, 0))
          (mfderiv lower.model I lower.embedding y (L x)) =
        (c.frame b₀ (s₀, 0)).symm (ξ (s₀, 0))) :
    L = lowerChartNodeEvaluation c b₀ lower s₀ y := by
  have hinj : Injective (mfderiv lower.model I lower.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  refine ext_of_jetGenerators fun ξ x hξ hsupp hplanes hjet ↦ ?_
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL ξ x hξ hsupp hplanes hjet).trans
    (lowerChartNodeEvaluation_smooth hc hb₀ hV s₀ hy ξ x hξ hjet).symm))

/-- **(S4) Uniqueness, upper side.** -/
theorem upperChartNodeEvaluation_unique {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier}
    (hy : upper.embedding y = stripMap (c.map b₀) (s₀, 1))
    (L : StripW1p δ c.planes 4 →L[ℝ] upper.modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → E) (x : StripW1p δ c.planes 4), ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      HasCompactSupport ξ → (∀ s, ξ (s, 0) ∈ c.planes false s ∧ ξ (s, 1) ∈ c.planes true s) →
      (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      tangentSpaceCast I (upper.embedding y) (stripMap (c.map b₀) (s₀, 1))
          (mfderiv upper.model I upper.embedding y (L x)) =
        (c.frame b₀ (s₀, 1)).symm (ξ (s₀, 1))) :
    L = upperChartNodeEvaluation c b₀ upper s₀ y := by
  have hinj : Injective (mfderiv upper.model I upper.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  refine ext_of_jetGenerators fun ξ x hξ hsupp hplanes hjet ↦ ?_
  exact hinj ((tangentSpaceCast _ _ _).injective ((hL ξ x hξ hsupp hplanes hjet).trans
    (upperChartNodeEvaluation_smooth hc hb₀ hV s₀ hy ξ x hξ hjet).symm))

/-- **(S4) Brane-chart reading, lower side.** For a smooth variation `ξ` with weighted jet `x`, the
node evaluation is `mfderiv (extChartAt lower.model y) y w` for every brane vector `w` whose image
under the tangent map is `(c.frame b₀ (s₀, 0))⁻¹ (ξ (s₀, 0))`. -/
theorem lowerChartNodeEvaluation_eq_mfderiv_extChartAt {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) (b₀ : StripW1p δ c.planes 4)
    (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier} (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ)
    (w : TangentSpace lower.model y)
    (hw : tangentSpaceCast I (lower.embedding y) (stripMap (c.map b₀) (s₀, 0))
      (mfderiv lower.model I lower.embedding y w) = (c.frame b₀ (s₀, 0)).symm (ξ (s₀, 0))) :
    lowerChartNodeEvaluation c b₀ lower s₀ y x =
      mfderiv lower.model 𝓘(ℝ, lower.modelSpace) (extChartAt lower.model y) y w := by
  rw [chartNodeEvaluation_apply, stripPointValue_smooth hc.2.2.2.1.le _ _ ξ x hξ hjet]
  exact braneReading_eq_mfderiv_extChartAt hV w hw

/-- **(S4) Brane-chart reading, upper side.** -/
theorem upperChartNodeEvaluation_eq_mfderiv_extChartAt {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) (b₀ : StripW1p δ c.planes 4)
    (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier} (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ)
    (w : TangentSpace upper.model y)
    (hw : tangentSpaceCast I (upper.embedding y) (stripMap (c.map b₀) (s₀, 1))
      (mfderiv upper.model I upper.embedding y w) = (c.frame b₀ (s₀, 1)).symm (ξ (s₀, 1))) :
    upperChartNodeEvaluation c b₀ upper s₀ y x =
      mfderiv upper.model 𝓘(ℝ, upper.modelSpace) (extChartAt upper.model y) y w := by
  rw [chartNodeEvaluation_apply, stripPointValue_smooth hc.2.2.2.1.le _ _ ξ x hξ hjet]
  exact braneReading_eq_mfderiv_extChartAt hV w hw

/-- **(S4) The physical meaning, lower side.** The actual map at the node of the states
`b₀ + t • x` has derivative at `t = 0` the image of the node evaluation under the tangent map of
the lower brane at `y`. -/
theorem lowerChartNodeEvaluation_variation {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : lower.Valid hsymp) (s₀ : ℝ) {y : lower.carrier}
    (hy : lower.embedding y = stripMap (c.map b₀) (s₀, 0)) (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ stripMap (c.map (b₀ + t • x)) (s₀, 0)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast I (lower.embedding y) (stripMap (c.map b₀) (s₀, 0))
          (mfderiv lower.model I lower.embedding y
            (lowerChartNodeEvaluation c b₀ lower s₀ y x)))) := by
  have hvar := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [lowerChartNodeEvaluation_smooth hc hb₀ hV s₀ hy ξ x hξ hjet]
  exact hvar b₀ hb₀ ξ x hξ hjet (s₀, 0) (lowerPoint_mem s₀)

/-- **(S4) The physical meaning, upper side.** -/
theorem upperChartNodeEvaluation_variation {c : StripSectionChart A input output 4 δ}
    (hc : c.SectionRealized A input output lower upper) {b₀ : StripW1p δ c.planes 4}
    (hb₀ : b₀ ∈ c.core) (hV : upper.Valid hsymp) (s₀ : ℝ) {y : upper.carrier}
    (hy : upper.embedding y = stripMap (c.map b₀) (s₀, 1)) (ξ : ℝ × ℝ → E)
    (x : StripW1p δ c.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ stripMap (c.map (b₀ + t • x)) (s₀, 1)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast I (upper.embedding y) (stripMap (c.map b₀) (s₀, 1))
          (mfderiv upper.model I upper.embedding y
            (upperChartNodeEvaluation c b₀ upper s₀ y x)))) := by
  have hvar := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [upperChartNodeEvaluation_smooth hc hb₀ hV s₀ hy ξ x hξ hjet]
  exact hvar b₀ hb₀ ξ x hξ hjet (s₀, 1) (upperPoint_mem s₀)

end Chart

/-! ### A regular chart of a stationary strip -/

section Regular

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- **A regular chart of a strip** `u`: one realized full-state chart (branes `lower`, `upper`), a
centre in its core whose map is `u` and at which the section vanishes, with the full derivative
there Fredholm, onto and of index zero (the shape of the stationary clause of
`PairRegularityAcceptance`, NativeInterface/V2/Strips.lean:182, and of `RetainedBaseProductChoice`
with `RetainedBaseRelativeEvidence` at a stationary strip). -/
structure StationaryRegularChart (A : PairData (form := form)) {L₀ L₁ : Set M}
    (input output : Chord A L₀ L₁) (lower upper : BraneData I M) (δ : ℝ)
    (u : Floer.Strip A input output) where
  /-- The chart. -/
  chart : StripSectionChart A input output 4 δ
  /-- The centre. -/
  centre : StripW1p δ chart.planes 4
  realized : chart.SectionRealized A input output lower upper
  centre_mem : centre ∈ chart.core
  map_centre : chart.map centre = u.map
  section_centre : chart.sectionMap centre = 0
  hasFDerivAt : HasFDerivAt chart.sectionMap (fderiv ℝ chart.sectionMap centre) centre
  fredholm : (fderiv ℝ chart.sectionMap centre).IsFredholm
  onto : Surjective (fderiv ℝ chart.sectionMap centre)
  index_eq_zero : (fderiv ℝ chart.sectionMap centre).index = 0

namespace StationaryRegularChart

variable {A : PairData (form := form)} {L₀ L₁ : Set M} {input output : Chord A L₀ L₁}
  {lower upper : BraneData I M} {δ : ℝ} {u : Floer.Strip A input output}

/-- The full derivative of the chart at its centre. -/
def derivative (R : StationaryRegularChart A input output lower upper δ u) :
    StripW1p δ R.chart.planes 4 →L[ℝ] StripLp (E := E) 4 :=
  fderiv ℝ R.chart.sectionMap R.centre

/-- **Onto, Fredholm and index zero give injectivity.** -/
theorem injective_derivative (R : StationaryRegularChart A input output lower upper δ u) :
    Injective R.derivative := by
  have hker : FiniteDimensional ℝ
      (LinearMap.ker (R.derivative : StripW1p δ R.chart.planes 4 →ₗ[ℝ] StripLp (E := E) 4)) :=
    R.fredholm.finite_ker
  have h := ContinuousLinearMap.index_of_surjective R.derivative R.onto
  have h0 : R.derivative.index = 0 := R.index_eq_zero
  have hfin : Module.finrank ℝ R.derivative.ker = 0 := by omega
  have hbot : R.derivative.ker = ⊥ := Submodule.finrank_eq_zero.mp hfin
  intro a b hab
  have hmem : a - b ∈ R.derivative.ker := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hab, sub_self]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- **The full derivative at the centre is invertible.** -/
theorem isInvertible (R : StationaryRegularChart A input output lower upper δ u) :
    R.derivative.IsInvertible :=
  R.fredholm.isInvertible_of_injective_of_index_eq_zero R.injective_derivative R.index_eq_zero

/-- The inverse of the full derivative at the centre. -/
def inverse (R : StationaryRegularChart A input output lower upper δ u) :
    StripLp (E := E) 4 →L[ℝ] StripW1p δ R.chart.planes 4 :=
  R.derivative.inverse

/-- The inverse is a two-sided inverse of the full derivative at the centre. -/
theorem inverse_spec (R : StationaryRegularChart A input output lower upper δ u) :
    R.derivative.comp R.inverse = ContinuousLinearMap.id ℝ _ ∧
      R.inverse.comp R.derivative = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨e, he⟩ := R.isInvertible
  unfold inverse
  rw [← he, ContinuousLinearMap.inverse_equiv]
  constructor
  · ext v
    simp
  · ext v
    simp

/-- The lower node evaluation of the chart at its centre. -/
abbrev lowerNodeEvaluation (R : StationaryRegularChart A input output lower upper δ u) (s₀ : ℝ)
    (y : lower.carrier) : StripW1p δ R.chart.planes 4 →L[ℝ] lower.modelSpace :=
  lowerChartNodeEvaluation R.chart R.centre lower s₀ y

/-- The upper node evaluation of the chart at its centre. -/
abbrev upperNodeEvaluation (R : StationaryRegularChart A input output lower upper δ u) (s₀ : ℝ)
    (y : upper.carrier) : StripW1p δ R.chart.planes 4 →L[ℝ] upper.modelSpace :=
  upperChartNodeEvaluation R.chart R.centre upper s₀ y

/-- The centre's lower boundary point is the strip's. -/
theorem endpoint_lower (R : StationaryRegularChart A input output lower upper δ u) (s₀ : ℝ) :
    stripMap (R.chart.map R.centre) (s₀, 0) = stripMap u.map (s₀, 0) := by
  rw [R.map_centre]

/-- The centre's upper boundary point is the strip's. -/
theorem endpoint_upper (R : StationaryRegularChart A input output lower upper δ u) (s₀ : ℝ) :
    stripMap (R.chart.map R.centre) (s₀, 1) = stripMap u.map (s₀, 1) := by
  rw [R.map_centre]

end StationaryRegularChart

/-- The stationary strip at a chord meets its lower boundary at the start of the chord (every
`s₀`). -/
theorem stripMap_chordStationaryStrip_lower {A : PairData (form := form)} {L₀ L₁ : Set M}
    (x : Chord A L₀ L₁) (s₀ : ℝ) :
    stripMap (chordStationaryStrip A x).map (s₀, 0) = x.val chordStart := by
  change x.val (chordParameter 0) = x.val chordStart
  rw [show chordParameter 0 = chordStart from Set.projIcc_left (h := zero_le_one)]

/-- The stationary strip at a chord meets its upper boundary at the end of the chord. -/
theorem stripMap_chordStationaryStrip_upper {A : PairData (form := form)} {L₀ L₁ : Set M}
    (x : Chord A L₀ L₁) (s₀ : ℝ) :
    stripMap (chordStationaryStrip A x).map (s₀, 1) = x.val chordFinish := by
  change x.val (chordParameter 1) = x.val chordFinish
  rw [show chordParameter 1 = chordFinish from Set.projIcc_right (h := zero_le_one)]

/-- For a regular chart of the stationary strip at `x`, the centre's lower node lies over the start
of the chord, for every `s₀`. -/
theorem StationaryRegularChart.stationary_endpoint_lower {A : PairData (form := form)}
    {L₀ L₁ : Set M} {x : Chord A L₀ L₁} {lower upper : BraneData I M} {δ : ℝ}
    (R : StationaryRegularChart A x x lower upper δ (chordStationaryStrip A x)) (s₀ : ℝ) :
    stripMap (R.chart.map R.centre) (s₀, 0) = x.val chordStart :=
  (R.endpoint_lower s₀).trans (stripMap_chordStationaryStrip_lower x s₀)

/-- For a regular chart of the stationary strip at `x`, the centre's upper node lies over the end
of the chord, for every `s₀`. -/
theorem StationaryRegularChart.stationary_endpoint_upper {A : PairData (form := form)}
    {L₀ L₁ : Set M} {x : Chord A L₀ L₁} {lower upper : BraneData I M} {δ : ℝ}
    (R : StationaryRegularChart A x x lower upper δ (chordStationaryStrip A x)) (s₀ : ℝ) :
    stripMap (R.chart.map R.centre) (s₀, 1) = x.val chordFinish :=
  (R.endpoint_upper s₀).trans (stripMap_chordStationaryStrip_upper x s₀)

/-- The stationary strip at a chord is not nonstationary. -/
theorem chordStationaryStrip_not_nonstationary' {A : PairData (form := form)} {L₀ L₁ : Set M}
    (x : Chord A L₀ L₁) : ¬ (chordStationaryStrip A x).Nonstationary := by
  rintro ⟨_, _, _, h⟩
  exact h rfl

/-- **Every pair regularity acceptance gives a regular chart of every stationary strip**, the
witnesses of its stationary clause (NativeInterface/V2/Strips.lean:182-188). -/
theorem nonempty_stationaryRegularChart_of_acceptance {A : PairData (form := form)}
    {L₀ L₁ : Set M} {hform : form.IsNondegenerate} {lower upper : BraneData I M}
    {δ : ℝ} {φ : ℝ → M → M} {gap : Chord A L₀ L₁ → ℝ}
    (hAcc : PairRegularityAcceptance A hform lower upper 4 δ φ gap)
    {input output : Chord A L₀ L₁} (u : Floer.Strip A input output) (hu : ¬ u.Nonstationary) :
    Nonempty (StationaryRegularChart A input output lower upper δ u) := by
  obtain ⟨c, hc, b, hb, hmap, hz, hD, hF, hS, hI⟩ := hAcc.2.2.2.2.2.2.2.2.2.2 input output u hu
  exact ⟨⟨c, b, hc, hb, hmap, hz, hD, hF, hS, hI⟩⟩

end Regular

end JainFirst.Unconditional.DiscRightInverse
