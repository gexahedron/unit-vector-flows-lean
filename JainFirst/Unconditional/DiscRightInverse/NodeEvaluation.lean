module

public import JainFirst.Unconditional.DiscFaceIndex.StationaryIndexZero

/-!
# The strip side of the nodal inverse of a disc face (lane `disc_right_inverse`, Agent S)

Blueprint action `uniform-right-inverse`, the strip half of the nodal inverse. A disc face of a
member `P` with `StageWeight G φ P δ` at a stage `s ≠ ∅` is a chord `z`, a side and a fibre element;
its strip is the stationary strip `chordStationaryStrip (P.data s) z` and its retained section is
`C := selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)`, with source the weighted
completion `StripW1p δ C.planes 4`.

**(S1) The node evaluation.** The node is the boundary point `(s₀, 0)` (lower side, vertex brane
`graphBranes G φ Floer.V2.Label.vertex`, the endpoint `z.val chordStart`) or `(s₀, 1)` (upper side,
stage brane `nativeStageBrane s`, the endpoint `z.val chordFinish`): these are literally the lower
and upper branes of `selectedSection_realized` and the branes of the published disc endpoint
evaluations. For a base point `y` of the brane carrier,

  `nodeEvaluation C B y w hw = (brane chart reading at y) ∘ (frame at the node)⁻¹ ∘ (value at w)`

where
* the value at `w` is the bounded continuous value representative of the retained tube
  (`SpatialStripTube.value`, read through `StripValueTube.boundedValue`), equal to `ξ w` for every
  smooth `ξ` whose weighted jet is the element (`SpatialStripTube.value_smooth`);
* the frame is `C.chart.frame 0 w`, the frame of the retained chart at its centre;
* the brane chart reading at `y` is `mfderiv (extChartAt B.model y) y` after a left inverse of the
  tangent map `mfderiv B.model Iₛ B.embedding y` (injective: the brane is a Lagrangian embedding).

The defining property (`nodeEvaluation_spec`, `…_smooth`, `…_eq_chartReading`): for every element
of the source (in particular every smooth core variation `ξ`), the vector
`(C.chart.frame 0 w)⁻¹ (ξ w)` is tangent to the brane at its endpoint (plane clause of the chart
realization; the value lies in the retained plane by continuity from the generating jets,
`value_mem_planes_lower/upper`), and `ev_node x` is the unique brane vector whose image under the
tangent map of the embedding at `y` is this vector, equivalently its reading
`mfderiv (extChartAt B.model y) y` in the brane chart at `y` (which is the identity,
`mfderiv_extChartAt_self`). This is the same reading as the derivative of the intrinsic disc
endpoint evaluation (`GraphDiscNativeEvaluation`). The choice of the left inverse is invisible:
`nodeEvaluation_unique`.

The map depends on `s₀` only through the value at `(s₀, side)` and the frame `C.chart.frame 0 (s₀,
side)`; the endpoint (and with it the base point `y`) does not depend on `s₀` (the strip is
stationary, `stationarySection_endpoint_lower/upper`).

**(S2) The strip inverse.** `stripInverse` is `C.linearization.inverse`; it is a two-sided inverse
of the retained linearization, invertible by `stationaryRetainedLinearizationInvertible`
(`stripInverse_spec`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.DiscFaceIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance nodeEvaluationExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Values of the completed source at a point of the closed strip -/

section Values

variable {Eₘ : Type} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₘ}

/-- A continuous linear map on the completion whose values on the generating smooth jets lie in a
finite-dimensional subspace takes all its values there. -/
theorem mem_of_generators [FiniteDimensional ℝ Eₘ] {Q : Submodule ℝ Eₘ}
    (f : StripW1p δ planes 4 →L[ℝ] Eₘ)
    (hf : ∀ (ξ : ℝ × ℝ → Eₘ) (x : StripW1p δ planes 4), ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) →
      (x.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ → f x ∈ Q)
    (x : StripW1p δ planes 4) : f x ∈ Q := by
  let S : Submodule ℝ (StripW1p δ planes 4) := Q.comap f.toLinearMap
  have hS : IsClosed (S : Set (StripW1p δ planes 4)) :=
    (Submodule.isClosed_of_finiteDimensional Q).preimage f.continuous
  let S' := S.map (StripW1p δ planes 4).subtype
  have hS' : IsClosed (S' : Set (Lp (Eₘ × Eₘ × Eₘ) 4 (volume.restrict Floer.openStrip))) := by
    have h := (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (stripCore δ planes 4))).isClosedMap_subtype_val _ hS
    rw [Submodule.map_coe, Submodule.coe_subtype]
    exact h
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S' := by
    apply Submodule.span_le.mpr
    rintro v ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hv : v ∈ StripW1p δ planes 4 :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    exact ⟨⟨v, hv⟩, hf ξ ⟨v, hv⟩ hξ hplanes hreal, rfl⟩
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.mp
    (Submodule.topologicalClosure_minimal _ hspan hS' x.property)
  have hx : x' = x := Subtype.ext hxx
  subst hx
  exact hx'

variable {Hₘ Mₘ : Type} [TopologicalSpace Hₘ] {Iₘ : ModelWithCorners ℝ Eₘ Hₘ}
  [MetricSpace Mₘ] [ChartedSpace Hₘ Mₘ] [IsManifold Iₘ ∞ Mₘ]

/-- The value of an element of the completion at a point of the closed strip, read through the
bounded continuous value representative of a spatial tube. -/
def pointValue (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) : StripW1p δ planes 4 →L[ℝ] Eₘ :=
  (BoundedContinuousFunction.evalCLM ℝ (⟨w, hw⟩ : ClosedStripDomain)).comp
    T.valueTube.boundedValue

omit [IsManifold Iₘ ∞ Mₘ] in
theorem pointValue_apply (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) (x : StripW1p δ planes 4) :
    pointValue T w hw x = T.value x ⟨w, hw⟩ :=
  rfl

omit [IsManifold Iₘ ∞ Mₘ] in
/-- On a smooth represented variation the value is the value of the field. -/
theorem pointValue_smooth (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) (ξ : ℝ × ℝ → Eₘ) (x : StripW1p δ planes 4)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    pointValue T w hw x = ξ w :=
  T.value_smooth ξ x hξ hjet ⟨w, hw⟩

omit [IsManifold Iₘ ∞ Mₘ] in
theorem norm_pointValue_le (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (w : ℝ × ℝ)
    (hw : w ∈ Floer.closedStrip) : ‖pointValue T w hw‖ ≤ ‖T.value‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ T.value.opNorm_nonneg fun x ↦ ?_
  rw [pointValue_apply]
  calc ‖T.value x ⟨w, hw⟩‖ ≤ ‖T.value x‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (T.value x).toBCF.norm_coe_le_norm _
    _ ≤ ‖T.value‖ * ‖x‖ := T.value.le_opNorm x

theorem lowerPoint_mem (s₀ : ℝ) : ((s₀, 0) : ℝ × ℝ) ∈ Floer.closedStrip := by
  simp [Floer.closedStrip]

theorem upperPoint_mem (s₀ : ℝ) : ((s₀, 1) : ℝ × ℝ) ∈ Floer.closedStrip := by
  simp [Floer.closedStrip]

omit [IsManifold Iₘ ∞ Mₘ] in
/-- **The value at a lower boundary point lies in the lower plane**, for every element of the
completion (not only the smooth ones). -/
theorem value_mem_planes_lower [FiniteDimensional ℝ Eₘ]
    (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (s₀ : ℝ) (x : StripW1p δ planes 4) :
    pointValue T (s₀, 0) (lowerPoint_mem s₀) x ∈ planes false s₀ := by
  refine mem_of_generators _ (fun ξ x hξ hplanes hjet ↦ ?_) x
  rw [pointValue_smooth T _ _ ξ x hξ hjet]
  exact (hplanes s₀).1

omit [IsManifold Iₘ ∞ Mₘ] in
/-- **The value at an upper boundary point lies in the upper plane**, for every element of the
completion. -/
theorem value_mem_planes_upper [FiniteDimensional ℝ Eₘ]
    (T : SpatialStripTube Iₘ (M := Mₘ) δ planes) (s₀ : ℝ) (x : StripW1p δ planes 4) :
    pointValue T (s₀, 1) (upperPoint_mem s₀) x ∈ planes true s₀ := by
  refine mem_of_generators _ (fun ξ x hξ hplanes hjet ↦ ?_) x
  rw [pointValue_smooth T _ _ ξ x hξ hjet]
  exact (hplanes s₀).2

end Values

/-! ### The brane chart reading of a tangent vector -/

section BraneReading

variable {E : Type} [Fintype E]

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- The tangent map of the brane embedding at `y`, read between the two model spaces. -/
def braneDerivative (B : BraneData Iₛ Pt) (y : B.carrier) : B.modelSpace →L[ℝ] Fibre :=
  ((tangentSpaceCastModel Iₛ (B.embedding y)).toContinuousLinearMap.comp
    (mfderiv B.model Iₛ B.embedding y)).comp
    (tangentSpaceCastModel B.model y).symm.toContinuousLinearMap

theorem braneDerivative_apply (B : BraneData Iₛ Pt) (y : B.carrier) (v : B.modelSpace) :
    braneDerivative B y v =
      tangentSpaceCastModel Iₛ (B.embedding y) (mfderiv B.model Iₛ B.embedding y
        ((tangentSpaceCastModel B.model y).symm v)) :=
  rfl

open scoped Classical in
/-- A left inverse of `braneDerivative B y` (zero if the tangent map is not injective; it is
injective for every valid brane, `injective_braneDerivative`). -/
def braneLeftInverse (B : BraneData Iₛ Pt) (y : B.carrier) : Fibre →L[ℝ] B.modelSpace :=
  if h : Injective (braneDerivative B y) then
    LinearMap.toContinuousLinearMap (Classical.choose
      (LinearMap.exists_leftInverse_of_injective (braneDerivative B y).toLinearMap
        (LinearMap.ker_eq_bot.mpr h)))
  else 0

/-- The reading of a model vector in the brane chart `extChartAt B.model y`: the left inverse of
the tangent map of the embedding, followed by the derivative of the brane chart at `y`. -/
def braneChartReading (B : BraneData Iₛ Pt) (y : B.carrier) : Fibre →L[ℝ] B.modelSpace :=
  ((tangentSpaceCastModel 𝓘(ℝ, B.modelSpace) (extChartAt B.model y y)).toContinuousLinearMap.comp
    (mfderiv B.model 𝓘(ℝ, B.modelSpace) (extChartAt B.model y) y)).comp
    ((tangentSpaceCastModel B.model y).symm.toContinuousLinearMap.comp (braneLeftInverse B y))

/-- The tangent map of a valid brane is injective. -/
theorem injective_braneDerivative {B : BraneData Iₛ Pt} (hV : B.Valid hω) (y : B.carrier) :
    Injective (braneDerivative B y) := by
  have h : Injective (mfderiv B.model Iₛ B.embedding y) :=
    hV.2.1.isImmersion.mfderiv_injective (by simp) y
  intro a b hab
  exact h hab

theorem braneLeftInverse_braneDerivative {B : BraneData Iₛ Pt} (hV : B.Valid hω)
    (y : B.carrier) (v : B.modelSpace) :
    braneLeftInverse B y (braneDerivative B y v) = v := by
  have h := injective_braneDerivative hV y
  rw [braneLeftInverse, dite_eq_left_of_eq_true (eq_true h), LinearMap.coe_toContinuousLinearMap']
  exact LinearMap.congr_fun (Classical.choose_spec
    (LinearMap.exists_leftInverse_of_injective (braneDerivative B y).toLinearMap
      (LinearMap.ker_eq_bot.mpr h))) v

/-- The derivative of the brane chart at its own centre is the identity: the chart reading is the
left inverse of the tangent map. -/
theorem braneChartReading_eq {B : BraneData Iₛ Pt} (hV : B.Valid hω) (y : B.carrier) :
    braneChartReading B y = braneLeftInverse B y := by
  have := hV.1
  ext v
  simp only [braneChartReading, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, mfderiv_extChartAt_self]
  rfl

/-- **Reading of a brane-tangent vector.** If `v` is tangent to the brane at `B.embedding y`, its
reading is a brane vector whose image under the tangent map of the embedding at `y` is `v`. -/
theorem braneDerivative_reading {B : BraneData Iₛ Pt} (hV : B.Valid hω) {y : B.carrier}
    {x : Pt} (hy : B.embedding y = x) {v : TangentSpace Iₛ x} (hv : B.TangentAt x v) :
    tangentSpaceCast Iₛ (B.embedding y) x
      (mfderiv B.model Iₛ B.embedding y (braneChartReading B y (tangentSpaceCastModel Iₛ x v))) =
        v := by
  subst hy
  obtain ⟨y', hy', hmem⟩ := hv
  have hyy : y' = y := hV.2.1.isEmbedding.injective hy'
  subst hyy
  obtain ⟨t, ⟨w, rfl⟩, hw⟩ := Submodule.mem_map.mp hmem
  have hcast : tangentSpaceCastModel Iₛ (B.embedding y') v = braneDerivative B y' w := by
    rw [← hw]
    rfl
  rw [braneChartReading_eq hV, hcast, braneLeftInverse_braneDerivative hV]
  exact hw

/-- **Uniqueness of the reading.** A brane vector whose image under the tangent map of the
embedding at `y` is `v` is the chart reading of `v`. -/
theorem braneChartReading_unique {B : BraneData Iₛ Pt} (hV : B.Valid hω) {y : B.carrier}
    {x : Pt} {v : TangentSpace Iₛ x} (w : TangentSpace B.model y)
    (hw : tangentSpaceCast Iₛ (B.embedding y) x (mfderiv B.model Iₛ B.embedding y w) = v) :
    braneChartReading B y (tangentSpaceCastModel Iₛ x v) = w := by
  have hcast : tangentSpaceCastModel Iₛ x v = braneDerivative B y w := by
    rw [← hw]
    rfl
  rw [braneChartReading_eq hV, hcast, braneLeftInverse_braneDerivative hV]

/-- The chart reading of `v` is `mfderiv (extChartAt B.model y) y w` for every preimage `w`. -/
theorem braneChartReading_eq_mfderiv_extChartAt {B : BraneData Iₛ Pt} (hV : B.Valid hω)
    {y : B.carrier} {x : Pt} {v : TangentSpace Iₛ x} (w : TangentSpace B.model y)
    (hw : tangentSpaceCast Iₛ (B.embedding y) x (mfderiv B.model Iₛ B.embedding y w) = v) :
    braneChartReading B y (tangentSpaceCastModel Iₛ x v) =
      mfderiv B.model 𝓘(ℝ, B.modelSpace) (extChartAt B.model y) y w := by
  have := hV.1
  rw [braneChartReading_unique hV w hw, mfderiv_extChartAt_self]
  rfl

end BraneReading

/-! ### The node evaluation of a completed physical section -/

section Section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

variable {axes : Dart E → Vec3} {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}

/-- The inverse of the frame of the retained chart at its centre `0`, at the point `w`, as a map of
the model fibre. -/
def frameInverse (C : CompletedPhysicalSection G φ axes u δ) (w : ℝ × ℝ) : Fibre →L[ℝ] Fibre :=
  (tangentSpaceCastModel Iₛ (stripMap (C.chart.map 0) w)).toContinuousLinearMap.comp
    (C.chart.frame 0 w).symm.toContinuousLinearMap

/-- **The node evaluation** of a completed physical section at the point `w` of the closed strip,
in the brane `B` read in its chart at the base point `y`: the value of the variation at `w`, the
inverse of the frame of the chart at its centre, the brane chart reading. -/
def nodeEvaluation (C : CompletedPhysicalSection G φ axes u δ) (B : BraneData Iₛ Pt)
    (y : B.carrier) (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
    StripW1p δ C.planes 4 →L[ℝ] B.modelSpace :=
  (braneChartReading B y).comp ((frameInverse G φ C w).comp (pointValue C.tube w hw))

theorem nodeEvaluation_apply (C : CompletedPhysicalSection G φ axes u δ) (B : BraneData Iₛ Pt)
    (y : B.carrier) (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) (x : StripW1p δ C.planes 4) :
    nodeEvaluation G φ C B y w hw x =
      braneChartReading B y (tangentSpaceCastModel Iₛ (stripMap (C.chart.map 0) w)
        ((C.chart.frame 0 w).symm (C.tube.value x ⟨w, hw⟩))) :=
  rfl

/-- The node evaluation is bounded by the chart reading, the frame inverse and the value reader. -/
theorem norm_nodeEvaluation_le (C : CompletedPhysicalSection G φ axes u δ) (B : BraneData Iₛ Pt)
    (y : B.carrier) (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
    ‖nodeEvaluation G φ C B y w hw‖ ≤
      ‖braneChartReading B y‖ * (‖frameInverse G φ C w‖ * ‖C.tube.value‖) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_pointValue_le C.tube w hw) (norm_nonneg _))) (norm_nonneg _))

/-- **Defining property, every element of the source.** If the frame of the chart at its centre
takes the plane `Pl` at `w` exactly to the brane tangent space and every value at `w` lies in
`Pl`, then the image of the node evaluation under the tangent map of the embedding at a base point
`y` over the node is the frame-inverse of the value at the node. -/
theorem nodeEvaluation_spec (C : CompletedPhysicalSection G φ axes u δ) {B : BraneData Iₛ Pt}
    (hV : B.Valid hω) {y : B.carrier} {w : ℝ × ℝ} (hw : w ∈ Floer.closedStrip)
    {Pl : Submodule ℝ Fibre} (hy : B.embedding y = stripMap (C.chart.map 0) w)
    (hplane : ∀ v, C.chart.frame 0 w v ∈ Pl ↔ B.TangentAt (stripMap (C.chart.map 0) w) v)
    (hval : ∀ x : StripW1p δ C.planes 4, pointValue C.tube w hw x ∈ Pl)
    (x : StripW1p δ C.planes 4) :
    tangentSpaceCast Iₛ (B.embedding y) (stripMap (C.chart.map 0) w)
        (mfderiv B.model Iₛ B.embedding y (nodeEvaluation G φ C B y w hw x)) =
      (C.chart.frame 0 w).symm (C.tube.value x ⟨w, hw⟩) := by
  have hv : B.TangentAt (stripMap (C.chart.map 0) w)
      ((C.chart.frame 0 w).symm (C.tube.value x ⟨w, hw⟩)) := by
    refine (hplane _).1 ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hval x
  exact braneDerivative_reading hV hy hv

end Section

/-! ### The face strip: the retained section at the stationary strip of a chord -/

section Face

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

variable {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)

local notation "Cz" => selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)

/-- The lower node of the face strip lies over the start of the chord (for every `s₀`). -/
theorem stationarySection_endpoint_lower (s₀ : ℝ) :
    stripMap ((Cz).chart.map 0) (s₀, 0) = z.val chordStart := by
  change stripMap ((Cz).tube.map 0) (s₀, 0) = _
  rw [selectedSection_map_zero G φ P hw hs (chordStationaryStrip (P.data s) z)]
  change z.val (chordParameter 0) = z.val chordStart
  rw [show chordParameter 0 = chordStart from Set.projIcc_left (h := zero_le_one)]

/-- The upper node of the face strip lies over the end of the chord (for every `s₀`). -/
theorem stationarySection_endpoint_upper (s₀ : ℝ) :
    stripMap ((Cz).chart.map 0) (s₀, 1) = z.val chordFinish := by
  change stripMap ((Cz).tube.map 0) (s₀, 1) = _
  rw [selectedSection_map_zero G φ P hw hs (chordStationaryStrip (P.data s) z)]
  change z.val (chordParameter 1) = z.val chordFinish
  rw [show chordParameter 1 = chordFinish from Set.projIcc_right (h := zero_le_one)]

/-- Plane clause of the realization of the face section at its centre, lower side: the frame takes
the lower retained plane exactly to the tangent space of the vertex brane. -/
theorem stationarySection_lowerPlane (s₀ : ℝ) (v : TangentSpace Iₛ (stripMap ((Cz).chart.map 0)
    (s₀, 0))) :
    (Cz).chart.frame 0 (s₀, 0) v ∈ (Cz).planes false s₀ ↔
      (B₀).TangentAt (stripMap ((Cz).chart.map 0) (s₀, 0)) v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlower, -⟩ :=
    selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z)
  exact hlower 0 (Cz).tube.zero_mem_core s₀ v

/-- Plane clause of the realization of the face section at its centre, upper side: the frame takes
the upper retained plane exactly to the tangent space of the stage brane. -/
theorem stationarySection_upperPlane (s₀ : ℝ) (v : TangentSpace Iₛ (stripMap ((Cz).chart.map 0)
    (s₀, 1))) :
    (Cz).chart.frame 0 (s₀, 1) v ∈ (Cz).planes true s₀ ↔
      (nativeStageBrane s).TangentAt (stripMap ((Cz).chart.map 0) (s₀, 1)) v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hupper, -⟩ :=
    selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z)
  exact hupper 0 (Cz).tube.zero_mem_core s₀ v

/-- The vertex brane is a valid brane. -/
theorem vertexBrane_valid : (B₀).Valid hω :=
  JainFirst.Floer.V4.graphBranes_valid G φ _

/-- The base point over the start of the chord exists and is unique. -/
theorem existsUnique_lowerBasePoint :
    ∃! y : (B₀).carrier, (B₀).embedding y = z.val chordStart := by
  have hL : (B₀).support = G.vertexConstraint := NativeInterface.V2.graphBranes_support G φ _
  have hz : z.val chordStart ∈ (B₀).support := by
    rw [hL]
    exact z.property.1
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, hy, fun y' hy' ↦ (vertexBrane_valid G φ).2.1.isEmbedding.injective
    (hy'.trans hy.symm)⟩

/-- The base point over the end of the chord exists and is unique. -/
theorem existsUnique_upperBasePoint :
    ∃! y : (nativeStageBrane s).carrier, (nativeStageBrane s).embedding y = z.val chordFinish := by
  have hz : z.val chordFinish ∈ (nativeStageBrane s).support := by
    rw [nativeStageBrane_support s]
    exact z.property.2.1
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, hy, fun y' hy' ↦ (nativeStageBrane_valid s).2.1.isEmbedding.injective
    (hy'.trans hy.symm)⟩

/-- The base point of the vertex brane over the start of the chord (unique). -/
def lowerBasePoint : (B₀).carrier := (existsUnique_lowerBasePoint G φ P z).exists.choose

theorem lowerBasePoint_spec : (B₀).embedding (lowerBasePoint G φ P z) = z.val chordStart :=
  (existsUnique_lowerBasePoint G φ P z).exists.choose_spec

/-- Every base point over the start of the chord (e.g. the centre of a disc endpoint evaluation)
is the base point. -/
theorem eq_lowerBasePoint {y : (B₀).carrier} (hy : (B₀).embedding y = z.val chordStart) :
    y = lowerBasePoint G φ P z :=
  (existsUnique_lowerBasePoint G φ P z).unique hy (lowerBasePoint_spec G φ P z)

/-- The base point of the stage brane over the end of the chord (unique). -/
def upperBasePoint : (nativeStageBrane s).carrier :=
  (existsUnique_upperBasePoint G φ P z).exists.choose

theorem upperBasePoint_spec :
    (nativeStageBrane s).embedding (upperBasePoint G φ P z) = z.val chordFinish :=
  (existsUnique_upperBasePoint G φ P z).exists.choose_spec

/-- Every base point over the end of the chord is the base point. -/
theorem eq_upperBasePoint {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish) :
    y = upperBasePoint G φ P z :=
  (existsUnique_upperBasePoint G φ P z).unique hy (upperBasePoint_spec G φ P z)

/-- **(S1), lower side.** The node evaluation of the face strip at the lower node `(s₀, 0)`, with
values in the model space of the vertex brane read in its chart at the base point `y`. -/
def lowerNodeEvaluation (s₀ : ℝ) (y : (B₀).carrier) :
    StripW1p δ (Cz).planes 4 →L[ℝ] (B₀).modelSpace :=
  nodeEvaluation G φ (Cz) (B₀) y (s₀, 0) (lowerPoint_mem s₀)

/-- **(S1), upper side.** The node evaluation of the face strip at the upper node `(s₀, 1)`, with
values in the model space of the stage brane read in its chart at the base point `y`. -/
def upperNodeEvaluation (s₀ : ℝ) (y : (nativeStageBrane s).carrier) :
    StripW1p δ (Cz).planes 4 →L[ℝ] (nativeStageBrane s).modelSpace :=
  nodeEvaluation G φ (Cz) (nativeStageBrane s) y (s₀, 1) (upperPoint_mem s₀)

/-- **(S1) defining property, lower side, every element of the source.** For a base point `y` over
the start of the chord, the tangent map of the vertex brane at `y` sends the node evaluation of
`x` to the frame-inverse of the value of `x` at the lower node. -/
theorem lowerNodeEvaluation_spec (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (x : StripW1p δ (Cz).planes 4) :
    tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding y (lowerNodeEvaluation G φ P hw hs z s₀ y x)) =
      ((Cz).chart.frame 0 (s₀, 0)).symm ((Cz).tube.value x ⟨(s₀, 0), lowerPoint_mem s₀⟩) :=
  nodeEvaluation_spec G φ (Cz) (vertexBrane_valid G φ) (lowerPoint_mem s₀)
    (hy.trans (stationarySection_endpoint_lower G φ P hw hs z s₀).symm)
    (stationarySection_lowerPlane G φ P hw hs z s₀) (value_mem_planes_lower (Cz).tube s₀) x

/-- **(S1) defining property, upper side, every element of the source.** -/
theorem upperNodeEvaluation_spec (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish) (x : StripW1p δ (Cz).planes 4) :
    tangentSpaceCast Iₛ ((nativeStageBrane s).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 1))
        (mfderiv (nativeStageBrane s).model Iₛ (nativeStageBrane s).embedding y
          (upperNodeEvaluation G φ P hw hs z s₀ y x)) =
      ((Cz).chart.frame 0 (s₀, 1)).symm ((Cz).tube.value x ⟨(s₀, 1), upperPoint_mem s₀⟩) :=
  nodeEvaluation_spec G φ (Cz) (nativeStageBrane_valid s) (upperPoint_mem s₀)
    (hy.trans (stationarySection_endpoint_upper G φ P hw hs z s₀).symm)
    (stationarySection_upperPlane G φ P hw hs z s₀) (value_mem_planes_upper (Cz).tube s₀) x

/-- The frame-inverse of a smooth core variation at the lower node is tangent to the vertex
brane (plane clause of the chart realization). -/
theorem lowerNode_tangent (s₀ : ℝ) (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Cz).planes 4)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    (B₀).TangentAt (stripMap ((Cz).chart.map 0) (s₀, 0))
      (((Cz).chart.frame 0 (s₀, 0)).symm (ξ (s₀, 0))) := by
  refine (stationarySection_lowerPlane G φ P hw hs z s₀ _).1 ?_
  rw [ContinuousLinearEquiv.apply_symm_apply,
    ← pointValue_smooth (Cz).tube (s₀, 0) (lowerPoint_mem s₀) ξ x hξ hjet]
  exact value_mem_planes_lower (Cz).tube s₀ x

/-- The frame-inverse of a smooth core variation at the upper node is tangent to the stage brane
(plane clause of the chart realization). -/
theorem upperNode_tangent (s₀ : ℝ) (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Cz).planes 4)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    (nativeStageBrane s).TangentAt (stripMap ((Cz).chart.map 0) (s₀, 1))
      (((Cz).chart.frame 0 (s₀, 1)).symm (ξ (s₀, 1))) := by
  refine (stationarySection_upperPlane G φ P hw hs z s₀ _).1 ?_
  rw [ContinuousLinearEquiv.apply_symm_apply,
    ← pointValue_smooth (Cz).tube (s₀, 1) (upperPoint_mem s₀) ξ x hξ hjet]
  exact value_mem_planes_upper (Cz).tube s₀ x

/-- **(S1) defining property, lower side, smooth core variations.** For every smooth field `ξ` on
the closed strip whose weighted jet is `x`, the tangent map of the vertex brane at `y` sends the
node evaluation of `x` to `(C.chart.frame 0 (s₀, 0))⁻¹ (ξ (s₀, 0))`. -/
theorem lowerNodeEvaluation_smooth (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding y (lowerNodeEvaluation G φ P hw hs z s₀ y x)) =
      ((Cz).chart.frame 0 (s₀, 0)).symm (ξ (s₀, 0)) := by
  rw [lowerNodeEvaluation_spec G φ P hw hs z s₀ hy x]
  exact congrArg ((Cz).chart.frame 0 (s₀, 0)).symm
    (pointValue_smooth (Cz).tube (s₀, 0) (lowerPoint_mem s₀) ξ x hξ hjet)

/-- **(S1) defining property, upper side, smooth core variations.** -/
theorem upperNodeEvaluation_smooth (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast Iₛ ((nativeStageBrane s).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 1))
        (mfderiv (nativeStageBrane s).model Iₛ (nativeStageBrane s).embedding y
          (upperNodeEvaluation G φ P hw hs z s₀ y x)) =
      ((Cz).chart.frame 0 (s₀, 1)).symm (ξ (s₀, 1)) := by
  rw [upperNodeEvaluation_spec G φ P hw hs z s₀ hy x]
  exact congrArg ((Cz).chart.frame 0 (s₀, 1)).symm
    (pointValue_smooth (Cz).tube (s₀, 1) (upperPoint_mem s₀) ξ x hξ hjet)

/-- **(S1) the brane-chart reading, lower side.** For a smooth core variation `ξ` with weighted
jet `x`, the node evaluation is `mfderiv (extChartAt B₀.model y) y w` for every brane vector `w`
at `y` whose image under the tangent map of the embedding is `(C.chart.frame 0 (s₀, 0))⁻¹ (ξ (s₀,
0))` (such `w` exists and is unique, `lowerNodeEvaluation_smooth`): the reading of the
intrinsic disc endpoint evaluation in the same chart. -/
theorem lowerNodeEvaluation_eq_mfderiv_extChartAt (s₀ : ℝ) {y : (B₀).carrier}
    (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) (w : TangentSpace (B₀).model y)
    (hw' : tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 0))
      (mfderiv (B₀).model Iₛ (B₀).embedding y w) = ((Cz).chart.frame 0 (s₀, 0)).symm (ξ (s₀, 0))) :
    lowerNodeEvaluation G φ P hw hs z s₀ y x =
      mfderiv (B₀).model 𝓘(ℝ, (B₀).modelSpace) (extChartAt (B₀).model y) y w := by
  rw [lowerNodeEvaluation, nodeEvaluation_apply,
    show (Cz).tube.value x ⟨(s₀, 0), lowerPoint_mem s₀⟩ = ξ (s₀, 0) from
      pointValue_smooth (Cz).tube (s₀, 0) (lowerPoint_mem s₀) ξ x hξ hjet]
  exact braneChartReading_eq_mfderiv_extChartAt (vertexBrane_valid G φ) w hw'

/-- **(S1) the brane-chart reading, upper side.** -/
theorem upperNodeEvaluation_eq_mfderiv_extChartAt (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) (w : TangentSpace (nativeStageBrane s).model y)
    (hw' : tangentSpaceCast Iₛ ((nativeStageBrane s).embedding y)
      (stripMap ((Cz).chart.map 0) (s₀, 1))
      (mfderiv (nativeStageBrane s).model Iₛ (nativeStageBrane s).embedding y w) =
        ((Cz).chart.frame 0 (s₀, 1)).symm (ξ (s₀, 1))) :
    upperNodeEvaluation G φ P hw hs z s₀ y x =
      mfderiv (nativeStageBrane s).model 𝓘(ℝ, (nativeStageBrane s).modelSpace)
        (extChartAt (nativeStageBrane s).model y) y w := by
  rw [upperNodeEvaluation, nodeEvaluation_apply,
    show (Cz).tube.value x ⟨(s₀, 1), upperPoint_mem s₀⟩ = ξ (s₀, 1) from
      pointValue_smooth (Cz).tube (s₀, 1) (upperPoint_mem s₀) ξ x hξ hjet]
  exact braneChartReading_eq_mfderiv_extChartAt (nativeStageBrane_valid s) w hw'

/-- **(S1) the physical meaning, lower side.** For a smooth core variation `ξ` with weighted jet
`x`, the actual map at the lower node of the states `t • x` of the retained chart has derivative
at `t = 0` the image of the node evaluation of `x` under the tangent map of the vertex brane: the
same shape as the state-variation clause of the disc endpoint geometry. -/
theorem lowerNodeEvaluation_variation (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ stripMap ((Cz).chart.map (t • x)) (s₀, 0)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Cz).chart.map 0) (s₀, 0))
          (mfderiv (B₀).model Iₛ (B₀).embedding y
            (lowerNodeEvaluation G φ P hw hs z s₀ y x)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hvar, -⟩ :=
    selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z)
  have h := hvar 0 (Cz).tube.zero_mem_core ξ x hξ hjet (s₀, 0) (lowerPoint_mem s₀)
  rw [lowerNodeEvaluation_smooth G φ P hw hs z s₀ hy ξ x hξ hjet]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only [zero_add])

/-- **(S1) the physical meaning, upper side.** -/
theorem upperNodeEvaluation_variation (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Cz).planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ stripMap ((Cz).chart.map (t • x)) (s₀, 1)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast Iₛ ((nativeStageBrane s).embedding y)
          (stripMap ((Cz).chart.map 0) (s₀, 1))
          (mfderiv (nativeStageBrane s).model Iₛ (nativeStageBrane s).embedding y
            (upperNodeEvaluation G φ P hw hs z s₀ y x)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hvar, -⟩ :=
    selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z)
  have h := hvar 0 (Cz).tube.zero_mem_core ξ x hξ hjet (s₀, 1) (upperPoint_mem s₀)
  rw [upperNodeEvaluation_smooth G φ P hw hs z s₀ hy ξ x hξ hjet]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only [zero_add])

/-! ### (S2) The strip inverse -/

/-- **(S2) The strip inverse**: the inverse of the retained linearization of the face strip. -/
def stripInverse : StripLp (E := Fibre) 4 →L[ℝ] StripW1p δ (Cz).planes 4 :=
  (Cz).linearization.inverse

/-- **(S2)** The strip inverse is a two-sided inverse of the retained linearization at the
stationary strip (`stationaryRetainedLinearizationInvertible`). -/
theorem stripInverse_spec :
    (Cz).linearization.comp (stripInverse G φ P hw hs z) = ContinuousLinearMap.id ℝ _ ∧
      (stripInverse G φ P hw hs z).comp (Cz).linearization = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨e, he⟩ := stationaryRetainedLinearizationInvertible G φ axes F aL P δ hw s hs z z
    (chordStationaryStrip (P.data s) z) (chordStationaryStrip_not_nonstationary G z)
  unfold stripInverse
  rw [← he, ContinuousLinearMap.inverse_equiv]
  constructor
  · ext v
    simp
  · ext v
    simp

/-- **(S2)** `D_strip ∘ Q_strip = id`, with `D_strip` the full derivative at `0` of the retained
chart (`selectedSection_fderiv_eq_linearization`). -/
theorem fderiv_comp_stripInverse :
    (fderiv ℝ (Cz).chart.sectionMap 0).comp (stripInverse G φ P hw hs z) =
      ContinuousLinearMap.id ℝ _ := by
  rw [selectedSection_fderiv_eq_linearization G φ P hw hs (chordStationaryStrip (P.data s) z)]
  exact (stripInverse_spec G φ P hw hs z).1

end Face

end JainFirst.Unconditional.DiscRightInverse
