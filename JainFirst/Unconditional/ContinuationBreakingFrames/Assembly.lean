module

public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-!
# The retained frames of one compact sphere-product breaking (roadmap R3)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

* Rotation features: for a fixed point `p₀` of the sphere product, the compact set
  `rotationFeatures p₀` of the frame features `(t, rotated p₀, readMap p₀ Ms)`, `t ∈ [0, 1]`,
  `Ms` a family of rotations; every one of them is an ACTUAL frame feature of the sphere-product
  inclusion (`actualFrameFeature_rotationFeature`). The features of the rotation field of a
  preglue whose midpoint value is `p₀` lie in this set, for every neck length.
* Boundary positions: one compact set of lower and one of upper boundary positions of all long
  preglues (`exists_negative_boundaryCompacts`, `exists_positive_boundaryCompacts`).
* `NegativeCompactFrames` / `PositiveCompactFrames`: the TYPE of admissible retained families of a
  sphere-product breaking — a `NegativeBreakingFrames` / `PositiveBreakingFrames` family of
  Interfaces.lean together with the data that produced its frames, as fields: the rotation flow, the
  spliced frames (`NegativeSplicedFrames`: fixed certified transports `Tu`, `Tw` of the two
  straightened pieces, the spliced rotation field of every preglue with its `R`-uniform derivative
  bound, the alignments and the O3 identities off the splice window), the fixed clock, the readout
  identities at the centre of the fixed features, and `features_eq` (the retained frame IS the
  ambient frame of the spliced rotation field). Consequences about every member (hence about the
  retained one): `frame_beyond`, `frame_central` (O3), `features_frame` (retained frame matrix =
  `readMap (w(½,½))` of the spliced rotation matrices), `features_frame_beyond`,
  `features_frame_central`, `ambientFrame_bound` (its `R`-uniform derivative bound); `mono`.
* `nonempty_negativeCompactFrames`, `nonempty_positiveCompactFrames`: for a member of an admissible
  continuation family on the sphere product with two fixed embedded branes, an exact collar,
  chord-flow coordinates whose flow is a rotation flow, and pieces with bounded ambient first jet,
  such a family exists (structured conclusion), about the literal preglue family, with tube radius,
  readout, feature set, coefficient domain, coefficient maps and background set fixed before the
  neck length (`exists_uniformFramedSections`), frames from the spliced rotation fields
  (`NegativeSplicedFrames`, R2). Per-`R` choice of the sections; no continuity in `R`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

/-! ## Rotation features -/

section Features

variable {D : Type} [Fintype D]

local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

/-- The rotated position: `(Ms d · p₀ d)_d` in the ambient space. -/
def rotPos (p₀ : D → UnitSphere) (Ms : D → M₃) : D → Vec3 :=
  fun d ↦ (eL).symm (Ms d *ᵥ rawPt (p₀ d))

theorem continuous_rotPos (p₀ : D → UnitSphere) : Continuous (rotPos p₀) :=
  continuous_pi fun d ↦ (eL).symm.continuous.comp
    ((continuous_apply d).matrix_mulVec continuous_const)

/-- The rotation feature `(t, rotated p₀, readMap p₀ Ms)`. -/
def rotationFeature (p₀ : D → UnitSphere) (p : ℝ × (D → M₃)) : Base :=
  (p.1, rotPos p₀ p.2, RotationField.readMap p₀ p.2)

theorem continuous_rotationFeature (p₀ : D → UnitSphere) : Continuous (rotationFeature p₀) :=
  continuous_fst.prodMk (((continuous_rotPos p₀).comp continuous_snd).prodMk
    ((RotationField.readMap p₀).continuous.comp continuous_snd))

/-- The families of rotations. -/
def rotationFamilies (D : Type) : Set (D → M₃) := {Ms | ∀ d, Ms d ∈ SO₃}

theorem isCompact_rotationFamilies : IsCompact (rotationFamilies D) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : rotationFamilies D = ⋂ d : D, (fun Ms : D → M₃ ↦ Ms d) ⁻¹' (SO₃ : Set M₃) := by
      ext Ms
      simp [rotationFamilies]
    rw [this]
    exact isClosed_iInter fun d ↦
      TauCeti.Matrix.isClosed_specialOrthogonalGroup.preimage (continuous_apply d)
  · refine (Metric.isBounded_iff_subset_closedBall (0 : D → M₃)).2 ⟨3, fun Ms hMs ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun d ↦ norm_le_three_of_mem (hMs d)

/-- The compact set of rotation features over `t ∈ [0, 1]`. -/
def rotationFeatures (p₀ : D → UnitSphere) : Set Base :=
  rotationFeature p₀ '' (Icc (0 : ℝ) 1 ×ˢ rotationFamilies D)

theorem isCompact_rotationFeatures (p₀ : D → UnitSphere) : IsCompact (rotationFeatures p₀) :=
  (isCompact_Icc.prod isCompact_rotationFamilies).image (continuous_rotationFeature p₀)

theorem norm_rotationFeature_le (p₀ : D → UnitSphere) {f : Base} (hf : f ∈ rotationFeatures p₀) :
    ‖f.2.2‖ ≤ ‖RotationField.readMap p₀‖ * 3 := by
  obtain ⟨⟨t, Ms⟩, ⟨-, hMs⟩, rfl⟩ := hf
  refine ((RotationField.readMap p₀).le_opNorm Ms).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun d ↦ norm_le_three_of_mem (hMs d)

/-- The rotations of a family. -/
def toRotations (Ms : D → M₃) (h : ∀ d, Ms d ∈ SO₃) : D → SO₃ := fun d ↦ ⟨Ms d, h d⟩

/-- The tangent frame at a rotated point: the differential of the product rotation on the fixed
model tangent at `p₀`. -/
def rotTangent (p₀ : D → UnitSphere) (rots : D → SO₃) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (TiltedTorus.productRotation rots p₀) :=
  (tangentSpaceCastModel Iₛ p₀).symm.trans
    ((TiltedTorus.productRotation rots).mfderivToContinuousLinearEquiv (by simp) p₀)

theorem rotTangent_apply (p₀ : D → UnitSphere) (rots : D → SO₃) (v : Fibre) :
    rotTangent p₀ rots v = mfderiv Iₛ Iₛ (TiltedTorus.productRotation rots) p₀
      ((tangentSpaceCastModel Iₛ p₀).symm v) := by
  rw [rotTangent, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

/-- The ambient image of the rotated tangent frame is the matrix action on the fixed tangent. -/
theorem rotTangent_ambient (p₀ : D → UnitSphere) (rots : D → SO₃) (v : Fibre) (d : D) :
    ofLp ((mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D)
      (TiltedTorus.productRotation rots p₀) (rotTangent p₀ rots v)) d) =
      (rots d : M₃) *ᵥ sphereRawTangent (p₀ d) (v d) := by
  rw [sphereProductInclusion_mfderiv_apply]
  change sphereRawTangent (TiltedTorus.productRotation rots p₀ d) (rotTangent p₀ rots v d) = _
  have hd := TiltedTorus.mfderiv_productRotation rots p₀
    ((tangentSpaceCastModel Iₛ p₀).symm v) d
  have hframe : (rotTangent p₀ rots v d : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (rots d)) (p₀ d) (v d) :
        EuclideanSpace ℝ (Fin 2)) := by
    rw [rotTangent_apply]
    exact hd
  rw [hframe]
  exact sphereRawTangent_sphereRotation _ _ _

theorem sphereIncl_productRotation (p₀ : D → UnitSphere) (rots : D → SO₃) :
    cobordismFixedBoundary_sphereProductInclusion D (TiltedTorus.productRotation rots p₀) =
      rotPos p₀ (fun d ↦ (rots d : M₃)) := by
  funext d
  apply (eL).injective
  simp only [rotPos, ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
  rw [show TiltedTorus.productRotation rots p₀ d = TiltedTorus.sphereRotation (rots d) (p₀ d) from
    rfl]
  exact TiltedTorus.sphereRotation_coordinates _ _

/-- **Every rotation feature is an actual frame feature** of the sphere-product inclusion. -/
theorem actualFrameFeature_rotationFeature (p₀ : D → UnitSphere) {f : Base}
    (hf : f ∈ rotationFeatures p₀) :
    ActualFrameFeature (cobordismFixedBoundary_sphereProductInclusion D) f := by
  obtain ⟨⟨t, Ms⟩, ⟨-, hMs⟩, rfl⟩ := hf
  let rots := toRotations Ms hMs
  refine ⟨TiltedTorus.productRotation rots p₀, sphereIncl_productRotation p₀ rots,
    rotTangent p₀ rots, fun v ↦ ?_⟩
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  funext d
  apply ofLp_injective (p := 2)
  change ofLp (continuationRetainedReadRotation (p₀ d) (Ms d) (v d)) = _
  rw [continuationRetainedReadRotation_apply, rotTangent_ambient]
  rfl

/-- The features of the ambient frame of a rotation field whose map has midpoint value `p₀` are
rotation features. -/
theorem feature_mem_rotationFeatures {P : C(Square, D → UnitSphere)} (RF : RotationField P)
    {p₀ : D → UnitSphere} (hmid : P (mid, mid) = p₀) (q : Square) :
    cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D) P
      RF.ambientFrame.matrix q ∈ rotationFeatures p₀ := by
  subst hmid
  refine ⟨((q.2 : ℝ), RF.matrixMap q), ⟨q.2.property, fun d ↦ RF.orthogonal d q⟩, ?_⟩
  change ((q.2 : ℝ), rotPos (P (mid, mid)) (RF.matrixMap q),
    RotationField.readMap (P (mid, mid)) (RF.matrixMap q)) =
    ((q.2 : ℝ), cobordismFixedBoundary_sphereProductInclusion D (P q), RF.ambientFrame.matrix q)
  rw [RF.ambientFrame_matrix, ← RotationField.readMap_apply]
  congr 2
  funext d
  apply (eL).injective
  simp only [rotPos, ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
  exact RF.transport d q

end Features

/-! ## Compact sets of boundary positions -/

section Boundary

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}

/-- The chart image of a compact piece of the lower plane lies in the lower set. -/
theorem chartSymm_lowerPlane_mem {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {v : V} (hv : v ∈ C.chart.target) (hQ : v ∈ C.lowerPlane) :
    C.chart.toOpenPartialHomeomorph.symm v ∈ L₀ := by
  have hs := C.chart.toOpenPartialHomeomorph.map_target hv
  refine (C.lower_image hs).mp ?_
  rw [C.chart.toOpenPartialHomeomorph.right_inv hv]
  exact hQ

/-- The chart image of a compact piece of the upper plane lies in the moved upper set. -/
theorem chartSymm_upperPlane_mem {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {v : V} (hv : v ∈ C.chart.target) (hQ : v ∈ C.upperPlane) :
    C.flow 1 (C.chart.toOpenPartialHomeomorph.symm v) ∈ L₁ := by
  have hs := C.chart.toOpenPartialHomeomorph.map_target hv
  have h : C.chart.toOpenPartialHomeomorph.symm v ∈ C.flow 1 ⁻¹' L₁ := by
    refine (C.upper_image hs).mp ?_
    rw [C.chart.toOpenPartialHomeomorph.right_inv hv]
    exact hQ
  exact h

/-- The fixed compact candidate sets of boundary positions. -/
def boundaryCompact₀ {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (a b : C(Square, M)) (ε : ℝ) : Set M :=
  range (fun c ↦ a (c, chordStart)) ∪ range (fun c ↦ b (c, chordStart)) ∪
    C.chart.toOpenPartialHomeomorph.symm '' ((C.lowerPlane : Set V) ∩ closedBall 0 (2 * ε))

/-- The fixed compact candidate sets of upper boundary positions. -/
def boundaryCompact₁ {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (a b : C(Square, M)) (ε : ℝ) : Set M :=
  range (fun c ↦ a (c, chordFinish)) ∪ range (fun c ↦ b (c, chordFinish)) ∪
    C.flow 1 '' (C.chart.toOpenPartialHomeomorph.symm '' ((C.upperPlane : Set V) ∩
      closedBall 0 (2 * ε)))

theorem isCompact_boundaryCompact₀ {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (a b : C(Square, M)) {ε : ℝ} (hball : closedBall (0 : V) (2 * ε) ⊆ C.chart.target) :
    IsCompact (boundaryCompact₀ C a b ε) := by
  refine ((isCompact_range (a.continuous.comp (continuous_id.prodMk continuous_const))).union
    (isCompact_range (b.continuous.comp (continuous_id.prodMk continuous_const)))).union ?_
  exact ((isCompact_closedBall _ _).inter_left (Submodule.isClosed_of_finiteDimensional _)).image_of_continuousOn
    (C.chart.toOpenPartialHomeomorph.continuousOn_symm.mono (inter_subset_right.trans hball))

theorem isCompact_boundaryCompact₁ {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (a b : C(Square, M)) {ε : ℝ} (hball : closedBall (0 : V) (2 * ε) ⊆ C.chart.target) :
    IsCompact (boundaryCompact₁ C a b ε) := by
  refine ((isCompact_range (a.continuous.comp (continuous_id.prodMk continuous_const))).union
    (isCompact_range (b.continuous.comp (continuous_id.prodMk continuous_const)))).union ?_
  refine (((isCompact_closedBall _ _).inter_left
    (Submodule.isClosed_of_finiteDimensional _)).image_of_continuousOn
    (C.chart.toOpenPartialHomeomorph.continuousOn_symm.mono (inter_subset_right.trans hball))).image
    ?_
  exact C.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem boundaryCompact₀_subset {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {a b : C(Square, M)} (ha : ∀ c, a (c, chordStart) ∈ L₀) (hb : ∀ c, b (c, chordStart) ∈ L₀)
    {ε : ℝ} (hball : closedBall (0 : V) (2 * ε) ⊆ C.chart.target) :
    boundaryCompact₀ C a b ε ⊆ L₀ := by
  rintro _ ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨v, ⟨hvQ, hvB⟩, rfl⟩)
  · exact ha c
  · exact hb c
  · exact chartSymm_lowerPlane_mem C (hball hvB) hvQ

theorem boundaryCompact₁_subset {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {a b : C(Square, M)} (ha : ∀ c, a (c, chordFinish) ∈ L₁) (hb : ∀ c, b (c, chordFinish) ∈ L₁)
    {ε : ℝ} (hball : closedBall (0 : V) (2 * ε) ⊆ C.chart.target) :
    boundaryCompact₁ C a b ε ⊆ L₁ := by
  rintro _ ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨_, ⟨v, ⟨hvQ, hvB⟩, rfl⟩, rfl⟩)
  · exact ha c
  · exact hb c
  · exact chartSymm_upperPlane_mem C (hball hvB) hvQ

variable {input output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}

/-- **Boundary positions (negative breaking).** One compact set of lower and one of upper boundary
positions, inside the two boundary sets, contains the boundary of every long preglue. -/
theorem exists_negative_boundaryCompacts (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val) (u : Strip P x y)
    (hcol : NegativeExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁) :
    ∃ K₀ K₁ : Set M, IsCompact K₀ ∧ K₀ ⊆ L₀ ∧ IsCompact K₁ ∧ K₁ ⊆ L₁ ∧
      ∀ᶠ R : ℝ in atTop, ∀ c, negativeBreakingPreglue C w u R (c, chordStart) ∈ K₀ ∧
        negativeBreakingPreglue C w u R (c, chordFinish) ∈ K₁ := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨boundaryCompact₀ C u.map w.map ε, boundaryCompact₁ C u.map w.map ε,
    isCompact_boundaryCompact₀ C _ _ hball,
    boundaryCompact₀_subset C (fun c ↦ u.atLower c) (fun c ↦ w.atLower c) hball,
    isCompact_boundaryCompact₁ C _ _ hball,
    boundaryCompact₁_subset C (fun c ↦ u.atUpper c) (fun c ↦ w.atUpper c) hball, ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro c
  by_cases hb : c ≤ stripParameter (-(R / 2) - 1)
  · rw [hA.beyond_compact (c, chordStart) hb, hA.beyond_compact (c, chordFinish) hb,
      compactStripShift_apply, compactStripShift_apply]
    exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), Or.inl (Or.inl ⟨_, rfl⟩)⟩
  by_cases hc : stripParameter (-(R / 2) + 1) ≤ c
  · rw [hA.central_compact (c, chordStart) hc, hA.central_compact (c, chordFinish) hc]
    exact ⟨Or.inl (Or.inr ⟨_, rfl⟩), Or.inl (Or.inr ⟨_, rfl⟩)⟩
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (p := (c, chordStart)) (lt_of_not_ge hb)
    (lt_of_not_ge hc)
  have hcs : c = stripParameter s := congrArg Prod.fst hp
  subst hcs
  have hwin : |s + R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : ((s, (0 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h1 : ((s, (1 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  obtain ⟨hus0, hun0, hws0, hwn0⟩ := hW (s, 0) (by simp) (le_of_lt hwin)
  obtain ⟨hus1, hun1, hws1, hwn1⟩ := hW (s, 1) (by simp) (le_of_lt hwin)
  have hsp (t : ℝ) : ((s, t) + (R, 0) : Point) = (s + R, t) := Prod.ext rfl (add_zero t)
  constructor
  · rw [← stripMap_lower, hA.formula _ h0]
    unfold ChordFlowCoordinates.negativeFormula
    rw [C.flow_zero, C.negativeSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (norm_cutoff_combination_lt hun0 hwn0 _).le⟩,
      rfl⟩
    have hu : C.straight u.map ((s, (0 : ℝ)) + (R, 0)) ∈ L₀ := by
      rw [hsp, C.straight_lower, stripMap_lower]
      exact u.atLower _
    have hw : C.straight w.map (s, (0 : ℝ)) ∈ L₀ := by
      rw [C.straight_lower, stripMap_lower]
      exact w.atLower _
    exact C.lowerPlane.add_mem (C.lowerPlane.smul_mem _ ((C.lower_image hus0).mpr hu))
      (C.lowerPlane.smul_mem _ ((C.lower_image hws0).mpr hw))
  · rw [← stripMap_upper, hA.formula _ h1]
    unfold ChordFlowCoordinates.negativeFormula
    rw [C.negativeSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr
      (norm_cutoff_combination_lt hun1 hwn1 _).le⟩, rfl⟩, rfl⟩
    have hu : C.straight u.map ((s, (1 : ℝ)) + (R, 0)) ∈ C.flow 1 ⁻¹' L₁ := by
      rw [hsp]
      change C.back 1 (stripMap u.map (s + R, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
    have hw : C.straight w.map (s, (1 : ℝ)) ∈ C.flow 1 ⁻¹' L₁ := by
      change C.back 1 (stripMap w.map (s, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (w.atUpper _)
    exact C.upperPlane.add_mem (C.upperPlane.smul_mem _ ((C.upper_image hus1).mpr hu))
      (C.upperPlane.smul_mem _ ((C.upper_image hws1).mpr hw))

/-- **Boundary positions (positive breaking).** One compact set of lower and one of upper boundary
positions, inside the two boundary sets, contains the boundary of every long preglue. -/
theorem exists_positive_boundaryCompacts (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output) (u : Strip P y x)
    (hcol : PositiveExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁) :
    ∃ K₀ K₁ : Set M, IsCompact K₀ ∧ K₀ ⊆ L₀ ∧ IsCompact K₁ ∧ K₁ ⊆ L₁ ∧
      ∀ᶠ R : ℝ in atTop, ∀ c, positiveBreakingPreglue C w u R (c, chordStart) ∈ K₀ ∧
        positiveBreakingPreglue C w u R (c, chordFinish) ∈ K₁ := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨boundaryCompact₀ C u.map w.map ε, boundaryCompact₁ C u.map w.map ε,
    isCompact_boundaryCompact₀ C _ _ hball,
    boundaryCompact₀_subset C (fun c ↦ u.atLower c) (fun c ↦ w.atLower c) hball,
    isCompact_boundaryCompact₁ C _ _ hball,
    boundaryCompact₁_subset C (fun c ↦ u.atUpper c) (fun c ↦ w.atUpper c) hball, ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro c
  by_cases hb : stripParameter (R / 2 + 1) ≤ c
  · rw [hA.beyond_compact (c, chordStart) hb, hA.beyond_compact (c, chordFinish) hb,
      compactStripShift_apply, compactStripShift_apply]
    exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), Or.inl (Or.inl ⟨_, rfl⟩)⟩
  by_cases hc : c ≤ stripParameter (R / 2 - 1)
  · rw [hA.central_compact (c, chordStart) hc, hA.central_compact (c, chordFinish) hc]
    exact ⟨Or.inl (Or.inr ⟨_, rfl⟩), Or.inl (Or.inr ⟨_, rfl⟩)⟩
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (p := (c, chordStart)) (lt_of_not_ge hc)
    (lt_of_not_ge hb)
  have hcs : c = stripParameter s := congrArg Prod.fst hp
  subst hcs
  have hwin : |s - R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : ((s, (0 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h1 : ((s, (1 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  obtain ⟨hws0, hwn0, hus0, hun0⟩ := hW (s, 0) (by simp) (le_of_lt hwin)
  obtain ⟨hws1, hwn1, hus1, hun1⟩ := hW (s, 1) (by simp) (le_of_lt hwin)
  have hsp (t : ℝ) : ((s, t) - (R, 0) : Point) = (s - R, t) := Prod.ext rfl (sub_zero t)
  constructor
  · rw [← stripMap_lower, hA.formula _ h0]
    unfold ChordFlowCoordinates.positiveFormula
    rw [C.flow_zero, C.positiveSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (norm_cutoff_combination_lt hwn0 hun0 _).le⟩,
      rfl⟩
    have hu : C.straight u.map ((s, (0 : ℝ)) - (R, 0)) ∈ L₀ := by
      rw [hsp, C.straight_lower, stripMap_lower]
      exact u.atLower _
    have hw : C.straight w.map (s, (0 : ℝ)) ∈ L₀ := by
      rw [C.straight_lower, stripMap_lower]
      exact w.atLower _
    exact C.lowerPlane.add_mem (C.lowerPlane.smul_mem _ ((C.lower_image hws0).mpr hw))
      (C.lowerPlane.smul_mem _ ((C.lower_image hus0).mpr hu))
  · rw [← stripMap_upper, hA.formula _ h1]
    unfold ChordFlowCoordinates.positiveFormula
    rw [C.positiveSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr
      (norm_cutoff_combination_lt hwn1 hun1 _).le⟩, rfl⟩, rfl⟩
    have hu : C.straight u.map ((s, (1 : ℝ)) - (R, 0)) ∈ C.flow 1 ⁻¹' L₁ := by
      rw [hsp]
      change C.back 1 (stripMap u.map (s - R, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
    have hw : C.straight w.map (s, (1 : ℝ)) ∈ C.flow 1 ⁻¹' L₁ := by
      change C.back 1 (stripMap w.map (s, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (w.atUpper _)
    exact C.upperPlane.add_mem (C.upperPlane.smul_mem _ ((C.upper_image hws1).mpr hw))
      (C.upperPlane.smul_mem _ ((C.upper_image hus1).mpr hu))

end Boundary

/-! ## The retained frames of one compact breaking -/

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance assemblyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The fixed compact sets of ambient boundary positions on the two embedded branes. -/
theorem image_sphereIncl_subset {N : Type} {Hn : Type} {Bn : Type} [NormedAddCommGroup Bn]
    [NormedSpace ℝ Bn] [TopologicalSpace Hn] {In : ModelWithCorners ℝ Bn Hn} [TopologicalSpace N]
    [ChartedSpace Hn N]
    (j : SmoothEmbedding In (sphereProductModel D) ∞ N (D → UnitSphere)) {K₀ : Set (D → UnitSphere)}
    (hK : K₀ ⊆ range j) :
    cobordismFixedBoundary_sphereProductInclusion D '' K₀ ⊆
      range (cobordismFixedBoundary_sphereProductInclusion D ∘ j) := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨n, hn⟩ := hK hk
  exact ⟨n, by simp only [Function.comp_apply, hn]⟩

/-! ### The types of admissible retained families of a compact breaking -/

/-- **The admissible retained frames of a negative sphere-product breaking** (the TYPE of which
one member is retained). A `NegativeBreakingFrames` family read by the sphere-product inclusion,
together with the data that produced its frames: the rotation flow `flow` of the chord-flow
coordinates; the spliced frames `spliced` (fixed certified transports `Tu`, `Tw` of the two
straightened pieces, the spliced rotation field `spliced.field R` of every preglue, its derivative
bound `frameBound` and the ambient preglue bound `mapBound` fixed before `R`, the alignments and
the O3 identities `field_left`, `field_right` off the splice window); the fixed bounded clock; the
readout identities at the centre of every fixed feature (position and frame matrix); the frame
parts of the fixed features among the rotation features at the midpoint of `w`; and
`features_eq`: the retained features at `R` are the clock and the frame features of the ambient
frame of `spliced.field R` along the preglue, i.e. the retained frame IS that ambient frame. The
sections are a per-`R` choice; no continuity in `R` is stated
(`continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member). -/
structure NegativeCompactFrames
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
    (lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere))
    (δ : ℝ) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) extends
    NegativeBreakingFrames (cobordismFixedBoundary_sphereProductInclusion D) Feature lowerBrane
      upperBrane δ C w u where
  /-- The rotation flow of the chord-flow coordinates. -/
  flow : ChordRotationFlow C
  /-- The spliced frames: fixed transports, spliced fields, bounds, alignments, O3 identities. -/
  spliced : NegativeSplicedFrames C w u flow
  spliced_start : spliced.start ≤ start
  /-- The fixed bounded clock. -/
  clock : C(Square, ℝ)
  clock_eq : stripMap clock = fun z : Point ↦ continuationBoundedLength 1 z.1
  /-- The frame part of a feature is its second component. -/
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  /-- At the centre of every fixed feature the readout is the position and its vertical derivative
  is the frame matrix. -/
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f, 0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) =
      f.2.2.2
  /-- The frame parts of the fixed features are rotation features at the midpoint of `w`. -/
  featureSet_rotation : ∀ f ∈ coefficients.featureSet, f.2 ∈ rotationFeatures (w.map (mid, mid))
  /-- **The retained frame is the ambient frame of the spliced rotation field.** -/
  features_eq : ∀ (R : ℝ) (hR : start ≤ R), (frames R hR).features =
    clock.prodMk (cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D)
      (negativeBreakingPreglue C w u R)
      (spliced.field R (spliced_start.trans hR)).ambientFrame.matrix)

/-- **The admissible retained frames of a positive sphere-product breaking** (the TYPE of which one
member is retained): as `NegativeCompactFrames`, for the positive preglue family. Per-`R` choice; no
continuity in `R`. -/
structure PositiveCompactFrames
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
    (lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere))
    (δ : ℝ) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) extends
    PositiveBreakingFrames (cobordismFixedBoundary_sphereProductInclusion D) Feature lowerBrane
      upperBrane δ C w u where
  /-- The rotation flow of the chord-flow coordinates. -/
  flow : ChordRotationFlow C
  /-- The spliced frames: fixed transports, spliced fields, bounds, alignments, O3 identities. -/
  spliced : PositiveSplicedFrames C w u flow
  spliced_start : spliced.start ≤ start
  /-- The fixed bounded clock. -/
  clock : C(Square, ℝ)
  clock_eq : stripMap clock = fun z : Point ↦ continuationBoundedLength 1 z.1
  /-- The frame part of a feature is its second component. -/
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2
  /-- At the centre of every fixed feature the readout is the position and its vertical derivative
  is the frame matrix. -/
  readout_centre : ∀ f ∈ coefficients.featureSet, coefficients.readout (f, 0) = f.2.2.1 ∧
    (fderiv ℝ coefficients.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) =
      f.2.2.2
  /-- The frame parts of the fixed features are rotation features at the midpoint of `w`. -/
  featureSet_rotation : ∀ f ∈ coefficients.featureSet, f.2 ∈ rotationFeatures (w.map (mid, mid))
  /-- **The retained frame is the ambient frame of the spliced rotation field.** -/
  features_eq : ∀ (R : ℝ) (hR : start ≤ R), (frames R hR).features =
    clock.prodMk (cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D)
      (positiveBreakingPreglue C w u R)
      (spliced.field R (spliced_start.trans hR)).ambientFrame.matrix)

section CompactFacts

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

namespace NegativeCompactFrames

variable {input : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- The spliced frames are defined at every retained neck length. -/
theorem spliced_le (R : ℝ) (hR : T.start ≤ R) : T.spliced.start ≤ R := T.spliced_start.trans hR

/-- The retained preglues have the midpoint value of `w`. -/
theorem preglue_mid (R : ℝ) (hR : T.start ≤ R) :
    negativeBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
  have h4 := T.preglue_at.four_le
  refine (T.preglue_at.at_length R hR).central_compact (mid, mid) ?_
  change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
  rw [← stripParameter_zero]
  exact stripParameter_strictMono.monotone (by linarith)

/-- **O3 for the retained family, beyond the splice.** For `s ≤ -R/2 - 1` the rotation field whose
ambient frame is retained is the chord-flow rotation times the FIXED certified transport of the
straightened endpoint strip `û(· + R)` times a constant `SO(3)` alignment. -/
theorem frame_beyond (R : ℝ) (hR : T.start ≤ R) (d : D) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : z.1 ≤ -(R / 2) - 1) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (stripParameter z.1, chordParameter z.2) =
      T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z.1 + R, z.2) *
        T.spliced.leftAlign R (T.spliced_le R hR) d :=
  T.spliced.field_left R _ d z hz hzR

/-- **O3 for the retained family, central region.** For `s ≥ -R/2 + 1` the rotation field whose
ambient frame is retained is the chord-flow rotation times the FIXED certified transport of the
straightened `K`-strip `ŵ` times a constant `SO(3)` alignment. -/
theorem frame_central (R : ℝ) (hR : T.start ≤ R) (d : D) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : -(R / 2) + 1 ≤ z.1) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (stripParameter z.1, chordParameter z.2) =
      T.flow.rot d z.2 * stripMap (T.spliced.Tw d).matrix z *
        T.spliced.rightAlign R (T.spliced_le R hR) d :=
  T.spliced.field_right R _ d z hz hzR

/-- **The retained frame matrix** at `R` is `readMap (w(½,½))` of the spliced rotation matrices. -/
theorem features_frame (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    ((T.frames R hR).features q).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) ((T.spliced.field R (T.spliced_le R hR)).matrixMap q) := by
  rw [T.features_eq R hR, ← T.preglue_mid R hR]
  rfl

/-- **O3 on the retained features, beyond the splice**: the retained frame matrix is the fixed
linear readout of `rot · T̂u(· + R) · align`. -/
theorem features_frame_beyond (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : z.1 ≤ -(R / 2) - 1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (fun d ↦ T.flow.rot d z.2 *
        stripMap (T.spliced.Tu d).matrix (z.1 + R, z.2) *
          T.spliced.leftAlign R (T.spliced_le R hR) d) := by
  rw [T.features_frame R hR]
  congr 1
  funext d
  exact T.frame_beyond R hR d z hz hzR

/-- **O3 on the retained features, central region**: the retained frame matrix is the fixed linear
readout of `rot · T̂w · align`. -/
theorem features_frame_central (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : -(R / 2) + 1 ≤ z.1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (fun d ↦ T.flow.rot d z.2 *
        stripMap (T.spliced.Tw d).matrix z * T.spliced.rightAlign R (T.spliced_le R hR) d) := by
  rw [T.features_frame R hR]
  congr 1
  funext d
  exact T.frame_central R hR d z hz hzR

/-- **The retained ambient frame has a derivative bound fixed before `R`**: `‖readMap (w(½,½))‖`
times the spliced frame bound. -/
theorem ambientFrame_bound (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip) :
    ‖fderivWithin ℝ (stripMap (T.spliced.field R (T.spliced_le R hR)).ambientFrame.matrix)
      Floer.closedStrip z‖ ≤ ‖RotationField.readMap (w.map (mid, mid))‖ * T.spliced.frameBound := by
  have h := (T.spliced.field R (T.spliced_le R hR)).norm_fderivWithin_ambientFrame_matrix_le hz
  rw [T.preglue_mid R hR] at h
  exact h.trans (mul_le_mul_of_nonneg_left (T.spliced.field_bound R _ z hz)
    (ContinuousLinearMap.opNorm_nonneg _))

/-- Increasing the threshold keeps every retained datum ("only thresholds may increase"). -/
def mono (R₁ : ℝ) (h : T.start ≤ R₁) : NegativeCompactFrames lowerBrane upperBrane δ C w u where
  toNegativeBreakingFrames := T.toNegativeBreakingFrames.mono R₁ h
  flow := T.flow
  spliced := T.spliced
  spliced_start := T.spliced_start.trans h
  clock := T.clock
  clock_eq := T.clock_eq
  frameFeature_eq := T.frameFeature_eq
  readout_centre := T.readout_centre
  featureSet_rotation := T.featureSet_rotation
  features_eq R hR := T.features_eq R (h.trans hR)

end NegativeCompactFrames

namespace PositiveCompactFrames

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

/-- The spliced frames are defined at every retained neck length. -/
theorem spliced_le (R : ℝ) (hR : T.start ≤ R) : T.spliced.start ≤ R := T.spliced_start.trans hR

/-- The retained preglues have the midpoint value of `w`. -/
theorem preglue_mid (R : ℝ) (hR : T.start ≤ R) :
    positiveBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
  have h4 := T.preglue_at.four_le
  refine (T.preglue_at.at_length R hR).central_compact (mid, mid) ?_
  change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
  rw [← stripParameter_zero]
  exact stripParameter_strictMono.monotone (by linarith)

/-- **O3 for the retained family, central region.** For `s ≤ R/2 - 1` the rotation field whose
ambient frame is retained is the chord-flow rotation times the FIXED certified transport of the
straightened `K`-strip `ŵ` times a constant `SO(3)` alignment. -/
theorem frame_central (R : ℝ) (hR : T.start ≤ R) (d : D) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : z.1 ≤ R / 2 - 1) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (stripParameter z.1, chordParameter z.2) =
      T.flow.rot d z.2 * stripMap (T.spliced.Tw d).matrix z *
        T.spliced.leftAlign R (T.spliced_le R hR) d :=
  T.spliced.field_left R _ d z hz hzR

/-- **O3 for the retained family, beyond the splice.** For `s ≥ R/2 + 1` the rotation field whose
ambient frame is retained is the chord-flow rotation times the FIXED certified transport of the
straightened endpoint strip `û(· - R)` times a constant `SO(3)` alignment. -/
theorem frame_beyond (R : ℝ) (hR : T.start ≤ R) (d : D) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : R / 2 + 1 ≤ z.1) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (stripParameter z.1, chordParameter z.2) =
      T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z.1 - R, z.2) *
        T.spliced.rightAlign R (T.spliced_le R hR) d :=
  T.spliced.field_right R _ d z hz hzR

/-- **The retained frame matrix** at `R` is `readMap (w(½,½))` of the spliced rotation matrices. -/
theorem features_frame (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    ((T.frames R hR).features q).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) ((T.spliced.field R (T.spliced_le R hR)).matrixMap q) := by
  rw [T.features_eq R hR, ← T.preglue_mid R hR]
  rfl

/-- **O3 on the retained features, central region**: the retained frame matrix is the fixed linear
readout of `rot · T̂w · align`. -/
theorem features_frame_central (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : z.1 ≤ R / 2 - 1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (fun d ↦ T.flow.rot d z.2 *
        stripMap (T.spliced.Tw d).matrix z * T.spliced.leftAlign R (T.spliced_le R hR) d) := by
  rw [T.features_frame R hR]
  congr 1
  funext d
  exact T.frame_central R hR d z hz hzR

/-- **O3 on the retained features, beyond the splice**: the retained frame matrix is the fixed
linear readout of `rot · T̂u(· - R) · align`. -/
theorem features_frame_beyond (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hzR : R / 2 + 1 ≤ z.1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (fun d ↦ T.flow.rot d z.2 *
        stripMap (T.spliced.Tu d).matrix (z.1 - R, z.2) *
          T.spliced.rightAlign R (T.spliced_le R hR) d) := by
  rw [T.features_frame R hR]
  congr 1
  funext d
  exact T.frame_beyond R hR d z hz hzR

/-- **The retained ambient frame has a derivative bound fixed before `R`**: `‖readMap (w(½,½))‖`
times the spliced frame bound. -/
theorem ambientFrame_bound (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip) :
    ‖fderivWithin ℝ (stripMap (T.spliced.field R (T.spliced_le R hR)).ambientFrame.matrix)
      Floer.closedStrip z‖ ≤ ‖RotationField.readMap (w.map (mid, mid))‖ * T.spliced.frameBound := by
  have h := (T.spliced.field R (T.spliced_le R hR)).norm_fderivWithin_ambientFrame_matrix_le hz
  rw [T.preglue_mid R hR] at h
  exact h.trans (mul_le_mul_of_nonneg_left (T.spliced.field_bound R _ z hz)
    (ContinuousLinearMap.opNorm_nonneg _))

/-- Increasing the threshold keeps every retained datum ("only thresholds may increase"). -/
def mono (R₁ : ℝ) (h : T.start ≤ R₁) : PositiveCompactFrames lowerBrane upperBrane δ C w u where
  toPositiveBreakingFrames := T.toPositiveBreakingFrames.mono R₁ h
  flow := T.flow
  spliced := T.spliced
  spliced_start := T.spliced_start.trans h
  clock := T.clock
  clock_eq := T.clock_eq
  frameFeature_eq := T.frameFeature_eq
  readout_centre := T.readout_centre
  featureSet_rotation := T.featureSet_rotation
  features_eq R hR := T.features_eq R (h.trans hR)

end PositiveCompactFrames

end CompactFacts

/-! ### Existence -/

/-- **The admissible retained frames of a negative compact breaking exist.** For a member `a₀` of
an admissible continuation family on the sphere product with two fixed embedded branes and an
exact negative collar, chord-flow coordinates whose flow is a rotation flow, a `K`-strip `w` and an
endpoint strip `u` with bounded ambient first jets: a `NegativeCompactFrames` family about the
literal preglue family, with tube radius, readout, feature set, coefficient domain, coefficient
maps and background set fixed before the neck length; the sections are a per-`R` choice. -/
theorem nonempty_negativeCompactFrames
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : NegativeExactCollar (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) P
      (range j₀) (range j₁))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P (range j₀) (range j₁)}
    (C : ChordFlowCoordinates P (range j₀) (range j₁) x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (NegativeCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨n₀, -⟩ := x.property.1
  obtain ⟨n₁, -⟩ := x.property.2.1
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨SF⟩ := nonempty_negativeSplicedFrames C w u F hcol hBu hBw
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hKev⟩ := exists_negative_boundaryCompacts C w u hcol
  let p₀ := w.map (mid, mid)
  obtain ⟨A, ℓ, hℓ, hfst, hKFA, hro, hA⟩ := exists_uniformFramedSections j₀ j₁ hω family a₀ hδ
    (isCompact_rotationFeatures p₀) (fun f hf ↦ actualFrameFeature_rotationFeature p₀ hf)
    (fun f hf ↦ norm_rotationFeature_le p₀ hf)
    (hK₀.image incl.contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀L)
    (hK₁.image incl.contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁L)
    SF.mapBound (‖RotationField.readMap p₀‖ * SF.frameBound)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hKev
  let start := max (max SF.start S) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : SF.start ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hmid (R : ℝ) (hR : start ≤ R) : negativeBreakingPreglue C w u R (mid, mid) = p₀ := by
    refine (SF.start_at.at_length R (hs₁ R hR)).central_compact (mid, mid) ?_
    change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
    rw [← stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input y.val A
        (negativeBreakingPreglue C w u R),
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature incl (negativeBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.matrix) := by
    have hAt := SF.start_at.at_length R (hs₁ R hR)
    let RF := SF.field R (hs₁ R hR)
    refine hA (negativeBreakingPreglue C w u R) hAt.smooth (fun s ↦ hAt.atLower s)
      (fun s ↦ hAt.atUpper s) RF.ambientFrame (feature_mem_rotationFeatures RF (hmid R hR))
      (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).1, rfl⟩) (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).2, rfl⟩)
      (fun z hz ↦ SF.map_bound R (hs₁ R hR) z hz) (fun z hz ↦ ?_) input y.val
      (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩) (-(R / 2) - 1) (-(R / 2) + 1) (fun z hz hz' ↦ ?_)
    · have h := RF.norm_fderivWithin_ambientFrame_matrix_le hz
      rw [hmid R hR] at h
      exact h.trans (mul_le_mul_of_nonneg_left (SF.field_bound R (hs₁ R hR) z hz)
        (ContinuousLinearMap.opNorm_nonneg _))
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  exact ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := SF.start_at.mono (hs₁ start le_rfl)
           flow := F
           spliced := SF
           spliced_start := hs₁ start le_rfl
           clock := ℓ
           clock_eq := hℓ
           frameFeature_eq := hfst
           readout_centre := hro
           featureSet_rotation := hKFA
           features_eq := fun R hR ↦ Classical.choose_spec (hframes R hR) }⟩

/-- **The admissible retained frames of a positive compact breaking exist.** For a member `a₀` of
an admissible continuation family on the sphere product with two fixed embedded branes and an
exact positive collar, chord-flow coordinates whose flow is a rotation flow, a `K`-strip `w` and an
endpoint strip `u` with bounded ambient first jets: a `PositiveCompactFrames` family about the
literal preglue family, with all data fixed before the neck length; the sections are a per-`R`
choice. -/
theorem nonempty_positiveCompactFrames
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : PositiveExactCollar (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) P
      (range j₀) (range j₁))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P (range j₀) (range j₁)}
    (C : ChordFlowCoordinates P (range j₀) (range j₁) x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (PositiveCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨n₀, -⟩ := x.property.1
  obtain ⟨n₁, -⟩ := x.property.2.1
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨SF⟩ := nonempty_positiveSplicedFrames C w u F hcol hBu hBw
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hKev⟩ := exists_positive_boundaryCompacts C w u hcol
  let p₀ := w.map (mid, mid)
  obtain ⟨A, ℓ, hℓ, hfst, hKFA, hro, hA⟩ := exists_uniformFramedSections j₀ j₁ hω family a₀ hδ
    (isCompact_rotationFeatures p₀) (fun f hf ↦ actualFrameFeature_rotationFeature p₀ hf)
    (fun f hf ↦ norm_rotationFeature_le p₀ hf)
    (hK₀.image incl.contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀L)
    (hK₁.image incl.contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁L)
    SF.mapBound (‖RotationField.readMap p₀‖ * SF.frameBound)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hKev
  let start := max (max SF.start S) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : SF.start ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hmid (R : ℝ) (hR : start ≤ R) : positiveBreakingPreglue C w u R (mid, mid) = p₀ := by
    refine (SF.start_at.at_length R (hs₁ R hR)).central_compact (mid, mid) ?_
    change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
    rw [← stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) y.val output A
        (positiveBreakingPreglue C w u R),
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature incl (positiveBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.matrix) := by
    have hAt := SF.start_at.at_length R (hs₁ R hR)
    let RF := SF.field R (hs₁ R hR)
    refine hA (positiveBreakingPreglue C w u R) hAt.smooth (fun s ↦ hAt.atLower s)
      (fun s ↦ hAt.atUpper s) RF.ambientFrame (feature_mem_rotationFeatures RF (hmid R hR))
      (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).1, rfl⟩) (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).2, rfl⟩)
      (fun z hz ↦ SF.map_bound R (hs₁ R hR) z hz) (fun z hz ↦ ?_) y.val output
      (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩) (R / 2 - 1) (R / 2 + 1) (fun z hz hz' ↦ ?_)
    · have h := RF.norm_fderivWithin_ambientFrame_matrix_le hz
      rw [hmid R hR] at h
      exact h.trans (mul_le_mul_of_nonneg_left (SF.field_bound R (hs₁ R hR) z hz)
        (ContinuousLinearMap.opNorm_nonneg _))
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  exact ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := SF.start_at.mono (hs₁ start le_rfl)
           flow := F
           spliced := SF
           spliced_start := hs₁ start le_rfl
           clock := ℓ
           clock_eq := hℓ
           frameFeature_eq := hfst
           readout_centre := hro
           featureSet_rotation := hKFA
           features_eq := fun R hR ↦ Classical.choose_spec (hframes R hR) }⟩

end Compact

end JainFirst.Unconditional.ContinuationBreakingFrames
