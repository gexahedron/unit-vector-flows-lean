module

public import JainFirst.Unconditional.TrineCoherentCorrections.Main
public import JainFirst.Unconditional.Polygon.Close.SliceValueClose
public import JainFirst.Pairwise.TrineHeightGluingNonlinearNewton
public import JainFirst.Pairwise.TrineHeightGluingOffsetUniform
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# Value uniqueness for the coherent local-S family: support lemmas

Lane `collar_value_uniqueness` (absorption step of `collar-coverage`), agent T.

* `norm_remainder_spatialOffsetSection_le_value` (generic tube): the offset does not change the first-order
  remainder, so the value form `‖remainder‖ ≤ 2 K ‖fullBoundedValue x‖ ‖x‖` of
  `Polygon.Close.norm_spatialRemainder_le_value` holds for the restored offset section.
* `eq_of_spatialOffsetSection_zero_of_value_le` (generic tube): a zero in the tube region and in the range of a
  right inverse `Q` with `‖Q‖ ≤ A`, with `4 A K ‖values‖ ≤ 1`, satisfies `‖y‖ ≤ 2 A ‖e‖`
  (`Polygon.Close.norm_le_of_zero_mem_range`); if `2 A ‖e‖ ≤ r` it is the zero unique in the `r`-ball and the
  range.
* `fibreLipschitz_packet`: the fibre Lipschitz bound of the principal coefficient and of the Hadamard factor
  of the zeroth coefficient along the background, with the constant `I.whole_data.bound`, for EVERY original
  physical tube packet of one member at every neck (`exists_trineGluing_uniform_newtonBounds`).
* `valueUnique_of_defect` (one family, one member, one neck): the absorption into the family's own uniqueness
  ball, with the defect bound `2 * C.bound * ‖originalOffset‖ ≤ C.radius` as a hypothesis.
* Two producers of that defect bound at all large necks: `eventually_defect_le_of_rate` (from `0 < rate` and
  the original offset estimate `norm_originalOffset_le`, uniform in the member) and
  `eventually_defect_le_of_height` (from the published uniform offset decay
  `exists_trineHeight_family_uniform_nonlinearTube_offsets` of the height datum, with no condition on `rate`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.Trine

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞
local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _

/-! ## Generic tube -/

section Generic

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- **Value form of the remainder of the offset section.** At a state of the tube region, the first-order
remainder at `0` of the restored offset section is at most `2 K ‖values‖ ‖x‖`; the offset `e` does not enter. -/
theorem norm_remainder_spatialOffsetSection_le_value (T : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : StripLp (E := E) 4) (hbackground : background ∈ boundedCompositionDomain U) {K : ℝ}
    (hK : 0 ≤ K)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) :
    ‖remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (T.spatialLinearization background U hU G F hG hF) x‖ ≤
      2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  have hRem : remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (T.spatialLinearization background U hU G F hG hF) x =
      remainder (T.spatialSection background U hU G F hG hF)
        (T.spatialLinearization background U hU G F hG hF) x := by
    unfold remainder SpatialStripTube.spatialOffsetSection
    abel
  have hLip0 : ∀ z : Point, ∀ u : E, u ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, 0)‖ ≤ K * ‖u‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, 0)‖ ≤
        K * ‖u‖ := by
    intro z u hu
    simpa only [sub_zero] using hLipschitz z u 0 hu (mem_ball_self T.radius_pos)
  rw [hRem]
  exact Polygon.Close.norm_spatialRemainder_le_value T background U hU G F hG hF hbackground hK hLip0
    x hx

/-- **Absorption and uniqueness for the restored offset section.** A zero `y` of the offset section in the
tube region and in the range of a right inverse `Q` (`‖Q‖ ≤ A`) of the centre derivative, whose continuous
values satisfy `4 A K ‖values y‖ ≤ 1`, has `‖y‖ ≤ 2 A ‖e‖`; if `2 A ‖e‖ ≤ r` and `x` is the only zero in the
`r`-ball and the range, then `y = x`. -/
theorem eq_of_spatialOffsetSection_zero_of_value_le (T : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : StripLp (E := E) 4) (hbackground : background ∈ boundedCompositionDomain U)
    (Q : StripLp (E := E) 4 →L[ℝ] StripW1p δ planes 4)
    (hQ : (T.spatialLinearization background U hU G F hG hF).comp Q =
      ContinuousLinearMap.id ℝ (StripLp (E := E) 4))
    {A K r : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hBound : ‖Q‖ ≤ A)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (hDefect : 2 * A * ‖e‖ ≤ r) {x : StripW1p δ planes 4}
    (huniq : ∀ y ∈ closedBall (0 : StripW1p δ planes 4) r, y ∈ Q.range →
      T.spatialOffsetSection background U hU G F hG hF e y = 0 → y = x)
    (y : StripW1p δ planes 4) (hy : y ∈ T.region) (hyQ : y ∈ Q.range)
    (hyz : T.spatialOffsetSection background U hU G F hG hF e y = 0)
    (hyv : 4 * A * K * ‖T.fullBoundedValue y‖ ≤ 1) :
    ‖y‖ ≤ 2 * A * ‖e‖ ∧ y = x := by
  have hrem := norm_remainder_spatialOffsetSection_le_value T background U hU G F hG hF e
    hbackground hK hLipschitz y hy
  have hsm : 2 * A * (2 * K) * ‖T.fullBoundedValue y‖ ≤ 1 := by linarith
  have hnorm := Polygon.Close.norm_le_of_zero_mem_range
    (T.spatialOffsetSection background U hU G F hG hF e)
    (T.spatialLinearization background U hU G F hG hF) Q hQ hA hBound hyQ hyz
    (by simpa only [mul_assoc] using hrem) hsm
  rw [T.spatialOffsetSection_zero background U hU G F hG hF e] at hnorm
  refine ⟨hnorm, huniq y ?_ hyQ hyz⟩
  rw [mem_closedBall_zero_iff]
  exact hnorm.trans hDefect

end Generic

/-! ## One member of the original finite family -/

section Branch

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ TrineArcFibre}

/-- **The fibre Lipschitz data of every original packet.** For one inverse family `I` (one member), the
principal coefficient and the Hadamard factor of the zeroth coefficient are `I.whole_data.bound`-Lipschitz in
the fibre along the whole background, for every neck and every physical tube packet at that neck
(`exists_trineGluing_uniform_newtonBounds`). -/
theorem fibreLipschitz_packet (I : TrineHeightGluingInverseFamily L R ψ B) (hδ : 0 ≤ δ) {ℓ : ℝ}
    (Z : Packet I ℓ) :
    ∀ z : Point, ∀ u v : TrineArcFibre, u ∈ ball (0 : TrineArcFibre) Z.tube.radius →
      v ∈ ball (0 : TrineArcFibre) Z.tube.radius →
      ‖trineSpatialGluingWholePrincipal L.representative.map R.representative.map D ψ
          I.left_alignment I.right_alignment
          (trineSpatialGluingWholeBackground L.representative R.representative L.transport
            R.transport L.component.background R.component.background ℓ z, u) -
        trineSpatialGluingWholePrincipal L.representative.map R.representative.map D ψ
          I.left_alignment I.right_alignment
          (trineSpatialGluingWholeBackground L.representative R.representative L.transport
            R.transport L.component.background R.component.background ℓ z, v)‖ ≤
        I.whole_data.bound * ‖u - v‖ ∧
      ‖fiberHadamardFactor (trineSpatialGluingWholeResidual L.representative.map
            R.representative.map D ψ I.left_alignment I.right_alignment)
          (trineSpatialGluingWholeBackground L.representative R.representative L.transport
            R.transport L.component.background R.component.background ℓ z, u) -
        fiberHadamardFactor (trineSpatialGluingWholeResidual L.representative.map
            R.representative.map D ψ I.left_alignment I.right_alignment)
          (trineSpatialGluingWholeBackground L.representative R.representative L.transport
            R.transport L.component.background R.component.background ℓ z, v)‖ ≤
        I.whole_data.bound * ‖u - v‖ := by
  obtain ⟨_, _, _, _, _, hBounds⟩ :=
    exists_trineGluing_uniform_newtonBounds L.component R.component ψ B I.left_alignment
      I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius hδ
      I.radius_pos 0 le_rfl
  exact (hBounds ℓ Z).2.2

end Branch

/-! ## The original finite family -/

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- The fibre Lipschitz constant of member `b`: that of its original coefficient data. -/
abbrev lipschitzConstant (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) : ℝ :=
  (A.branches b).inverse.whole_data.bound

theorem lipschitzConstant_nonneg (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) : 0 ≤ lipschitzConstant A b :=
  (A.branches b).inverse.whole_data.bound_nonneg

/-- **The original offset decays at all large necks, from the height datum** (the published uniform offset
decay `exists_trineHeight_family_uniform_nonlinearTube_offsets`; no condition on `rate`). -/
theorem exists_originalOffset_decay (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ κ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ h : A.neck ≤ ℓ,
      ‖originalOffset A b ℓ h‖ ≤ K * Real.exp (-(κ * ℓ)) := by
  obtain ⟨κ, hκ, hOffset⟩ := exists_trineHeight_family_uniform_nonlinearTube_offsets ε hε hπ
  obtain ⟨K, hK, hOffsets⟩ := hOffset D hH hRound _ _ _
    (A.branches b).left.representative (A.branches b).right.representative
    (A.branches b).left.transport (A.branches b).right.transport δ hδ
    (A.branches b).left.component (A.branches b).right.component (A.branches b).splice.chart
    (A.branches b).splice.center_mem (A.branches b).splice.centered (A.branches b).splice.planes
    (A.branches b).inverse.left_alignment (A.branches b).inverse.right_alignment
    (A.branches b).inverse.middle_data (A.branches b).inverse.whole_data
    (A.branches b).inverse.radius (A.branches b).inverse.neighbourhood
    (A.branches b).inverse.chart_radius (A.branches b).inverse.radius_pos
    (A.branches b).inverse.neighbourhood_open (A.branches b).inverse.splice_smooth
    (A.branches b).inverse.stationary_mem
    (fun q hq ↦ ((A.branches b).inverse.finite_regular q hq 0
      (mem_ball_self (A.branches b).inverse.radius_pos)).2)
    ((A.branches b).inverse.eventual_inverse.mono fun _ h ↦ h.1)
  refine ⟨κ, hκ, K, hK, hOffsets.mono fun ℓ hℓ h ↦ ?_⟩
  obtain ⟨e, he, hnorm⟩ := hℓ (originalPacket A b ℓ h)
  have heq : e = originalOffset A b ℓ h :=
    isOriginalOffset_unique (A.branches b).inverse he (originalOffset_isOriginal A b ℓ h)
  rw [← heq]
  exact hnorm

/-! ## The coherent family -/

section Family

variable {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

/-- **One member, one neck, given the defect bound.** If `2 * C.bound * ‖originalOffset‖ ≤ C.radius`, every
zero of the original offset section in the original tube region and in the range of the family's right
inverse with `4 * C.bound * K_b * ‖values‖ ≤ 1` has the a priori bound and is the family's correction. -/
theorem valueUnique_of_defect (C : TrineCoherentCorrectionFamily A hδ Csl)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ)
    (hdefect : 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius)
    (y : Source (A.branches b).inverse ℓ)
    (hy : y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region)
    (hyQ : y ∈ (C.right_inverse b ℓ h).range)
    (hyz : offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
      (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0)
    (hyv : 4 * C.bound * lipschitzConstant A b *
      ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ 1) :
    ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
      y = C.correction b ℓ h :=
  eq_of_spatialOffsetSection_zero_of_value_le
    (originalPacket A b ℓ (C.original_neck_le.trans h)).tube _ _ _ _ _
    (originalPacket A b ℓ (C.original_neck_le.trans h)).principal_smooth
    (originalPacket A b ℓ (C.original_neck_le.trans h)).residual_smooth
    (originalOffset A b ℓ (C.original_neck_le.trans h))
    (originalPacket A b ℓ (C.original_neck_le.trans h)).background_mem
    (C.right_inverse b ℓ h) (C.inverse_eq b ℓ h) C.bound_pos.le (lipschitzConstant_nonneg A b)
    (C.inverse_norm b ℓ h)
    (fibreLipschitz_packet (A.branches b).inverse hδ
      (originalPacket A b ℓ (C.original_neck_le.trans h)))
    hdefect (C.unique_in_range b ℓ h) y hy hyQ hyz hyv

/-- **The defect bound at all large necks, from `0 < rate`** (uniform in the member). -/
theorem eventually_defect_le_of_rate (C : TrineCoherentCorrectionFamily A hδ Csl)
    (hrate : 0 < rate) :
    ∀ᶠ ℓ : ℝ in atTop, C.neck ≤ ℓ ∧ ∀ (b : TrineHeightBrokenConfigurations D) (h : C.neck ≤ ℓ),
      2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius := by
  have hExp : Tendsto (fun ℓ : ℝ ↦ 2 * C.bound * (A.error_constant * Real.exp (-(rate * ℓ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hrate)).const_mul (2 * C.bound * A.error_constant)
    simpa only [mul_zero, Function.comp_def, id, mul_assoc] using h
  filter_upwards [eventually_ge_atTop C.neck, hExp.eventually (ge_mem_nhds C.radius_pos)]
    with ℓ hℓ hsmall
  refine ⟨hℓ, fun b h ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_originalOffset_le A b ℓ _)
    (mul_nonneg (by norm_num) C.bound_pos.le)).trans hsmall

/-- **The defect bound at all large necks, from the height datum** (one member). -/
theorem eventually_defect_le_of_height (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (b : TrineHeightBrokenConfigurations D) :
    ∀ᶠ ℓ : ℝ in atTop, C.neck ≤ ℓ ∧ ∀ h : C.neck ≤ ℓ,
      2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius := by
  obtain ⟨κ, hκ, K, hK, hdecay⟩ := exists_originalOffset_decay A hδ ε hε hπ hH hRound b
  have hExp : Tendsto (fun ℓ : ℝ ↦ 2 * C.bound * (K * Real.exp (-(κ * ℓ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul (2 * C.bound * K)
    simpa only [mul_zero, Function.comp_def, id, mul_assoc] using h
  filter_upwards [eventually_ge_atTop C.neck, hdecay, hExp.eventually (ge_mem_nhds C.radius_pos)]
    with ℓ hℓ hdec hsmall
  refine ⟨hℓ, fun h ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (hdec (C.original_neck_le.trans h))
    (mul_nonneg (by norm_num) C.bound_pos.le)).trans hsmall

end Family

end JainFirst.Unconditional.CollarValueUniqueness.Trine
