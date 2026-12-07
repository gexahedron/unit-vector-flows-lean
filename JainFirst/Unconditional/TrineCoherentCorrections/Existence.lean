module

public import JainFirst.Unconditional.TrineCoherentCorrections.Interfaces
public import JainFirst.Pairwise.TrineHeightGluingNonlinearNewton
public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# The Newton zeros of the coherent family, selected once (without the continuity clause)

For the premise `UniformSliceInverseAtOriginalPackets` (bound `M`, neck `N'`), every member has, by
`exists_trineGluing_uniform_newtonBounds` (`nonlinear-estimates--physical-coefficients`), one Newton
constant and radius valid for the bound `M` at every neck and for every original packet. Over the finite
carrier, one radius and one neck are chosen; the original offsets satisfy `‖e‖ ≤ K e^{-rate ℓ}`
(`preglue-error`, through the original packets of `A`). The Newton step
`JainFirst.StripGluing.exists_unique_zero_in_slice` then gives, at every member and neck, the unique zero in
the ball and the slice. `TrineCoherentPreFamily` records this selection together with the per-member Newton
constants; the continuity clause is proved from it in `Continuity.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.StripGluing.Nonlinear
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞
local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _

/-! ## The quadratic remainder of the offset section (generic tube) -/

section Generic

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The offset does not change the remainder: the quadratic estimate of the section transfers. -/
theorem remainder_spatialOffsetSection_sub_le (T : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : StripLp (E := E) 4)
    (hbackground : background ∈ boundedCompositionDomain U) {r C K : ℝ}
    (hReg : closedBall (0 : StripW1p δ planes 4) r ⊆ T.region) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z,u)-G (background z,v)‖ ≤ K*‖u-v‖ ∧
      ‖fiberHadamardFactor F (background z,u)-fiberHadamardFactor F (background z,v)‖ ≤ K*‖u-v‖)
    (x y : StripW1p δ planes 4) (hx : x ∈ closedBall (0 : StripW1p δ planes 4) r)
    (hy : y ∈ closedBall (0 : StripW1p δ planes 4) r) :
    ‖remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (T.spatialLinearization background U hU G F hG hF) x -
      remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (T.spatialLinearization background U hU G F hG hF) y‖ ≤
      2 * K * C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hRem (b : StripW1p δ planes 4) :
      remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (T.spatialLinearization background U hU G F hG hF) b =
      remainder (T.spatialSection background U hU G F hG hF)
        (T.spatialLinearization background U hU G F hG hF) b := by
    unfold remainder SpatialStripTube.spatialOffsetSection
    abel
  rw [hRem, hRem]
  exact T.norm_spatialRemainder_sub_le background U hU G F hG hF hbackground hReg hC hK hValue
    hLipschitz x y hx hy

end Generic

/-! ## One member -/

section Branch

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}

/-- Per member: for any bound `M ≥ 0`, one Newton constant and radius, uniform in the neck, the original
packet and the offset (from `exists_trineGluing_uniform_newtonBounds`). -/
theorem exists_memberNewtonBounds (I : TrineHeightGluingInverseFamily L R ψ B) (hδ : 0 ≤ δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ 4 * M * C * ρ ≤ 1 ∧
      ∀ (ℓ : ℝ) (Z : Packet I ℓ) (e : Y),
        closedBall (0 : Source I ℓ) ρ ⊆ Z.tube.region ∧
        ∀ x ∈ closedBall (0 : Source I ℓ) ρ, ∀ y ∈ closedBall (0 : Source I ℓ) ρ,
          ‖remainder (offsetSection I Z e) (centreDerivative I Z) x -
            remainder (offsetSection I Z e) (centreDerivative I Z) y‖ ≤
            C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  obtain ⟨Cv, hCv, ρ, hρ, hSmall, hBounds⟩ :=
    exists_trineGluing_uniform_newtonBounds L.component R.component ψ B I.left_alignment
      I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius hδ
      I.radius_pos M hM
  refine ⟨2 * I.whole_data.bound * Cv,
    mul_nonneg (mul_nonneg (by norm_num) I.whole_data.bound_nonneg) hCv.le, ρ, hρ, ?_, ?_⟩
  · simpa only [mul_assoc] using hSmall
  · intro ℓ Z e
    obtain ⟨hValue, hRegion, hLip⟩ := hBounds ℓ Z
    refine ⟨hRegion, fun x hx y hy ↦ ?_⟩
    exact remainder_spatialOffsetSection_sub_le Z.tube _ _ _ _ _ Z.principal_smooth
      Z.residual_smooth e Z.background_mem hRegion hCv.le I.whole_data.bound_nonneg hValue hLip
      x y hx hy

/-- One member, one neck: the Newton zero in the ball and in the range of a right inverse. -/
theorem exists_sliceZero (I : TrineHeightGluingInverseFamily L R ψ B) {ℓ : ℝ} (Z : Packet I ℓ)
    (e : Y) (Q : Y →L[ℝ] Source I ℓ) {M C r : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hDQ : (centreDerivative I Z).comp Q = ContinuousLinearMap.id ℝ Y) (hQ : ‖Q‖ ≤ M)
    (hquad : ∀ x ∈ closedBall (0 : Source I ℓ) r, ∀ y ∈ closedBall (0 : Source I ℓ) r,
      ‖remainder (offsetSection I Z e) (centreDerivative I Z) x -
        remainder (offsetSection I Z e) (centreDerivative I Z) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * M * C * r ≤ 1) (hdefect : M * ‖e‖ ≤ r / 2) :
    ∃ x ∈ closedBall (0 : Source I ℓ) r, x ∈ Q.range ∧ offsetSection I Z e x = 0 ∧
      ‖x‖ ≤ 2 * M * ‖e‖ ∧
      ∀ y ∈ closedBall (0 : Source I ℓ) r, y ∈ Q.range → offsetSection I Z e y = 0 → y = x := by
  have : CompleteSpace (Source I ℓ) := Submodule.topologicalClosure.completeSpace _
  have h0 : offsetSection I Z e 0 = e := Z.tube.spatialOffsetSection_zero _ _ _ _ _ _ _ e
  obtain ⟨x, hx, hxQ, hfx, hxn, hu, _⟩ := exists_unique_zero_in_slice (offsetSection I Z e)
    (centreDerivative I Z) Q hM hC hr hDQ hQ hquad hsmall (by rw [h0]; exact hdefect)
  exact ⟨x, hx, hxQ, hfx, by rw [h0] at hxn; exact hxn, hu⟩

end Branch

/-! ## The selection without the continuity clause -/

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- The family without the continuity clause, together with the per-member Newton constants and radii
used for its selection. -/
structure TrineCoherentPreFamily (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) where
  radius : ℝ
  radius_pos : 0 < radius
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  original_neck_le : A.neck ≤ neck
  parameter_neck_le : A.parameter_neck ≤ neck
  slice_neck_le : ∀ b, (Csl b).neck ≤ neck
  right_inverse : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    Y →L[ℝ] Source (A.branches b).inverse ℓ
  inverse_eq : ∀ b ℓ (h : neck ≤ ℓ),
    (centreDerivative (A.branches b).inverse
      (originalPacket A b ℓ (original_neck_le.trans h))).comp (right_inverse b ℓ h) =
      ContinuousLinearMap.id ℝ Y
  inverse_norm : ∀ b ℓ (h : neck ≤ ℓ), ‖right_inverse b ℓ h‖ ≤ bound
  inverse_range : ∀ b ℓ (h : neck ≤ ℓ),
    (right_inverse b ℓ h).range = twoPhaseSlice (A.branches b).inverse (Csl b) ℓ
  correction : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    Source (A.branches b).inverse ℓ
  correction_mem : ∀ b ℓ (h : neck ≤ ℓ),
    correction b ℓ h ∈ closedBall (0 : Source (A.branches b).inverse ℓ) radius
  correction_region : ∀ b ℓ (h : neck ≤ ℓ),
    correction b ℓ h ∈ (originalPacket A b ℓ (original_neck_le.trans h)).tube.region
  correction_range : ∀ b ℓ (h : neck ≤ ℓ), correction b ℓ h ∈ (right_inverse b ℓ h).range
  equation_zero : ∀ b ℓ (h : neck ≤ ℓ),
    offsetSection (A.branches b).inverse (originalPacket A b ℓ (original_neck_le.trans h))
      (originalOffset A b ℓ (original_neck_le.trans h)) (correction b ℓ h) = 0
  correction_norm : ∀ b ℓ (h : neck ≤ ℓ),
    ‖correction b ℓ h‖ ≤ (2 * bound * A.error_constant) * Real.exp (-(rate * ℓ))
  unique_in_range : ∀ b ℓ (h : neck ≤ ℓ),
    ∀ y ∈ closedBall (0 : Source (A.branches b).inverse ℓ) radius,
      y ∈ (right_inverse b ℓ h).range →
      offsetSection (A.branches b).inverse (originalPacket A b ℓ (original_neck_le.trans h))
        (originalOffset A b ℓ (original_neck_le.trans h)) y = 0 →
      y = correction b ℓ h
  newtonConstant : TrineHeightBrokenConfigurations D → ℝ
  newtonRadius : TrineHeightBrokenConfigurations D → ℝ
  newtonConstant_nonneg : ∀ b, 0 ≤ newtonConstant b
  radius_lt_newtonRadius : ∀ b, radius < newtonRadius b
  newton_small : ∀ b, 4 * bound * newtonConstant b * newtonRadius b ≤ 1
  quadratic : ∀ b ℓ (h : neck ≤ ℓ),
    ∀ x ∈ closedBall (0 : Source (A.branches b).inverse ℓ) (newtonRadius b),
    ∀ y ∈ closedBall (0 : Source (A.branches b).inverse ℓ) (newtonRadius b),
      ‖remainder (offsetSection (A.branches b).inverse
          (originalPacket A b ℓ (original_neck_le.trans h))
          (originalOffset A b ℓ (original_neck_le.trans h)))
          (centreDerivative (A.branches b).inverse
            (originalPacket A b ℓ (original_neck_le.trans h))) x -
        remainder (offsetSection (A.branches b).inverse
          (originalPacket A b ℓ (original_neck_le.trans h))
          (originalOffset A b ℓ (original_neck_le.trans h)))
          (centreDerivative (A.branches b).inverse
            (originalPacket A b ℓ (original_neck_le.trans h))) y‖ ≤
        newtonConstant b * (‖x‖ + ‖y‖) * ‖x - y‖

/-- Under the weakest premise, for any positive radius bound `ρE` and any neck `NE`, a pre-family with
radius below `ρE` and neck at least `NE` exists. -/
theorem exists_trineCoherentPreFamily [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hrate : 0 < rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)
    (hInv : UniformSliceInverseAtOriginalPackets A hδ Csl) {ρE : ℝ} (hρE : 0 < ρE) (NE : ℝ) :
    ∃ P : TrineCoherentPreFamily A hδ Csl, P.radius < ρE ∧ NE ≤ P.neck := by
  classical
  obtain ⟨M, hM, N', hI⟩ := hInv
  have hNewton (b : TrineHeightBrokenConfigurations D) :=
    exists_memberNewtonBounds (A.branches b).inverse hδ hM.le
  choose Cn hCn rn hrn hsmall hbounds using hNewton
  let := Fintype.ofFinite (TrineHeightBrokenConfigurations D)
  let radii : Finset ℝ := insert ρE (Finset.univ.image rn)
  have hradii : radii.Nonempty := Finset.insert_nonempty _ _
  let ρ₀ : ℝ := radii.min' hradii
  have hρ₀ : 0 < ρ₀ := by
    apply (Finset.lt_min'_iff _ _).2
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hρE
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
      exact hrn b
  have hρ₀E : ρ₀ ≤ ρE := Finset.min'_le radii _ (Finset.mem_insert_self _ _)
  have hρ₀b (b : TrineHeightBrokenConfigurations D) : ρ₀ ≤ rn b :=
    Finset.min'_le radii _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  let ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hρlt : ρ < ρ₀ := half_lt_self hρ₀
  let K : ℝ := A.error_constant
  have hK : 0 < K := A.error_pos
  have hExp : Tendsto (fun ℓ : ℝ ↦ 2 * M * K * Real.exp (-(rate * ℓ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hrate)).const_mul (2 * M * K)
    simpa only [mul_zero, Function.comp_def, id] using h
  have hEv : ∀ᶠ ℓ : ℝ in atTop, (A.neck ≤ ℓ ∧ A.parameter_neck ≤ ℓ ∧ N' ≤ ℓ ∧ NE ≤ ℓ) ∧
      (∀ b, (Csl b).neck ≤ ℓ) ∧ 2 * M * K * Real.exp (-(rate * ℓ)) ≤ ρ :=
    (((eventually_ge_atTop A.neck).and (eventually_ge_atTop A.parameter_neck)).and
      ((eventually_ge_atTop N').and (eventually_ge_atTop NE))).mono (fun _ h ↦
        ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩) |>.and
      ((eventually_all.2 fun b ↦ eventually_ge_atTop (Csl b).neck).and
        (hExp.eventually (ge_mem_nhds hρ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEv
  have hNA : A.neck ≤ N := (hN N le_rfl).1.1
  have hQex : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : N ≤ ℓ),
      ∃ Q : Y →L[ℝ] Source (A.branches b).inverse ℓ,
        (centreDerivative (A.branches b).inverse (originalPacket A b ℓ (hNA.trans h))).comp Q =
          ContinuousLinearMap.id ℝ Y ∧
        ‖Q‖ ≤ M ∧
        (∀ y : Y, Q y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ∧
        ∀ x ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ,
          centreDerivative (A.branches b).inverse (originalPacket A b ℓ (hNA.trans h)) x = 0 →
            x = 0 :=
    fun b ℓ h ↦ hI b ℓ (hNA.trans h) (hN ℓ h).1.2.2.1
  choose Q hQD hQM hQS hQinj using hQex
  have hdefect (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : N ≤ ℓ) :
      M * ‖originalOffset A b ℓ (hNA.trans h)‖ ≤ rn b / 2 := by
    have he := norm_originalOffset_le A b ℓ (hNA.trans h)
    have hs := (hN ℓ h).2.2
    have hpos : 0 ≤ M * K * Real.exp (-(rate * ℓ)) :=
      mul_nonneg (mul_nonneg hM.le hK.le) (Real.exp_pos _).le
    calc M * ‖originalOffset A b ℓ (hNA.trans h)‖
        ≤ M * (K * Real.exp (-(rate * ℓ))) := mul_le_mul_of_nonneg_left he hM.le
      _ ≤ rn b / 2 := by nlinarith [hρ₀b b]
  have hxex : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : N ≤ ℓ),
      ∃ x ∈ closedBall (0 : Source (A.branches b).inverse ℓ) (rn b), x ∈ (Q b ℓ h).range ∧
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (hNA.trans h))
          (originalOffset A b ℓ (hNA.trans h)) x = 0 ∧
        ‖x‖ ≤ 2 * M * ‖originalOffset A b ℓ (hNA.trans h)‖ ∧
        ∀ y ∈ closedBall (0 : Source (A.branches b).inverse ℓ) (rn b), y ∈ (Q b ℓ h).range →
          offsetSection (A.branches b).inverse (originalPacket A b ℓ (hNA.trans h))
            (originalOffset A b ℓ (hNA.trans h)) y = 0 → y = x :=
    fun b ℓ h ↦ exists_sliceZero (A.branches b).inverse (originalPacket A b ℓ (hNA.trans h))
      (originalOffset A b ℓ (hNA.trans h)) (Q b ℓ h) hM.le (hCn b) (hrn b).le (hQD b ℓ h)
      (hQM b ℓ h) ((hbounds b ℓ (originalPacket A b ℓ (hNA.trans h))
        (originalOffset A b ℓ (hNA.trans h))).2) (hsmall b) (hdefect b ℓ h)
  choose x hxball hxQ hxzero hxnorm hxuniq using hxex
  have hxsmall (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : N ≤ ℓ) :
      ‖x b ℓ h‖ ≤ (2 * M * K) * Real.exp (-(rate * ℓ)) := by
    have he := norm_originalOffset_le A b ℓ (hNA.trans h)
    calc ‖x b ℓ h‖ ≤ 2 * M * ‖originalOffset A b ℓ (hNA.trans h)‖ := hxnorm b ℓ h
      _ ≤ 2 * M * (K * Real.exp (-(rate * ℓ))) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = (2 * M * K) * Real.exp (-(rate * ℓ)) := by ring
  refine ⟨{
    radius := ρ
    radius_pos := hρ
    bound := M
    bound_pos := hM
    neck := N
    original_neck_le := hNA
    parameter_neck_le := (hN N le_rfl).1.2.1
    slice_neck_le := (hN N le_rfl).2.1
    right_inverse := Q
    inverse_eq := hQD
    inverse_norm := hQM
    inverse_range := fun b ℓ h ↦ range_eq_twoPhaseSlice_of_injOn (Csl b)
      (originalPacket A b ℓ (hNA.trans h)) (Q b ℓ h) (hQD b ℓ h) (hQS b ℓ h) (hQinj b ℓ h)
    correction := x
    correction_mem := fun b ℓ h ↦ mem_closedBall_zero_iff.mpr
      ((hxsmall b ℓ h).trans (hN ℓ h).2.2)
    correction_region := fun b ℓ h ↦ (hbounds b ℓ (originalPacket A b ℓ (hNA.trans h))
      (originalOffset A b ℓ (hNA.trans h))).1 (hxball b ℓ h)
    correction_range := hxQ
    equation_zero := hxzero
    correction_norm := hxsmall
    unique_in_range := fun b ℓ h y hy hyQ hy0 ↦ hxuniq b ℓ h y
      (closedBall_subset_closedBall (hρlt.le.trans (hρ₀b b)) hy) hyQ hy0
    newtonConstant := Cn
    newtonRadius := rn
    newtonConstant_nonneg := hCn
    radius_lt_newtonRadius := fun b ↦ hρlt.trans_le (hρ₀b b)
    newton_small := hsmall
    quadratic := fun b ℓ h ↦ (hbounds b ℓ (originalPacket A b ℓ (hNA.trans h))
      (originalOffset A b ℓ (hNA.trans h))).2 }, ?_, ?_⟩
  · exact hρlt.trans_le hρ₀E
  · exact (hN N le_rfl).1.2.2.2

end JainFirst.Unconditional.TrineCoherentCorrections
