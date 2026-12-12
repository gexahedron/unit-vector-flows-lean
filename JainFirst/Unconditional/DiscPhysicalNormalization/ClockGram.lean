module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.Gluing.GeometricSlice
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compact physical clock moments and their positive Gram form

Two actual compactly supported clock fields define two bounded moments of
the physical inverse coordinate.  Their common pointwise independence at
one interior point makes the Gram form positive definite.  If the two
fields are represented by states in the original measured source, this
proves that the moments on that source are onto.

The original fibre norm is unchanged.  An explicit injective continuous
linear map into a real inner product space supplies the positive pairing;
no inner product compatible with the original fibre norm is assumed.
The geometric application must supply the actual clock fields and prove
their pointwise independence and their original-source lifts.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer NativeInterface.V2 Gluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A physical clock field localized strictly inside the original strip. -/
structure CompactClockField (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : Point → E
  continuous : Continuous field
  compactSupport : HasCompactSupport field
  interior : tsupport field ⊆ openStrip

namespace CompactClockField

/-- An interior clock vanishes at every point outside the open strip. -/
theorem eq_zero_of_not_mem (A : CompactClockField E) {z : Point}
    (hz : z ∉ openStrip) : A.field z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hz (A.interior h))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The literal compact dual field of one physical clock. -/
def dual (J : E →L[ℝ] H) (A : CompactClockField E) : SliceTestField E where
  field z := (innerSL ℝ (J (A.field z))).comp J
  continuous := ((innerSL ℝ).continuous.comp
    (J.continuous.comp A.continuous)).clm_comp continuous_const
  compactSupport := A.compactSupport.comp_left
    (g := fun e : E ↦ (innerSL ℝ (J e)).comp J) (by simp)

@[simp] theorem dual_apply (J : E →L[ℝ] H) (A : CompactClockField E)
    (z : Point) (v : E) : (A.dual J).field z v = inner ℝ (J (A.field z)) (J v) := rfl

end CompactClockField

/-- Extend a physical inverse field by the prescribed transverse clamp.
Its values on the original closed strip are unchanged. -/
def physicalBoundedExtension : C₀(ClosedStripDomain, E) →L[ℝ] (Point →ᵇ E) :=
  (BoundedContinuousFunction.compContinuousCLM E ℝ stripValueProjection).comp
    (({ toFun := fun v : C₀(ClosedStripDomain, E) ↦ v.toBCF
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :
        C₀(ClosedStripDomain, E) →ₗ[ℝ] (ClosedStripDomain →ᵇ E)).mkContinuous
      1 (fun v ↦ by
        change ‖v.toBCF‖ ≤ 1 * ‖v‖
        rw [one_mul, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]))

@[simp] theorem physicalBoundedExtension_apply (v : C₀(ClosedStripDomain, E))
    (z : Point) : physicalBoundedExtension v z = v (closedStripValuePoint z) := rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual compact averaged moment of a physical inverse coordinate. -/
def clockMoment (J : E →L[ℝ] H) (A : CompactClockField E) :
    C₀(ClosedStripDomain, E) →L[ℝ] ℝ :=
  (A.dual J).pairing.comp physicalBoundedExtension

theorem clockMoment_apply (J : E →L[ℝ] H) (A : CompactClockField E)
    (v : C₀(ClosedStripDomain, E)) :
    clockMoment J A v = ∫ z in openStrip,
      inner ℝ (J (A.field z)) (J (v (closedStripValuePoint z))) := by
  simp only [clockMoment, ContinuousLinearMap.comp_apply, SliceTestField.pairing_apply,
    CompactClockField.dual_apply, physicalBoundedExtension_apply]

/-- The two retained physical moments, in their original order. -/
def clockObservation (J : E →L[ℝ] H) (A B : CompactClockField E) :
    C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ) :=
  (clockMoment J A).prod (clockMoment J B)

@[simp] theorem clockObservation_apply (J : E →L[ℝ] H) (A B : CompactClockField E)
    (v : C₀(ClosedStripDomain, E)) :
    clockObservation J A B v = (clockMoment J A v, clockMoment J B v) := rfl

/-- The actual linear combination of the two localized clock fields. -/
def clockCombination (A B : CompactClockField E) (r : ℝ × ℝ) (z : Point) : E :=
  r.1 • A.field z + r.2 • B.field z

theorem clockCombination_continuous (A B : CompactClockField E) (r : ℝ × ℝ) :
    Continuous (clockCombination A B r) :=
  (A.continuous.const_smul r.1).add (B.continuous.const_smul r.2)

theorem clockCombination_compact (A B : CompactClockField E) (r : ℝ × ℝ) :
    HasCompactSupport (clockCombination A B r) :=
  A.compactSupport.smul_left.add B.compactSupport.smul_left

private theorem clockCombination_zero_off_strip (A B : CompactClockField E)
    (r : ℝ × ℝ) {z : Point} (hz : z ∉ openStrip) : clockCombination A B r z = 0 := by
  simp [clockCombination, A.eq_zero_of_not_mem hz, B.eq_zero_of_not_mem hz]

/-- The Gram pairing is exactly the integral of the squared norm of the
same combination of the two physical clock fields. -/
theorem clockGram_identity (J : E →L[ℝ] H) (A B : CompactClockField E)
    (r : ℝ × ℝ) (v : C₀(ClosedStripDomain, E))
    (hv : ∀ z : ClosedStripDomain, v z = clockCombination A B r z.val) :
    r.1 * clockMoment J A v + r.2 * clockMoment J B v =
      ∫ z, ‖J (clockCombination A B r z)‖ ^ 2 := by
  let C := clockCombination A B r
  have hC : Continuous C := clockCombination_continuous A B r
  have hInt (T : CompactClockField E) :
      Integrable (fun z ↦ inner ℝ (J (T.field z)) (J (C z)))
        (volume.restrict openStrip) := by
    have hc : Continuous (fun z ↦ inner ℝ (J (T.field z)) (J (C z))) :=
      (J.continuous.comp T.continuous).inner (J.continuous.comp hC)
    have hs : HasCompactSupport (fun z ↦ inner ℝ (J (T.field z)) (J (C z))) :=
      T.compactSupport.mono fun z hz hzero ↦ hz (by simp [hzero])
    exact (hc.integrable_of_hasCompactSupport hs).integrableOn
  have hRead (T : CompactClockField E) : clockMoment J T v =
      ∫ z in openStrip, inner ℝ (J (T.field z)) (J (C z)) := by
    rw [clockMoment_apply]
    apply setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
    intro z hz
    have hzClosed : z ∈ closedStrip := ⟨hz.1.le, hz.2.le⟩
    change inner ℝ (J (T.field z)) (J (v (closedStripValuePoint z))) =
      inner ℝ (J (T.field z)) (J (C z))
    rw [hv, closedStripValuePoint_coe hzClosed]
  rw [hRead A, hRead B, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hInt A).const_mul r.1) ((hInt B).const_mul r.2)]
  calc
    _ = ∫ z in openStrip, ‖J (C z)‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ calc
        _ = inner ℝ (J (r.1 • A.field z + r.2 • B.field z)) (J (C z)) := by
          simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
        _ = ‖J (C z)‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = ∫ z, ‖J (C z)‖ ^ 2 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simp [C, clockCombination_zero_off_strip A B r hz]

/-- A genuine point of clock independence makes every nonzero clock
combination have a strictly positive Gram norm. -/
theorem clockGram_positive (J : E →L[ℝ] H) (hJ : Injective J)
    (A B : CompactClockField E)
    (hIndependent : ∃ z : Point, Injective (fun r : ℝ × ℝ ↦ clockCombination A B r z))
    (r : ℝ × ℝ) (hr : r ≠ 0) :
    0 < ∫ z, ‖J (clockCombination A B r z)‖ ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hIndependent
  have hNonzero : clockCombination A B r z₀ ≠ 0 := by
    intro hzero
    apply hr
    apply hz₀
    simpa [clockCombination] using hzero
  have hJNonzero : J (clockCombination A B r z₀) ≠ 0 := by
    intro hzero
    exact hNonzero (hJ (hzero.trans J.map_zero.symm))
  have hc : Continuous (fun z ↦ ‖J (clockCombination A B r z)‖ ^ 2) :=
    (J.continuous.comp (clockCombination_continuous A B r)).norm.pow 2
  have hs : HasCompactSupport (fun z ↦ ‖J (clockCombination A B r z)‖ ^ 2) :=
    (clockCombination_compact A B r).comp_left (g := fun e ↦ ‖J e‖ ^ 2) (by simp)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
    (fun z ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hJNonzero))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two genuine original-source lifts and a physical point of independence
make the actual clock observation onto on that same source. -/
theorem clockObservation_surjective_of_lifts (J : E →L[ℝ] H) (hJ : Injective J)
    (A B : CompactClockField E)
    (hIndependent : ∃ z : Point, Injective (fun r : ℝ × ℝ ↦ clockCombination A B r z))
    (value : X →L[ℝ] C₀(ClosedStripDomain, E)) (a b : X)
    (ha : ∀ z : ClosedStripDomain, value a z = A.field z.val)
    (hb : ∀ z : ClosedStripDomain, value b z = B.field z.val) :
    Surjective ((clockObservation J A B).comp value) := by
  let L : (ℝ × ℝ) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  let G : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((clockObservation J A B).comp value).comp L
  have hRead (r : ℝ × ℝ) (z : ClosedStripDomain) :
      value (L r) z = clockCombination A B r z.val := by
    change value (r.1 • a + r.2 • b) z = r.1 • A.field z.val + r.2 • B.field z.val
    rw [map_add, map_smul, map_smul]
    change r.1 • value a z + r.2 • value b z = _
    rw [ha, hb]
  have hInjective : Injective G := by
    apply (injective_iff_map_eq_zero G).2
    intro r hzero
    by_contra hr
    have hpos := clockGram_positive J hJ A B hIndependent r hr
    rw [← clockGram_identity J A B r (value (L r)) (hRead r)] at hpos
    have hG : (clockMoment J A (value (L r)), clockMoment J B (value (L r))) = 0 := hzero
    have hA := congrArg Prod.fst hG
    have hB := congrArg Prod.snd hG
    change clockMoment J A (value (L r)) = 0 at hA
    change clockMoment J B (value (L r)) = 0 at hB
    exact (lt_irrefl (0 : ℝ)) (by simpa only [hA, hB, mul_zero, add_zero] using hpos)
  have hSurjective : Surjective G :=
    (LinearMap.injective_iff_surjective (f := G.toLinearMap)).1 hInjective
  intro y
  obtain ⟨r, hr⟩ := hSurjective y
  exact ⟨L r, hr⟩

end JainFirst.Unconditional.DiscPhysicalNormalization
