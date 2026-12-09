module

public import JainFirst.StripSectionCalculus
public import JainFirst.StripCayleyAtlas
import all JainFirst.StripSectionCalculus
import all JainFirst.StripCayleyAtlas
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Cayley charts in the supported `Cᵏ` norm

The base endomorphism field may vary in space. Both rational maps are realized as
maps between supported `Cᵏ` increments, and are smooth to arbitrary order in that
Banach norm. Their domains are the exact pointwise invertibility domains. They form
an open partial homeomorphism, with the actual rational transition maps when the
base fields differ by a supported `Cᵏ` increment. Every prescribed zero set is
preserved, including a boundary without a collar.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {k : ℕ} {K : Compacts X}

local notation "E" => NormedContDiffMapSupportedIn X R k K

/-- Multiplication by a possibly varying `Cᵏ` base field on supported increments. -/
def supportedBaseMul {A : X → R} (hA : ContDiff ℝ k A) : E →L[ℝ] E :=
  (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X R k K).symm.toContinuousLinearMap ∘L
    (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℝ R).flip hA) ∘L
      (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X R k K).toContinuousLinearMap

omit [CompleteSpace R] in
/-- The multiplier acts by pointwise left multiplication. -/
@[simp]
theorem supportedBaseMul_apply {A : X → R} (hA : ContDiff ℝ k A) (f : E) (x : X) :
    supportedBaseMul hA f x = A x * f x := by
  simp only [supportedBaseMul, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedContDiffMapSupportedIn.continuousLinearEquiv_apply,
    NormedContDiffMapSupportedIn.continuousLinearEquiv_symm_apply,
    NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn,
    ContDiffMapSupportedIn.bilinLeftCLM_apply,
    NormedContDiffMapSupportedIn.coe_toContDiffMapSupportedIn,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

omit [CompleteSpace R] in
private theorem isUnit_two : IsUnit (2 : R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map
    (algebraMap ℝ R)

omit [CompleteSpace R] in
private theorem denominator_eq {a : R} (ha : a * a = -1) (b : R) :
    1 - a * (a + b) = (2 : ℝ) • (1 - (2⁻¹ : ℝ) • (a * b)) := by
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    mul_add, ha, two_smul]
  abel

omit [CompleteSpace R] in
private theorem denominator_isUnit_iff {a : R} (ha : a * a = -1) (b : R) :
    IsUnit (1 - a * (a + b)) ↔ IsUnit (1 - (2⁻¹ : ℝ) • (a * b)) := by
  rw [denominator_eq ha b, Algebra.smul_def]
  have h2 : IsUnit (algebraMap ℝ R 2) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map (algebraMap ℝ R)
  constructor
  · intro h
    have h' := h2.ringInverse.mul h
    simpa only [← mul_assoc, Ring.inverse_mul_cancel _ h2, one_mul] using h'
  · exact h2.mul

/-- The forward Cayley map in supported increments about the varying base `A`. -/
def sectionCayley {A : X → R} (hA : ContDiff ℝ k A) (f : E) : E :=
  let t := (2⁻¹ : ℝ) • supportedBaseMul hA f
  (-(t + supportedLeftMul t (supportedInverseIncrement t)) : E)

/-- The inverse Cayley map, returning the increment from the base field. -/
def sectionInverseCayley {A : X → R} (hA : ContDiff ℝ k A) (C : E) : E :=
  (2 : ℝ) • supportedBaseMul hA (C + supportedLeftMul C (supportedInverseIncrement C))

/-- Evaluation of the forward map is the actual fibrewise rational Cayley map. -/
theorem sectionCayley_apply {A : X → R} (hA : ContDiff ℝ k A)
    (hAA : ∀ x, A x * A x = -1) (f : E)
    (hf : ∀ x, IsUnit (1 - A x * (A x + f x))) (x : X) :
    sectionCayley hA f x = cayleyFormula (A x) (A x + f x) := by
  let t : E := (2⁻¹ : ℝ) • supportedBaseMul hA f
  have ht : ∀ y, IsUnit (1 - t y) := fun y ↦ by
    simpa only [t, NormedContDiffMapSupportedIn.coe_smul, Pi.smul_apply,
      supportedBaseMul_apply] using (denominator_isUnit_iff (hAA y) (f y)).1 (hf y)
  have htx : t x = (2⁻¹ : ℝ) • (A x * f x) := by simp [t]
  have heval : sectionCayley hA f x = -t x * Ring.inverse (1 - t x) := by
    change (-(t + supportedLeftMul t (supportedInverseIncrement t))) x = _
    simp only [NormedContDiffMapSupportedIn.coe_neg,
      NormedContDiffMapSupportedIn.coe_add, Pi.neg_apply, Pi.add_apply,
      supportedLeftMul_apply, supportedInverseIncrement_apply t ht x]
    noncomm_ring
  rw [heval]
  apply (hf x).mul_right_cancel
  rw [cayley_mul_denominator _ _ (hf x)]
  rw [denominator_eq (hAA x) (f x), ← htx, mul_smul_comm, mul_assoc,
    Ring.inverse_mul_cancel _ (ht x), mul_one]
  simp only [htx, smul_neg, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, mul_add, hAA x]
  abel

/-- Evaluation of the inverse map is the actual rational inverse minus its base. -/
theorem sectionInverseCayley_apply {A : X → R} (hA : ContDiff ℝ k A) (C : E)
    (hC : ∀ x, IsUnit (1 - C x)) (x : X) :
    sectionInverseCayley hA C x = inverseCayleyFormula (A x) (C x) - A x := by
  simp only [sectionInverseCayley, NormedContDiffMapSupportedIn.coe_smul, Pi.smul_apply,
    supportedBaseMul_apply, NormedContDiffMapSupportedIn.coe_add, Pi.add_apply,
    supportedLeftMul_apply, supportedInverseIncrement_apply C hC x]
  apply (hC x).mul_right_cancel
  rw [smul_mul_assoc, sub_mul, inverseCayley_mul_denominator _ _ (hC x)]
  have hi := Ring.inverse_mul_cancel (1 - C x) (hC x)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) 2 * A x * C x * hi

/-- The forward Cayley map is smooth in the supported section norm on its full domain. -/
theorem contDiffAt_sectionCayley {A : X → R} (hA : ContDiff ℝ k A)
    (hAA : ∀ x, A x * A x = -1) {f : E} {n : WithTop ℕ∞}
    (hf : ∀ x, IsUnit (1 - A x * (A x + f x))) :
    ContDiffAt ℝ n (sectionCayley hA : E → E) f := by
  let T : E → E := fun g ↦ (2⁻¹ : ℝ) • supportedBaseMul hA g
  change ContDiffAt ℝ n (fun g : E ↦
    -(T g + supportedLeftMul (T g) (supportedInverseIncrement (T g)))) f
  have ht : ∀ x, IsUnit (1 - T f x) := fun x ↦ by
    simpa only [T,
      NormedContDiffMapSupportedIn.coe_smul, Pi.smul_apply, supportedBaseMul_apply] using
      (denominator_isUnit_iff (hAA x) (f x)).1 (hf x)
  have hT : ContDiffAt ℝ n T f :=
    (supportedBaseMul hA).contDiff.contDiffAt.const_smul (2⁻¹ : ℝ)
  have hi : ContDiffAt ℝ n (fun g : E ↦ supportedInverseIncrement (T g)) f :=
    (contDiffAt_supportedInverseIncrement (n := n) ht).comp f hT
  have hL : ContDiff ℝ n (supportedLeftMul : E → E →L[ℝ] E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E) (F := E →L[ℝ] E) (n := n)
      (supportedLeftMul (X := X) (R := R) (k := k) (K := K))
  exact (hT.add ((hL.contDiffAt.comp f hT).clm_apply hi)).neg

/-- The inverse chart is smooth to arbitrary order in the supported `Cᵏ` norm. -/
theorem contDiffAt_sectionInverseCayley {A : X → R} (hA : ContDiff ℝ k A)
    {C : E} {n : WithTop ℕ∞} (hC : ∀ x, IsUnit (1 - C x)) :
    ContDiffAt ℝ n (sectionInverseCayley hA : E → E) C := by
  have hi := contDiffAt_supportedInverseIncrement (n := n) hC
  have hm : ContDiffAt ℝ n (fun D : E ↦ D + supportedLeftMul D (supportedInverseIncrement D))
      C := contDiffAt_id.add (supportedLeftMul.contDiff.contDiffAt.clm_apply hi)
  exact ((supportedBaseMul hA).contDiff.contDiffAt.comp C hm).const_smul (2 : ℝ)

/-- The forward section-chart domain is open in the actual supported norm. -/
theorem isOpen_sectionCayleyDomain {A : X → R} (hA : ContDiff ℝ k A)
    (hAA : ∀ x, A x * A x = -1) :
    IsOpen {f : E | ∀ x, IsUnit (1 - A x * (A x + f x))} := by
  have heq : {f : E | ∀ x, IsUnit (1 - A x * (A x + f x))} =
      (fun f : E ↦ (2⁻¹ : ℝ) • supportedBaseMul hA f) ⁻¹'
        {C : E | ∀ x, IsUnit (1 - C x)} := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, NormedContDiffMapSupportedIn.coe_smul,
      Pi.smul_apply, supportedBaseMul_apply]
    exact forall_congr' fun x ↦ denominator_isUnit_iff (hAA x) (f x)
  rw [heq]
  exact isOpen_supportedInverseDomain.preimage
    ((supportedBaseMul hA).continuous.const_smul (2⁻¹ : ℝ))

/-- The supported section charts are genuine open partial homeomorphisms in the
`Cᵏ` norm, even when the base field varies. -/
def sectionCayleyOpenPartialHomeomorph {A : X → R} (hA : ContDiff ℝ k A)
    (hAA : ∀ x, A x * A x = -1) : OpenPartialHomeomorph E E where
  toFun := sectionCayley hA
  invFun := sectionInverseCayley hA
  source := {f | ∀ x, IsUnit (1 - A x * (A x + f x))}
  target := {C | ∀ x, IsUnit (1 - C x)}
  map_source' := fun f hf x ↦ by
    rw [sectionCayley_apply hA hAA f hf x]
    exact isUnit_one_sub_cayleyFormula _ _ isUnit_two (hf x)
  map_target' := fun C hC x ↦ by
    rw [sectionInverseCayley_apply hA C hC x, add_sub_cancel]
    exact isUnit_one_sub_mul_inverseCayleyFormula (hAA x) _ isUnit_two (hC x)
  left_inv' := fun f hf ↦ by
    have hC : ∀ x, IsUnit (1 - sectionCayley hA f x) := fun x ↦ by
      rw [sectionCayley_apply hA hAA f hf x]
      exact isUnit_one_sub_cayleyFormula _ _ isUnit_two (hf x)
    ext x
    rw [sectionInverseCayley_apply hA _ hC x, sectionCayley_apply hA hAA f hf x,
      inverseCayleyFormula_cayleyFormula (hAA x) _ isUnit_two (hf x), add_sub_cancel_left]
  right_inv' := fun C hC ↦ by
    have hf : ∀ x, IsUnit (1 - A x * (A x + sectionInverseCayley hA C x)) := fun x ↦ by
      rw [sectionInverseCayley_apply hA C hC x, add_sub_cancel]
      exact isUnit_one_sub_mul_inverseCayleyFormula (hAA x) _ isUnit_two (hC x)
    ext x
    rw [sectionCayley_apply hA hAA _ hf x, sectionInverseCayley_apply hA C hC x,
      add_sub_cancel, cayleyFormula_inverseCayleyFormula (hAA x) _ isUnit_two (hC x)]
  open_source := isOpen_sectionCayleyDomain hA hAA
  open_target := isOpen_supportedInverseDomain
  continuousOn_toFun := fun _ hf ↦
    (contDiffAt_sectionCayley (n := 0) hA hAA hf).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hC ↦
    (contDiffAt_sectionInverseCayley (n := 0) hA hC).continuousAt.continuousWithinAt

/-- The full section chart and its inverse are smooth on their open domains. -/
theorem contDiffOn_sectionCayleyOpenPartialHomeomorph {A : X → R} (hA : ContDiff ℝ k A)
    (hAA : ∀ x, A x * A x = -1) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (sectionCayleyOpenPartialHomeomorph (K := K) hA hAA)
        (sectionCayleyOpenPartialHomeomorph (K := K) hA hAA).source ∧
      ContDiffOn ℝ n (sectionCayleyOpenPartialHomeomorph (K := K) hA hAA).symm
        (sectionCayleyOpenPartialHomeomorph (K := K) hA hAA).target :=
  ⟨fun _ hf ↦ (contDiffAt_sectionCayley hA hAA hf).contDiffWithinAt,
    fun _ hC ↦ (contDiffAt_sectionInverseCayley hA hC).contDiffWithinAt⟩

/-- A change of base in the same supported section space. Here `D` is the supported
increment of the old base from the new base. -/
def sectionCayleyTransition {A B : X → R} (hA : ContDiff ℝ k A) (hB : ContDiff ℝ k B)
    (D C : E) : E :=
  sectionCayley hB (sectionInverseCayley hA C + D)

/-- The Banach-space transition agrees with the actual rational fibre transition. -/
theorem sectionCayleyTransition_apply {A B : X → R} (hA : ContDiff ℝ k A)
    (hB : ContDiff ℝ k B) (hBB : ∀ x, B x * B x = -1) (D C : E)
    (hD : ∀ x, D x = A x - B x) (hC : ∀ x, IsUnit (1 - C x))
    (hBC : ∀ x, IsUnit (1 - B x * inverseCayleyFormula (A x) (C x))) (x : X) :
    sectionCayleyTransition hA hB D C x = cayleyTransition (A x) (B x) (C x) := by
  have heq (y : X) : B y + (sectionInverseCayley hA C + D) y =
      inverseCayleyFormula (A y) (C y) := by
    simp only [NormedContDiffMapSupportedIn.coe_add, Pi.add_apply,
      sectionInverseCayley_apply hA C hC y, hD y]
    abel
  rw [sectionCayleyTransition, sectionCayley_apply hB hBB _
    (fun y ↦ by rw [heq]; exact hBC y) x, heq]
  rfl

/-- The actual change of base is smooth in the supported `Cᵏ` norm. -/
theorem contDiffAt_sectionCayleyTransition {A B : X → R} (hA : ContDiff ℝ k A)
    (hB : ContDiff ℝ k B) (hBB : ∀ x, B x * B x = -1) (D : E)
    {C : E} {n : WithTop ℕ∞} (hC : ∀ x, IsUnit (1 - C x))
    (hBC : ∀ x, IsUnit (1 - B x * (B x + (sectionInverseCayley hA C + D) x))) :
    ContDiffAt ℝ n (sectionCayleyTransition hA hB D : E → E) C :=
  (contDiffAt_sectionCayley hB hBB hBC).comp C
    ((contDiffAt_sectionInverseCayley hA hC).add contDiffAt_const)

omit [CompleteSpace R] in
/-- The forward chart preserves every prescribed zero set, without a collar condition. -/
theorem sectionCayley_eqOn_zero {A : X → R} (hA : ContDiff ℝ k A) {f : E}
    {S : Set X} (hf : EqOn (f : X → R) 0 S) :
    EqOn (sectionCayley hA f : X → R) 0 S := by
  intro x hx
  simp [sectionCayley, supportedBaseMul_apply, hf hx]

omit [CompleteSpace R] in
/-- The inverse increment preserves every prescribed zero set. -/
theorem sectionInverseCayley_eqOn_zero {A : X → R} (hA : ContDiff ℝ k A) {C : E}
    {S : Set X} (hC : EqOn (C : X → R) 0 S) :
    EqOn (sectionInverseCayley hA C : X → R) 0 S := by
  intro x hx
  simp [sectionInverseCayley, supportedBaseMul_apply, hC hx]

end JainFirst.UREG
