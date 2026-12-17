module

public import JainFirst.StripCompatibleParameters
public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all TauCeti.Analysis.Distribution.TestFunction.Banach
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import all Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Multiplication and inversion in the supported section norm

Pointwise bilinear operations are bounded bilinear maps in the actual supported `Cᵏ`
norm. Inversion of `1 - f` is realized using the inverse of the bounded multiplication
operator on that Banach space. Its domain is exactly pointwise invertibility, and the
inverse increment is smooth in the section norm. This supplies superposition in the
section norm, rather than just smoothness of evaluation at individual points.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {K : Compacts X}

private def supportedBilinLM (B : F →L[ℝ] G →L[ℝ] H) :
    NormedContDiffMapSupportedIn X F k K →ₗ[ℝ]
      NormedContDiffMapSupportedIn X G k K →ₗ[ℝ]
        NormedContDiffMapSupportedIn X H k K where
  toFun f :=
    { toFun := fun g ↦ NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
        (ContDiffMapSupportedIn.of_support_subset (B.isBoundedBilinearMap.contDiff.comp
          (f.contDiff.prodMk g.contDiff)) (fun x hx ↦ by
            by_contra hxK
            exact hx (by simp [f.zero_on_compl hxK])))
      map_add' := fun g h ↦ NormedContDiffMapSupportedIn.ext fun x ↦ by simp
      map_smul' := fun c g ↦ NormedContDiffMapSupportedIn.ext fun x ↦ by simp }
  map_add' f g := by
    ext h x
    simp
  map_smul' c f := by
    ext g x
    simp

private theorem supportedBilinLM_apply (B : F →L[ℝ] G →L[ℝ] H)
    (f : NormedContDiffMapSupportedIn X F k K)
    (g : NormedContDiffMapSupportedIn X G k K) (x : X) :
    supportedBilinLM B f g x = B (f x) (g x) := by
  simp [supportedBilinLM, NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn]

private theorem norm_supportedBilinLM_le (B : F →L[ℝ] G →L[ℝ] H)
    (f : NormedContDiffMapSupportedIn X F k K)
    (g : NormedContDiffMapSupportedIn X G k K) :
    ‖supportedBilinLM B f g‖ ≤ (2 : ℝ) ^ k * ‖B‖ * ‖f‖ * ‖g‖ := by
  apply (NormedContDiffMapSupportedIn.norm_le_iff _ (by positivity)).2
  intro j hj x _
  have heq : ⇑(supportedBilinLM B f g) = fun y ↦ B (f y) (g y) :=
    funext (supportedBilinLM_apply B f g)
  rw [heq]
  refine (B.norm_iteratedFDeriv_le_of_bilinear f.contDiff g.contDiff x
    (by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖f‖ * ‖g‖ := by
      gcongr with i hi
      · exact f.norm_iteratedFDeriv_le_norm
          ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj) x
      · exact g.norm_iteratedFDeriv_le_norm ((Nat.sub_le j i).trans hj) x
    _ = ‖B‖ * ((2 : ℝ) ^ j * ‖f‖ * ‖g‖) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by
      have hpow : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (norm_nonneg B))
        (mul_nonneg (norm_nonneg f) (norm_nonneg g))]

/-- Pointwise bilinear superposition is bounded in the supported `Cᵏ` section norm. -/
def supportedBilin (B : F →L[ℝ] G →L[ℝ] H) :
    NormedContDiffMapSupportedIn X F k K →L[ℝ]
      NormedContDiffMapSupportedIn X G k K →L[ℝ]
        NormedContDiffMapSupportedIn X H k K :=
  (supportedBilinLM B).mkContinuous₂ ((2 : ℝ) ^ k * ‖B‖) (norm_supportedBilinLM_le B)

/-- Evaluation of bounded bilinear superposition is the pointwise operation. -/
@[simp]
theorem supportedBilin_apply (B : F →L[ℝ] G →L[ℝ] H)
    (f : NormedContDiffMapSupportedIn X F k K)
    (g : NormedContDiffMapSupportedIn X G k K) (x : X) :
    supportedBilin B f g x = B (f x) (g x) :=
  supportedBilinLM_apply B f g x

/-- A uniform Leibniz bound in the actual finite-order section norm. -/
theorem norm_supportedBilin_le (B : F →L[ℝ] G →L[ℝ] H)
    (f : NormedContDiffMapSupportedIn X F k K)
    (g : NormedContDiffMapSupportedIn X G k K) :
    ‖supportedBilin B f g‖ ≤ (2 : ℝ) ^ k * ‖B‖ * ‖f‖ * ‖g‖ :=
  norm_supportedBilinLM_le B f g

section Inverse

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local notation "E" => NormedContDiffMapSupportedIn X R k K

/-- Left multiplication by a supported field, acting on the supported `Cᵏ` space. -/
def supportedLeftMul : E →L[ℝ] E →L[ℝ] E :=
  supportedBilin (ContinuousLinearMap.mul ℝ R)

omit [CompleteSpace R] in
/-- The bounded multiplication operator acts pointwise. -/
@[simp]
theorem supportedLeftMul_apply (f g : E) (x : X) :
    supportedLeftMul f g x = f x * g x :=
  supportedBilin_apply (ContinuousLinearMap.mul ℝ R) f g x

private def pointwiseInverseIncrement (f : E) (hf : ∀ x, IsUnit (1 - f x)) : E :=
  NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
    (ContDiffMapSupportedIn.of_support_subset
      (contDiff_iff_contDiffAt.2 fun x ↦
        (((contDiffAt_const.sub f.contDiff.contDiffAt).inverse (hf x)).sub
          (contDiffAt_const (c := (1 : R))))) (fun x hx ↦ by
            by_contra hxK
            exact hx (by simp [f.zero_on_compl hxK])))

private theorem isUnit_supported_of_pointwise (f : E) (hf : ∀ x, IsUnit (1 - f x)) :
    IsUnit (1 - supportedLeftMul f) := by
  let g := pointwiseInverseIncrement f hf
  have hg (x : X) : g x = Ring.inverse (1 - f x) - 1 := by
    simp [g, pointwiseInverseIncrement,
      NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn]
  refine ⟨⟨1 - supportedLeftMul f, 1 + supportedLeftMul g, ?_, ?_⟩, rfl⟩
  · ext h x
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self,
      NormedContDiffMapSupportedIn.coe_sub, NormedContDiffMapSupportedIn.coe_add,
      Pi.sub_apply, Pi.add_apply, supportedLeftMul_apply]
    rw [hg]
    have heq := Ring.mul_inverse_cancel (1 - f x) (hf x)
    linear_combination (norm := noncomm_ring) heq * h x
  · ext h x
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self,
      NormedContDiffMapSupportedIn.coe_sub, NormedContDiffMapSupportedIn.coe_add,
      Pi.sub_apply, Pi.add_apply, supportedLeftMul_apply]
    rw [hg]
    have heq := Ring.inverse_mul_cancel (1 - f x) (hf x)
    linear_combination (norm := noncomm_ring) heq * h x

/-- The increment of `(1 - f)⁻¹`, constructed by Banach-space operator inversion. -/
def supportedInverseIncrement (f : E) : E :=
  Ring.inverse (1 - supportedLeftMul f) f

omit [CompleteSpace R] in
private theorem supportedInverseIncrement_sub_mul (f : E)
    (hf : IsUnit (1 - supportedLeftMul f)) :
    supportedInverseIncrement f - supportedLeftMul f (supportedInverseIncrement f) = f := by
  change (1 - supportedLeftMul f) (Ring.inverse (1 - supportedLeftMul f) f) = f
  change ((1 - supportedLeftMul f) * Ring.inverse (1 - supportedLeftMul f)) f = f
  rw [Ring.mul_inverse_cancel _ hf]
  rfl

omit [CompleteSpace R] in
private theorem supportedInverseIncrement_sub_mul_right (f : E)
    (hf : IsUnit (1 - supportedLeftMul f)) :
    supportedInverseIncrement f - supportedLeftMul (supportedInverseIncrement f) f = f := by
  have h := supportedInverseIncrement_sub_mul f hf
  have hinj : Function.Injective (1 - supportedLeftMul f : E →L[ℝ] E) := by
    intro a b hab
    have hi := congrArg (fun y : E ↦
      (Ring.inverse ((1 : E →L[ℝ] E) - supportedLeftMul f) : E →L[ℝ] E) y) hab
    simpa only [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hf,
      one_apply_eq_self] using hi
  apply hinj
  ext x
  have hx := congrArg (fun g : E ↦ g x) h
  simp only [NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply,
    supportedLeftMul_apply] at hx
  simp only [sub_apply, one_apply_eq_self,
    NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply, supportedLeftMul_apply]
  linear_combination (norm := noncomm_ring) hx - hx * f x

/-- The exact invertibility domain in the section norm is pointwise invertibility. -/
theorem isUnit_one_sub_supportedLeftMul_iff (f : E) :
    IsUnit (1 - supportedLeftMul f) ↔ ∀ x, IsUnit (1 - f x) := by
  refine ⟨fun hf x ↦ ?_, isUnit_supported_of_pointwise f⟩
  have hl := congrArg (fun g : E ↦ g x) (supportedInverseIncrement_sub_mul f hf)
  have hr := congrArg (fun g : E ↦ g x) (supportedInverseIncrement_sub_mul_right f hf)
  simp only [NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply,
    supportedLeftMul_apply] at hl hr
  refine ⟨⟨1 - f x, 1 + supportedInverseIncrement f x, ?_, ?_⟩, rfl⟩
  · linear_combination (norm := noncomm_ring) hl
  · linear_combination (norm := noncomm_ring) hr

/-- Evaluation of the norm-smooth inverse is the actual pointwise ring inverse. -/
theorem supportedInverseIncrement_apply (f : E) (hf : ∀ x, IsUnit (1 - f x)) (x : X) :
    supportedInverseIncrement f x = Ring.inverse (1 - f x) - 1 := by
  have hu := (isUnit_one_sub_supportedLeftMul_iff f).2 hf
  apply (hf x).mul_left_cancel
  have h := congrArg (fun g : E ↦ g x) (supportedInverseIncrement_sub_mul f hu)
  simp only [NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply,
    supportedLeftMul_apply] at h
  have hi := Ring.mul_inverse_cancel (1 - f x) (hf x)
  linear_combination (norm := noncomm_ring) h - hi

/-- Pointwise invertibility is an open condition in the full supported `Cᵏ` norm. -/
theorem isOpen_supportedInverseDomain :
    IsOpen {f : E | ∀ x, IsUnit (1 - f x)} := by
  simp_rw [← isUnit_one_sub_supportedLeftMul_iff]
  have hc : Continuous (fun f : E ↦ (1 : E →L[ℝ] E) - supportedLeftMul f) :=
    continuous_const.sub (supportedLeftMul (X := X) (R := R) (k := k) (K := K)).continuous
  have hU : IsOpen {T : E →L[ℝ] E | IsUnit T} :=
    Units.isOpen (R := E →L[ℝ] E)
  exact hU.preimage hc

/-- Inversion is smooth to arbitrary order in the supported section norm. -/
theorem contDiffAt_supportedInverseIncrement {f : E} {n : WithTop ℕ∞}
    (hf : ∀ x, IsUnit (1 - f x)) :
    ContDiffAt ℝ n (supportedInverseIncrement : E → E) f := by
  have hLc : ContDiff ℝ n (supportedLeftMul : E → E →L[ℝ] E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E) (F := E →L[ℝ] E) (n := n)
      (supportedLeftMul (X := X) (R := R) (k := k) (K := K))
  have hL : ContDiffAt ℝ n (fun g : E ↦ (1 : E →L[ℝ] E) - supportedLeftMul g) f :=
    (contDiff_const.sub hLc).contDiffAt
  exact (hL.inverse ((isUnit_one_sub_supportedLeftMul_iff f).2 hf)).clm_apply contDiffAt_id

omit [CompleteSpace R] in
/-- The inverse increment vanishes at the zero field. -/
@[simp]
theorem supportedInverseIncrement_zero : supportedInverseIncrement (0 : E) = 0 := by
  simp [supportedInverseIncrement]

end Inverse

end JainFirst.UREG
