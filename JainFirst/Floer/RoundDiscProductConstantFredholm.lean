module

public import JainFirst.Floer.RoundDiscProductConstantNative
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all JainFirst.Floer.RoundDiscProductConstantNative
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscSobolev
import all JainFirst.DiscRotatingLine
import all TauCeti.Analysis.Complex.UnitDisc.RotatingLineBoundary

/-!
# Index one and actual constant kernel of the round scalar factor

After the exact weak/native identification, the zero-twist classical
kernel is interpreted in the original raw coordinates. Its members are
real constants on the entire source. The raw Cartesian residual is onto
its literal Lp target, and the constant kernel has index one.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology ComplexConjugate

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 135000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

local notation "P" => roundDiscConstantPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscConstantPlanes
local notation "Z" => LinearMap.ker
  (ContinuousLinearMap.toLinearMap (compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes))
local notation "B" => RotatingW1p hq 0
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes
local notation "K" => closedBall (0 : ℂ) 1

/-- The actual closed-source value of the native real-line jet. -/
def roundDiscConstantValue : W →L[ℝ] C(K, ℂ) :=
  (representativeL hq).comp (compactDiscWeakL P)

/-- The zero-twist polynomial kernel consists of actual constant maps,
including at the closed boundary. -/
private theorem rotating_zero_constant (u : B) (hu : rotatingDbarL hq 0 u = 0) :
    ∃ c : ℝ, ∀ z : K, representativeL hq u.val z = (c : ℂ) := by
  let x : (rotatingDbarL hq 0).ker := ⟨u, hu⟩
  let g := rotatingDbarKernelEquiv hq 0 x
  let F := (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel 0).symm g
  have hmem := mem_conjReciprocalPolynomials_iff.1 F.property
  have hF : F.val = Polynomial.C (F.val.coeff 0) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    cases n with
    | zero => simp
    | succ n => rw [Polynomial.coeff_C_succ, hmem.1 _ (by omega)]
  have hconj := hmem.2 0 0 (by norm_num)
  have him : (F.val.coeff 0).im = 0 := by
    have he := congrArg Complex.im hconj
    simp only [conj_im] at he
    linarith
  refine ⟨(F.val.coeff 0).re, fun z ↦ ?_⟩
  have h := (eval_conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel_symm_apply g z).symm
  change representativeL hq u.val z = F.val.eval (z : ℂ) at h
  rw [h, hF, Polynomial.eval_C]
  exact (Complex.ext (by simp) (by simp [him])).symm

/-- An original raw native zero represents one real constant on the complete source. -/
theorem roundDiscConstantValue_eq_const (x : W) (hx : D x = 0) :
    ∃ c : ℝ, ∀ z : K, roundDiscConstantValue hq x z = (c : ℂ) :=
  rotating_zero_constant hq (roundDiscConstantWeakEquiv hq x)
    ((compactDiscResidualL_eq_zero_iff P x).1 hx)

private theorem exists_roundDiscConstant_one :
    ∃ x : W, D x = 0 ∧ ∀ z : K, roundDiscConstantValue hq x z = 1 := by
  obtain ⟨v, hv, hd⟩ := exists_of_contDiff (p := (q : ℝ≥0∞))
    (show ContDiff ℝ 1 (fun _ : ℂ ↦ (1 : ℂ)) from contDiff_const)
  have hr (z : K) : representativeL hq v z = 1 :=
    representativeL_eq_of_ae_eq hq v continuousOn_const hv z
  have hB : v ∈ RotatingW1p hq 0 := by
    apply (mem_boundarySubmodule hq id (rotatingLine 0)).2
    intro w
    change representativeL hq v (circleInclusion w) ∈ rotatingLine 0 w
    rw [hr (circleInclusion w)]
    simp
  let u : B := ⟨v, hB⟩
  let x := (roundDiscConstantWeakEquiv hq).symm u
  have hx : roundDiscConstantWeakEquiv hq x = u := (roundDiscConstantWeakEquiv hq).apply_symm_apply u
  have hV : compactDiscWeakL P x = v := congrArg Subtype.val hx
  have hz : dbarL v = 0 := by
    apply Lp.ext
    filter_upwards [(conjWirtingerPartL (E := ℂ)).coeFn_compLpL (derivativeL v), hd,
      Lp.coeFn_zero ℂ q discMeasure] with z h h' hz
    change dbarL v z = _ at h
    rw [h, h', hz, fderiv_const_apply, map_zero]
    rfl
  refine ⟨x, (compactDiscResidualL_eq_zero_iff P x).2 ?_, fun z ↦ ?_⟩
  · rwa [hV]
  · change representativeL hq (compactDiscWeakL P x) z = 1
    rw [hV]
    exact hr z

private theorem roundDiscConstantValue_injective : Injective (roundDiscConstantValue hq) := by
  intro x y he
  apply compactDiscWeakL_injective P
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hq (compactDiscWeakL P x),
    representativeL_ae hq (compactDiscWeakL P y), ae_restrict_mem disc.isOpen.measurableSet]
    with z hx hy hz
  exact ((hx hz).symm.trans (congrArg (fun f : C(K, ℂ) ↦ f ⟨z, ball_subset_closedBall hz⟩) he)).trans (hy hz)

/-- Insert the actual real constant as a vector in the genuine native kernel. -/
def roundDiscConstantKernelWrite : ℝ →L[ℝ] Z :=
  let x := (exists_roundDiscConstant_one hq).choose
  let b : Z := ⟨x, (exists_roundDiscConstant_one hq).choose_spec.1⟩
  (1 : ℝ →L[ℝ] ℝ).smulRight b

@[simp] theorem roundDiscConstantKernelWrite_value (c : ℝ) (z : K) :
    roundDiscConstantValue hq (roundDiscConstantKernelWrite hq c).val z = (c : ℂ) := by
  change (roundDiscConstantValue hq (c • (exists_roundDiscConstant_one hq).choose)) z = _
  rw [map_smul, ContinuousMap.smul_apply, (exists_roundDiscConstant_one hq).choose_spec.2 z]
  simp [Complex.real_smul]

/-- Evaluation at the fixed literal first mark is the inverse of inserting
actual real constants. The equivalence uses the exact raw-kernel topology. -/
def roundDiscConstantKernelEquiv : Z ≃L[ℝ] ℝ := by
  let z : K := ⟨1, by simp⟩
  let eval : Z →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousMap.evalCLM ℝ z).comp
    ((roundDiscConstantValue hq).comp (D).ker.subtypeL))
  refine ContinuousLinearEquiv.equivOfInverse eval (roundDiscConstantKernelWrite hq) ?_ ?_
  · intro x
    obtain ⟨c, hc⟩ := roundDiscConstantValue_eq_const hq x.val x.property
    have he : eval x = c := by
      change (roundDiscConstantValue hq x.val z).re = c
      rw [hc z, Complex.ofReal_re]
    apply Subtype.ext
    apply roundDiscConstantValue_injective hq
    ext w
    rw [he, roundDiscConstantKernelWrite_value, hc]
  · intro c
    change (roundDiscConstantValue hq (roundDiscConstantKernelWrite hq c).val z).re = c
    rw [roundDiscConstantKernelWrite_value, Complex.ofReal_re]

/-- The raw Cartesian equation on the constant-factor native domain is
surjective and Fredholm of integer index one. -/
theorem roundDiscConstantResidual_regular (hq : 2 < q) : (D).IsFredholm ∧ (D).index = 1 ∧ Surjective (D) := by
  have hS : Surjective (D) := by
    intro f
    obtain ⟨x, hx⟩ := roundDiscConstantDbarL_surjective hq
      ((-2 * I : ℂ)⁻¹ • compactDiscLpRead f)
    refine ⟨x, ?_⟩
    apply compactDiscLpRead_injective
    have hi := compactDiscResidualL_eq_dbarL P x
    change compactDiscLpRead (D x) = (-2 * I : ℂ) • (rotatingDbarL hq 0) (roundDiscConstantWeakL hq x) at hi
    rw [hi, show (rotatingDbarL hq 0) (roundDiscConstantWeakL hq x) = _ from hx,
      smul_smul, mul_inv_cancel₀ (mul_ne_zero (show (-2 : ℂ) ≠ 0 by norm_num) I_ne_zero), one_smul]
  have hclosed : IsClosed (W : Set (Lp (ℂ × ℂ × ℂ) q (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace W := hclosed.completeSpace_coe
  let : FiniteDimensional ℝ Z := @LinearEquiv.finiteDimensional ℝ ℝ _ _ _ (Z : Type) _ _
    (roundDiscConstantKernelEquiv hq).symm.toLinearEquiv inferInstance
  refine ⟨ContinuousLinearMap.IsFredholm.of_surjective hS, ?_, hS⟩
  have hi := (roundDiscConstantKernelEquiv hq).toLinearEquiv.finrank_eq
  rw [ContinuousLinearMap.index_of_surjective _ hS, hi]
  simp

end JainFirst.NativeInterface.V2
