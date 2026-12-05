module

public import JainFirst.Floer.GraphConstantDiscEvaluationCoordinates
public import JainFirst.Floer.GraphConstantDiscCoordinates
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import all JainFirst.Floer.GraphConstantDiscEvaluationCoordinates
import all JainFirst.Floer.GraphConstantDiscLinearization
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscSobolev
import all JainFirst.NativeInterface.V2.Decorated

/-!
# The actual constant-disc kernel is its physical marked tangent plane

Every completed kernel vector is the literal three-slot jet of one
constant in the original tangent plane. Evaluation at the fixed boundary
mark is a continuous linear equivalence, and its inverse inserts that
same constant on the complete closed disc.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- The actual continuous marked value, with its original boundary-plane type. -/
def graphConstantDiscMarkedEvaluation (e : E ≃L[ℝ] C) (P : Submodule ℝ E)
    (hq : 2 < q) : W(P) →L[ℝ] P :=
  ((ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : K)).comp
    (graphConstantDiscValue e P hq)).codRestrict P (fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, circleInclusion, Circle.coe_one] using
        graphConstantDiscValue_mem_boundary e P hq x (1 : Circle))

/-- The original continuous value reader is faithful on completed jets. -/
theorem graphConstantDiscValue_injective (e : E ≃L[ℝ] C) (P : Submodule ℝ E)
    (hq : 2 < q) : Injective (graphConstantDiscValue e P hq) := by
  intro x y he
  let G := graphConstantDiscNativeEquiv (q := q) e P
  apply G.injective
  apply compactDiscWeakL_injective (fun _ : ℂ ↦ P.map e.toLinearMap)
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hq (compactDiscWeakL _ (G x)),
    representativeL_ae hq (compactDiscWeakL _ (G y)),
    ae_restrict_mem disc.isOpen.measurableSet] with z hx hy hz
  have hw := congrArg (fun f : C(K, E) ↦ e (f ⟨z, ball_subset_closedBall hz⟩)) he
  change e (e.symm _) = e (e.symm _) at hw
  rw [e.apply_symm_apply, e.apply_symm_apply] at hw
  exact ((hx hz).symm.trans hw).trans (hy hz)

private theorem scalarKernel_raw (hq : 2 < q)
    (x : (compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes).ker) :
    (x.val.val : ℂ → ℂ × ℂ × ℂ) =ᵐ[μ]
      fun _ ↦ (((roundDiscConstantKernelEquiv hq x : ℝ) : ℂ), 0, 0) := by
  obtain ⟨c, hc⟩ := roundDiscConstantValue_eq_const hq x.val x.property
  have he : roundDiscConstantKernelEquiv hq x = c := by
    change (roundDiscConstantValue hq x.val ⟨1, by simp⟩).re = c
    rw [hc, Complex.ofReal_re]
  rw [he]
  let u := compactDiscWeakL roundDiscConstantPlanes x.val
  obtain ⟨v, hv, hd⟩ := exists_of_contDiff (p := (q : ℝ≥0∞))
    (show ContDiff ℝ 1 (fun _ : ℂ ↦ (c : ℂ)) from contDiff_const)
  have huv : u = v := by
    apply valueL_injective
    apply Lp.ext
    filter_upwards [representativeL_ae hq u, hv,
      ae_restrict_mem disc.isOpen.measurableSet] with z hu hv hz
    exact (hu hz).symm.trans ((hc ⟨z, ball_subset_closedBall hz⟩).trans hv.symm)
  have hr := compactDiscRawJetL_compactDiscWeakL roundDiscConstantPlanes x.val
  change compactDiscRawJetL u = x.val.val at hr
  rw [huv] at hr
  rw [← hr]
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  have hw : compactDiscRawJetL v =ᵐ[discMeasure]
      fun z ↦ (valueL v z, derivativeL v z 1, derivativeL v z Complex.I) := by
    exact (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
      (compactDiscRawJetL_ae v)
  filter_upwards [hw, hv, hd] with z hw hv hd
  rw [hw, hv, hd]
  simp

section ScalarCoordinates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)

/-- Every actual constant-plane CR kernel vector is a literal constant
jet in the original physical tangent plane. -/
theorem graphConstantDiscKernel_exists_constant_raw (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i)
    (x : (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A).ker) :
    ∃ c : P, (x.val.val : ℂ → E × E × E) =ᵐ[μ] jet (fun _ ↦ c.val) := by
  let G := graphConstantDiscScalarEquiv (p := (q : ℝ≥0∞)) P R hP
  have hz (i : ι) : compactDiscResidualL roundDiscConstantPlanes (G x.val i) = 0 :=
    (graphConstantDiscScalar_zero_iff P A R hP hA x.val).1 x.property i
  let r : ι → ℝ := fun i ↦ roundDiscConstantKernelEquiv hq ⟨G x.val i, hz i⟩
  let c : E := R.symm (fun i ↦ (r i : ℂ))
  have hPc : c ∈ P := by
    apply (hP 1 (by simp [discBoundary]) c).1
    rw [mem_graphDiscPiPlanes]
    intro i
    rw [roundDiscConstantPlanes_mem]
    change (R (R.symm _) i).im = 0
    rw [R.apply_symm_apply]
    exact Complex.ofReal_im (r i)
  refine ⟨⟨c, hPc⟩, ?_⟩
  have hs : ∀ᵐ z ∂μ, ∀ i, (G x.val i).val z = ((r i : ℂ), 0, 0) := by
    exact ae_all_iff.2 fun i ↦ scalarKernel_raw hq ⟨G x.val i, hz i⟩
  have hg : ∀ᵐ z ∂μ, ∀ i, (G x.val i).val z =
      (R (x.val.val z).1 i, R (x.val.val z).2.1 i, R (x.val.val z).2.2 i) :=
    ae_all_iff.2 fun i ↦ graphConstantDiscScalarEquiv_raw P R hP x.val i
  filter_upwards [hs, hg] with z hs hg
  have he (i : ι) := (hg i).symm.trans (hs i)
  have hv : (x.val.val z).1 = c := by
    apply R.injective
    change R (x.val.val z).1 = R (R.symm _)
    rw [R.apply_symm_apply]
    exact funext fun i ↦ congrArg Prod.fst (he i)
  have hx : (x.val.val z).2.1 = 0 := by
    apply R.injective
    rw [R.map_zero]
    exact funext fun i ↦ congrArg (fun t : ℂ × ℂ × ℂ ↦ t.2.1) (he i)
  have hy : (x.val.val z).2.2 = 0 := by
    apply R.injective
    rw [R.map_zero]
    exact funext fun i ↦ congrArg (fun t : ℂ × ℂ × ℂ ↦ t.2.2) (he i)
  simp only [surfaceJet, compactDiscNorm, one_smul, fderivWithin_const_apply, zero_apply]
  exact Prod.ext hv (Prod.ext hx hy)

/-- Kernel vectors are constant at every point of the entire closed disc,
and the constant is the original marked trace. -/
theorem graphConstantDiscKernel_value (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i)
    (x : (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A).ker) (z : K) :
    graphConstantDiscValue e P hq x.val z =
      (graphConstantDiscMarkedEvaluation e P hq x.val).val := by
  obtain ⟨c, hc⟩ := graphConstantDiscKernel_exists_constant_raw hq P A R hP hA x
  have hv (w : K) : graphConstantDiscValue e P hq x.val w = c.val :=
    graphConstantDiscValue_represented e P hq x.val contDiffOn_const hc w
  exact (hv z).trans (hv ⟨1, by simp⟩).symm


/-- The actual tangent plane in scalar real coordinates. -/
def graphConstantDiscPlaneEquiv (P : Submodule ℝ E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P) :
    P ≃ₗ[ℝ] (ι → ℝ) := by
  have him (c : P) (i : ι) : (R c.val i).im = 0 := by
    have h := (mem_graphDiscPiPlanes _ _ _).1 ((hP 1 (by simp [discBoundary]) c.val).2 c.property) i
    exact (roundDiscConstantPlanes_mem _ _).1 h
  have hmem (c : ι → ℝ) : R.symm (fun i ↦ (c i : ℂ)) ∈ P := by
    apply (hP 1 (by simp [discBoundary]) _).1
    rw [mem_graphDiscPiPlanes]
    intro i
    rw [R.apply_symm_apply, roundDiscConstantPlanes_mem]
    exact Complex.ofReal_im (c i)
  exact {
    toFun := fun c i ↦ (R c.val i).re
    invFun := fun c ↦ ⟨R.symm (fun i ↦ (c i : ℂ)), hmem c⟩
    left_inv := by
      intro c
      apply Subtype.ext
      apply R.injective
      rw [R.apply_symm_apply]
      funext i
      exact Complex.ext (by simp) (by simp [him c i])
    right_inv := by
      intro c
      funext i
      change (R (R.symm (fun i ↦ (c i : ℂ))) i).re = c i
      rw [R.apply_symm_apply]
      exact Complex.ofReal_re (c i)
    map_add' := by
      intro c d
      funext i
      simp only [Submodule.coe_add, map_add, Pi.add_apply, Complex.add_re]
    map_smul' := by
      intro a c
      funext i
      simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, Complex.smul_re,
        RingHom.id_apply] }

/-- Marked evaluation identifies the exact native constant kernel with
its original tangent plane, in both directions and with its actual norms. -/
def graphConstantDiscKernelEquiv (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) :
    (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A).ker ≃L[ℝ] P := by
  let D := graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A
  obtain ⟨hF, hI, hS⟩ := graphDiscConstantDerivative_regular hq (fun _ ↦ P) A R hP hA
  let : FiniteDimensional ℝ D.ker := hF.finite_ker
  let eP := graphConstantDiscPlaneEquiv P R hP
  let : FiniteDimensional ℝ P := eP.symm.finiteDimensional
  let ev := (graphConstantDiscMarkedEvaluation e P hq).comp D.ker.subtypeL
  have hi : Injective ev := by
    intro x y he
    apply Subtype.ext
    apply graphConstantDiscValue_injective e P hq
    apply ContinuousMap.ext
    intro z
    exact (graphConstantDiscKernel_value e hq P A R hP hA x z).trans
      ((congrArg Subtype.val he).trans
        (graphConstantDiscKernel_value e hq P A R hP hA y z).symm)
  have hdim : Module.finrank ℝ D.ker = Fintype.card ι := by
    rw [ContinuousLinearMap.index_of_surjective _ hS] at hI
    exact Int.ofNat_inj.mp hI
  have hdimP : Module.finrank ℝ P = Fintype.card ι := by
    rw [eP.finrank_eq]
    simp
  have hs : Surjective ev.toLinearMap := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      («K» := ℝ) (V := D.ker) (V₂ := P) (f := ev.toLinearMap) (hdim.trans hdimP.symm)).1
    exact hi
  let l : D.ker ≃ₗ[ℝ] P := LinearEquiv.ofBijective ev.toLinearMap ⟨hi, hs⟩
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := D.ker) (F := P) l

/-- The equivalence is the actual mark-1 trace, not an arbitrary abstract
identification between equal-dimensional spaces. -/
@[simp] theorem graphConstantDiscKernelEquiv_apply (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i)
    (x : (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A).ker) :
    graphConstantDiscKernelEquiv e hq P A R hP hA x =
      graphConstantDiscMarkedEvaluation e P hq x.val := rfl

/-- The inverse inserts the very same physical constant throughout the
closed disc, including its fixed boundary mark. -/
theorem graphConstantDiscKernelEquiv_symm_value (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) (c : P) (z : K) :
    graphConstantDiscValue e P hq
      ((graphConstantDiscKernelEquiv e hq P A R hP hA).symm c).val z = c.val := by
  rw [graphConstantDiscKernel_value e hq P A R hP hA]
  have h := (graphConstantDiscKernelEquiv e hq P A R hP hA).apply_symm_apply c
  exact congrArg Subtype.val h

end ScalarCoordinates

end JainFirst.NativeInterface.V2
