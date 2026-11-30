module

public import JainFirst.NativeInterface.V2.AffineDomainTransportPlane
public import JainFirst.NativeInterface.V2.ParametricSmallPerturbation
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.V2.AffineDomainTransportFields
import all JainFirst.Floer.AffineAnchoredEndCharts

/-! The explicit inverse and open parameter region for the moving-disc map. -/

open Complex Function Set
open scoped BigOperators ContDiff NNReal

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds

set_option backward.isDefEq.respectTransparency false

variable {P : Type*} {n : ℕ} {hn : 1 ≤ n} (A : MovingAffineEnds P n hn)

private theorem exists_transportBounds :
    ∃ b : (Fin n → ℝ≥0) × (Fin n → ℝ≥0), ∀ i,
      LipschitzWith (b.1 i) (A.referenceRadii.collarDilationField i) ∧
      LipschitzWith (b.2 i) (A.referenceRadii.collarTranslationField i) := by
  obtain ⟨C,B,h⟩ := A.referenceRadii.exists_lipschitz_transportFields
  exact ⟨(C,B),h⟩

private def transportBounds : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) :=
  Classical.choose A.exists_transportBounds

private theorem transportBounds_spec (i : Fin n) :
    LipschitzWith (A.transportBounds.1 i) (A.referenceRadii.collarDilationField i) ∧
    LipschitzWith (A.transportBounds.2 i) (A.referenceRadii.collarTranslationField i) :=
  Classical.choose_spec A.exists_transportBounds i

private def correctionTermBound (p : P) (i : Fin n) : ℝ :=
  ‖A.inputDilation p i‖ * (A.transportBounds.1 i : ℝ) +
    ‖A.inputTranslation p i‖ * (A.transportBounds.2 i : ℝ)

/-- The actual open parameter neighborhood is defined by a uniform bound on
all finite-end changes after taking out the common output affine map. -/
def transportParameters : Set P := {p | (∑ i : Fin n, A.correctionTermBound p i) < 1 / 2}

theorem mem_transportParameters_of_center (p : P)
    (hc : ∀ i, (A.radii p).center i = A.referenceRadii.center i)
    (hr : ∀ i, (A.radii p).radius i = A.referenceRadii.radius i) : p ∈ A.transportParameters := by
  have hs (i : Fin (n+1)) : A.collarScale p i = 1 := by
    rw [collarScale, hr i, div_self (A.referenceRadii.radius_pos i).ne']
  norm_num [transportParameters, correctionTermBound, inputDilation, inputTranslation,
    outputIntercept, hs, hc]

theorem planeTransport_at_center (p : P)
    (hc : ∀ i, (A.radii p).center i = A.referenceRadii.center i)
    (hr : ∀ i, (A.radii p).radius i = A.referenceRadii.radius i) (w : ℂ) :
    A.planeTransport p w = w := by
  have hs (i : Fin (n+1)) : A.collarScale p i = 1 := by
    rw [collarScale, hr i, div_self (A.referenceRadii.radius_pos i).ne']
  simp [planeTransport, planeCorrection, correctionTerm, inputDilation, inputTranslation,
    outputIntercept, hs, hc]

private theorem norm_sub_correctionTerm_le (p : P) (i : Fin n) (x y : ℂ) :
    ‖A.correctionTerm p i x - A.correctionTerm p i y‖ ≤ A.correctionTermBound p i * ‖x - y‖ := by
  let a := A.inputDilation p i
  let b := A.inputTranslation p i
  let f := A.referenceRadii.collarDilationField i
  let g := A.referenceRadii.collarTranslationField i
  have hF := (A.transportBounds_spec i).1.norm_sub_le x y
  have hG := (A.transportBounds_spec i).2.norm_sub_le x y
  change ‖(a • f x + b • g x) - (a • f y + b • g y)‖ ≤ _
  rw [show (a • f x + b • g x) - (a • f y + b • g y) =
    a • (f x - f y) + b • (g x - g y) by rw [smul_sub,smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  calc
    ‖a‖ * ‖f x - f y‖ + ‖b‖ * ‖g x - g y‖ ≤
        ‖a‖ * ((A.transportBounds.1 i : ℝ) * ‖x-y‖) +
          ‖b‖ * ((A.transportBounds.2 i : ℝ) * ‖x-y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
    _ = _ := by unfold correctionTermBound; dsimp only [a,b]; ring

theorem planeCorrection_lipschitz {p : P} (hp : p ∈ A.transportParameters) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun w ↦ A.planeCorrection (p,w)) := by
  apply lipschitzWith_iff_norm_sub_le.2
  intro x y
  change ‖A.planeCorrection (p,x) - A.planeCorrection (p,y)‖ ≤ (1 / 2 : ℝ) * ‖x-y‖
  unfold planeCorrection
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ ↦ A.norm_sub_correctionTerm_le p i x y)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)

/-- Actual inverse of the finite-coordinate transport on its small parameter region. -/
def planeTransportInverse (p : P) (w : ℂ) : ℂ :=
  smallCorrectionInverse A.planeCorrection
    (p,(A.collarScale p 0)⁻¹ • (w - (A.outputIntercept p : ℂ)))

theorem planeTransportInverse_left {p : P} (hp : p ∈ A.transportParameters) (w : ℂ) :
    A.planeTransportInverse p (A.planeTransport p w) = w := by
  have h := A.planeCorrection_lipschitz hp
  rw [planeTransportInverse, planeTransport, add_sub_cancel_right, smul_smul, inv_mul_cancel₀
    (A.collarScale_pos p 0).ne', one_smul, smallCorrectionInverse_eq _ h,
    ← smallCorrectionHomeomorph_apply _ h, Homeomorph.symm_apply_apply]

theorem planeTransportInverse_right {p : P} (hp : p ∈ A.transportParameters) (w : ℂ) :
    A.planeTransport p (A.planeTransportInverse p w) = w := by
  have h := A.planeCorrection_lipschitz hp
  rw [planeTransport, planeTransportInverse, smallCorrectionInverse_eq _ h,
    ← smallCorrectionHomeomorph_apply _ h, Homeomorph.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ (A.collarScale_pos p 0).ne', one_smul, sub_add_cancel]

theorem planeTransport_bijective {p : P} (hp : p ∈ A.transportParameters) :
    Bijective (A.planeTransport p) :=
  ⟨(Function.LeftInverse.injective (A.planeTransportInverse_left hp)),
    (Function.RightInverse.surjective (A.planeTransportInverse_right hp))⟩

/-- The induced real-axis map preserves the order between all finite marks. -/
theorem planeTransport_real_strictMono {p : P} (hp : p ∈ A.transportParameters) :
    StrictMono (fun x : ℝ ↦ (A.planeTransport p (x : ℂ)).re) := by
  intro x y hxy
  have hLip := (A.planeCorrection_lipschitz hp).norm_sub_le (y : ℂ) (x : ℂ)
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxy)] at hLip
  have hLow := (abs_le.mp (abs_re_le_norm (A.planeCorrection (p,(y : ℂ)) -
    A.planeCorrection (p,(x : ℂ))))).1
  rw [sub_re] at hLow
  simp only [planeTransport, add_re, smul_re, ofReal_re, smul_eq_mul]
  apply add_lt_add_left
  apply mul_lt_mul_of_pos_left _ (A.collarScale_pos p 0)
  change (1 / 2 : ℝ) * (y-x) ≥ ‖A.planeCorrection (p,(y : ℂ)) -
    A.planeCorrection (p,(x : ℂ))‖ at hLip
  linarith only [hxy, hLip, hLow]

section Smooth

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (hc : ∀ i, ContDiff ℝ ∞ (fun p ↦ (A.radii p).center i))
variable (hr : ∀ i, ContDiff ℝ ∞ (fun p ↦ (A.radii p).radius i))

include hr in
theorem collarScale_contDiff (i : Fin (n+1)) : ContDiff ℝ ∞ (fun p ↦ A.collarScale p i) :=
  (hr i).div_const _

include hc hr in
theorem outputIntercept_contDiff : ContDiff ℝ ∞ A.outputIntercept :=
  (hc 0).sub ((A.collarScale_contDiff hr 0).mul contDiff_const)

include hr in
private theorem inputDilation_contDiff (i : Fin n) : ContDiff ℝ ∞ (fun p ↦ A.inputDilation p i) :=
  ((A.collarScale_contDiff hr i.succ).div (A.collarScale_contDiff hr 0)
    (fun p ↦ (A.collarScale_pos p 0).ne')).sub contDiff_const

include hc hr in
private theorem inputTranslation_contDiff (i : Fin n) :
    ContDiff ℝ ∞ (fun p ↦ A.inputTranslation p i) :=
  (((hc i.succ).sub (A.outputIntercept_contDiff hc hr)).div (A.collarScale_contDiff hr 0)
    (fun p ↦ (A.collarScale_pos p 0).ne')).sub contDiff_const

include hc hr in
theorem transportParameters_isOpen : IsOpen A.transportParameters := by
  unfold transportParameters
  apply isOpen_lt _ continuous_const
  apply continuous_finsetSum _
  intro i _
  exact ((A.inputDilation_contDiff hr i).continuous.norm.mul continuous_const).add
    ((A.inputTranslation_contDiff hc hr i).continuous.norm.mul continuous_const)

include hc hr in
theorem planeCorrection_contDiff : ContDiff ℝ ∞ A.planeCorrection := by
  unfold planeCorrection correctionTerm
  apply ContDiff.sum
  intro i _
  exact (((A.inputDilation_contDiff hr i).comp contDiff_fst).smul
    ((A.referenceRadii.collarDilationField_contDiff i).comp contDiff_snd)).add
    (((A.inputTranslation_contDiff hc hr i).comp contDiff_fst).smul
      ((A.referenceRadii.collarTranslationField_contDiff i).comp contDiff_snd))

include hc hr in
theorem planeTransport_contDiff : ContDiff ℝ ∞ (fun x : P × ℂ ↦ A.planeTransport x.1 x.2) :=
  (((A.collarScale_contDiff hr 0).comp contDiff_fst).smul
    (contDiff_snd.add (A.planeCorrection_contDiff hc hr))).add
    (ofRealCLM.contDiff.comp ((A.outputIntercept_contDiff hc hr).comp contDiff_fst))

include hc hr in
theorem planeTransportInverse_contDiffAt [CompleteSpace P] {p : P} (hp : p ∈ A.transportParameters)
    (w : ℂ) : ContDiffAt ℝ ∞ (fun x : P × ℂ ↦ A.planeTransportInverse x.1 x.2) (p,w) := by
  let f : P × ℂ → P × ℂ := fun x ↦ (x.1,
    (A.collarScale x.1 0)⁻¹ • (x.2 - (A.outputIntercept x.1 : ℂ)))
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk
    ((((A.collarScale_contDiff hr 0).comp contDiff_fst).inv
        (fun x ↦ (A.collarScale_pos x.1 0).ne')).smul
      (contDiff_snd.sub (ofRealCLM.contDiff.comp
        ((A.outputIntercept_contDiff hc hr).comp contDiff_fst))))
  have hg := smallCorrectionInverse_contDiffAt A.planeCorrection (A.planeCorrection_contDiff hc hr)
    (A.transportParameters_isOpen hc hr) (fun _ hx ↦ A.planeCorrection_lipschitz hx) hp (f (p,w)).2
  exact hg.comp (p,w) hf.contDiffAt

end Smooth
end JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds
