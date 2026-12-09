module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceTransverse
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Matrix.Normed

/-! The entire actual product-structure boundary family depends
continuously on its evaluation point and smoothly on its phase. -/

public noncomputable section

open Complex Function Manifold Matrix Metric Projectivization Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

open TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

theorem basedBoundary_axialBase (i : Fin 3) (w : Circle) :
    basedBoundary i axialBasePoint w = axialBoundary i w := by
  apply trineHomeomorphSO3.injective
  rw [basedBoundary_frame, axialBasePoint, Homeomorph.apply_symm_apply, one_mul]

private theorem continuous_axialBoundary (i : Fin 3) : Continuous (axialBoundary i) := by
  have hclosed : MapsTo (fun w : Circle ↦ (w : ℂ)) univ closedDisc :=
    fun w _ ↦ mem_closedBall_zero_iff.2 w.norm_coe.le
  have h : Continuous (fun w : Circle ↦ (axialDisc i).map.val (w : ℂ)) :=
    continuousOn_univ.mp
      ((axialDisc i).map.val.smooth.continuousOn.comp continuous_subtype_val.continuousOn hclosed)
  apply continuous_induced_rng.2
  rw [show (Subtype.val ∘ axialBoundary i) = (fun w : Circle ↦ (axialDisc i).map.val (w : ℂ)) from
    funext fun w ↦ congrArg Subtype.val (axialBoundary_eval i w)]
  exact h

/-- The second evaluation of the actual based discs is jointly continuous
on the full compact phase circle, including the phase of mark collision. -/
theorem continuous_basedBoundary (i : Fin 3) :
    Continuous (fun q : TrineLevel × Circle ↦ basedBoundary i q.1 q.2) := by
  have hc := trineHomeomorphSO3.symm.continuous.comp
    ((trineHomeomorphSO3.continuous.comp continuous_fst).mul
      ((trineHomeomorphSO3.continuous.comp (continuous_axialBoundary i)).comp continuous_snd))
  convert hc using 1
  funext q
  apply trineHomeomorphSO3.injective
  rw [basedBoundary_frame, Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl

private theorem axialFrame_exp_entry_contDiff (i a b : Fin 3) :
    ContDiff ℝ ∞ (fun s : ℝ ↦
      (trineHomeomorphSO3 (axialBoundary i (Circle.exp s)) : Matrix (Fin 3) (Fin 3) ℝ) a b) := by
  simp only [axialBoundary_frame, referenceBoundary_frame, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp <;> fun_prop

private theorem basedFrame_entry_contMDiff (i a b : Fin 3) :
    ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : TrineLevel × ℝ ↦
      (trineHomeomorphSO3 (basedBoundary i q.1 (Circle.exp q.2)) : Matrix (Fin 3) (Fin 3) ℝ) a b) := by
  have hQ (k : Fin 3) : ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : TrineLevel × ℝ ↦
      (trineHomeomorphSO3 q.1 : Matrix (Fin 3) (Fin 3) ℝ) a k) :=
    ((contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 contMDiff_trineRotationMatrix a) k).comp
      contMDiff_fst)
  have hs : ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : TrineLevel × ℝ ↦ q.2) :=
    contMDiff_snd
  have hA (k : Fin 3) := (axialFrame_exp_entry_contDiff i k b).contMDiff.comp hs
  simp only [basedBoundary_frame]
  change ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : TrineLevel × ℝ ↦
    ((trineHomeomorphSO3 q.1 : Matrix (Fin 3) (Fin 3) ℝ) *
      (trineHomeomorphSO3 (axialBoundary i (Circle.exp q.2)) : Matrix (Fin 3) (Fin 3) ℝ)) a b)
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hQ 0).mul (hA 0)).add ((hQ 1).mul (hA 1))).add ((hQ 2).mul (hA 2))

/-- The actual family in phase coordinates is smooth jointly in the
first evaluation point and boundary angle. -/
theorem contMDiff_basedBoundary_exp (i : Fin 3) :
    ContMDiff ((Iₜ).prod 𝓘(ℝ)) Iₜ ∞
      (fun q : TrineLevel × ℝ ↦ basedBoundary i q.1 (Circle.exp q.2)) := by
  let u := fun q : TrineLevel × ℝ ↦ basedBoundary i q.1 (Circle.exp q.2)
  let R := fun q : TrineLevel × ℝ ↦ (trineHomeomorphSO3 (u q) : Matrix (Fin 3) (Fin 3) ℝ)
  have hr : ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ R :=
    contMDiff_pi_module_iff.2 fun a ↦ contMDiff_pi_module_iff.2 fun b ↦ basedFrame_entry_contMDiff i a b
  have hR := contDiff_quaternionProjectorOfRotation.contMDiff.comp hr
  have hview : ContMDiff ((Iₜ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 4 × Fin 4 → ℝ) ∞
      (fun q : TrineLevel × ℝ ↦ fun a : Fin 4 × Fin 4 ↦ quaternionProjectorOfRotation (R q) a.1 a.2) :=
    contMDiff_pi_module_iff.2 fun a ↦ contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 hR a.1) a.2
  have hp : ContMDiff ((Iₜ).prod 𝓘(ℝ)) Iₜ ∞ (projectiveTrineHomeomorph.symm ∘ u) := by
    apply (Projectivization.isSmoothEmbedding_projector (n := 3) (r := ∞) (by simp)).contMDiff_iff_comp.2
    convert hview using 1
    funext q a
    exact (congrFun₂ (quaternionProjectorOfRotation_trine (u q)) a.1 a.2).symm
  exact (projectiveTrineDiffeomorph.contMDiff.comp hp).congr fun q ↦
    (projectiveTrineHomeomorph.apply_symm_apply (u q)).symm

end JainFirst.PaperFaithful.Pearl2.Incidence
