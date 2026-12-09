module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
public import JainFirst.Analysis.SpatialChartMixedDifferential
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The strip's ambient linear Hamiltonian field and inverse-flow derivative

The differential of the genuine inverse time map solves the opposite
variational equation at the actual fixed chord, expressed in the native
preferred tangent space.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "I_F" => 𝓘(ℝ, Fibre)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)
local notation "hω" => (SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm)

/-- Actual fixed-time Hamiltonian first derivative in the preferred
coordinates of the resting chord. The chart differential at this point
is the identity in the declared tangent model. -/
def trineSpatialChordHessian (D : StripData trineProductForm) (t : ℝ) (a : TrineProduct) :
    Fibre →L[ℝ] Fibre :=
  fderiv ℝ (VectorField.mpullbackWithin I_F I₃ (extChartAt I₃ a).symm
    (chordVectorField D t) (range I₃)) (extChartAt I₃ a a)

/-- At a common rest point, the true inverse-Hamiltonian-flow frame evolves by
the negative of the native linearized field on the input side. -/
theorem trineSpatial_chordFlow_inverse_deriv
    (D : StripData trineProductForm) (a : TrineProduct)
    (hRest : ∀ t, chordVectorField D t a = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (mfderiv I₃ I₃ (chordFlow D s 0) a : Fibre →L[ℝ] Fibre))
      (-((mfderiv I₃ I₃ (chordFlow D t 0) a).comp (trineSpatialChordHessian D t a))) t := by
  let A (s : ℝ) : Fibre →L[ℝ] Fibre := mfderiv I₃ I₃ (chordFlow D 0 s) a
  let B (s : ℝ) : Fibre →L[ℝ] Fibre := mfderiv I₃ I₃ (chordFlow D s 0) a
  let L := trineSpatialChordHessian D t a
  have hFix (r s : ℝ) : chordFlow D r s a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest r s
  have hDex (r s : ℝ) (x : TrineProduct) : MDifferentiableAt I₃ I₃ (chordFlow D r s) x := by
    have hArg : ContMDiff I₃ ((𝓘(ℝ).prod 𝓘(ℝ)).prod I₃) ∞
        (fun a : TrineProduct ↦ ((r,s), a)) := contMDiff_const.prodMk contMDiff_id
    exact ((chordFlow_contMDiff D hω).comp hArg).mdifferentiableAt (by simp)
  have hComp (r s : ℝ) :
      (mfderiv I₃ I₃ (chordFlow D s r) a : Fibre →L[ℝ] Fibre).comp
        (mfderiv I₃ I₃ (chordFlow D r s) a) = ContinuousLinearMap.id ℝ Fibre := by
    have he : chordFlow D s r ∘ chordFlow D r s = id := by
      funext a
      exact (chordFlow_trans D hω r s r a).trans (chordFlow_self D r a)
    have H := (hDex s r (chordFlow D r s a)).hasMFDerivAt.comp a (hDex r s a).hasMFDerivAt
    have h := H.mfderiv
    rw [he, mfderiv_id, hFix r s] at h
    exact h.symm
  have hAB (s : ℝ) : (A s).comp (B s) = ContinuousLinearMap.id ℝ Fibre := hComp s 0
  have hBA (s : ℝ) : (B s).comp (A s) = ContinuousLinearMap.id ℝ Fibre := hComp 0 s
  have hI : (A t).IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse (hAB t) (hBA t)
  have hEq : (fun s ↦ (A s).inverse) = B := funext fun s ↦ ContinuousLinearMap.inverse_eq (hAB s) (hBA s)
  have hA : HasDerivAt A (L.comp (A t)) t :=
    hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest 0 t
  have hB := hA.clm_inverse_of_completeSpace hI
  rw [hEq, congrFun hEq t, ContinuousLinearMap.comp_assoc, hAB t, ContinuousLinearMap.comp_id] at hB
  exact hB

/-- The actual inverse differential expressed in the fixed native model. -/
def trineSpatialInverseFlowDifferential (D : StripData trineProductForm)
    (a : TrineProduct) (t : ℝ) : Fibre →L[ℝ] Fibre :=
  (tangentSpaceCastModel I₃ (chordFlow D t 0 a)).toContinuousLinearMap.comp
    ((mfderiv I₃ I₃ (chordFlow D t 0) a).comp (tangentSpaceCastModel I₃ a).symm.toContinuousLinearMap)

/-- The actual inverse flow at the rest point is a smooth operator family.
Chart conjugation is used only around each finite time, and the same
operator is read in the literal preferred tangent model everywhere. -/
theorem contDiff_trineSpatial_chordFlow_inverse
    (D : StripData trineProductForm) (a : TrineProduct)
    (hRest : ∀ t, chordVectorField D t a = 0) :
    ContDiff ℝ ∞ (trineSpatialInverseFlowDifferential D a) := by
  let : ChartedSpace Fibre Fibre := chartedSpaceSelf Fibre
  let : ChartedSpace (ℝ × Fibre) (ℝ × Fibre) := chartedSpaceSelf (ℝ × Fibre)
  let ψ := extChartAt I₃ a
  let w := ψ a
  let Φ (z : ℝ × Fibre) := ψ (chordFlow D z.1 0 (ψ.symm z.2))
  have hFixed (t : ℝ) : chordFlow D t 0 a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest t 0
  have hwa : ψ.symm w = a := ψ.left_inv (mem_extChartAt_source a)
  have hFlow : ContMDiff ((𝓘(ℝ)).prod I₃) I₃ ∞
      (fun z : ℝ × TrineProduct ↦ chordFlow D z.1 0 z.2) := by
    have H : ContMDiff ((𝓘(ℝ)).prod I₃) (((𝓘(ℝ)).prod 𝓘(ℝ)).prod I₃) ∞
        (fun z : ℝ × TrineProduct ↦ ((z.1, (0 : ℝ)), z.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (chordFlow_contMDiff D hω).comp H
  have hψ : ContMDiffAt I₃ I_F ∞ ψ a :=
    contMDiffAt_extChartAt (I := I₃) (n := ∞) (x := a)
  have hψi : ContMDiffAt I_F I₃ ∞ ψ.symm w :=
    (contMDiffOn_extChartAt_symm (I := I₃) a w (mem_extChartAt_target a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
  have hΦ (t : ℝ) : ContDiffAt ℝ ∞ Φ (t, w) := by
    have hFst : ContMDiffAt 𝓘(ℝ, ℝ × Fibre) 𝓘(ℝ) ∞ (Prod.fst : ℝ × Fibre → ℝ) (t,w) :=
      contDiffAt_fst.contMDiffAt
    have hSnd : ContMDiffAt 𝓘(ℝ, ℝ × Fibre) I_F ∞ (Prod.snd : ℝ × Fibre → Fibre) (t,w) :=
      contDiffAt_snd.contMDiffAt
    have hArg : ContMDiffAt 𝓘(ℝ, ℝ × Fibre) ((𝓘(ℝ)).prod I₃) ∞
        (fun z : ℝ × Fibre ↦ (z.1, ψ.symm z.2)) (t, w) :=
      hFst.prodMk (hψi.comp (t,w) hSnd)
    have hT := hFlow.contMDiffAt.comp (t,w) hArg
    have hY : chordFlow D t 0 (ψ.symm w) = a := by rw [hwa]; exact hFixed t
    have hψ' : ContMDiffAt I₃ I_F ∞ ψ (chordFlow D t 0 (ψ.symm w)) := hY.symm ▸ hψ
    have hC : ContMDiffAt 𝓘(ℝ, ℝ × Fibre) I_F ∞ Φ (t,w) := hψ'.comp (t,w) hT
    exact hC.contDiffAt
  have hEq (t : ℝ) : chartFibreFDeriv Φ t w = mfderiv I₃ I₃ (chordFlow D t 0) a := by
    have hArg : ContMDiff I₃ ((𝓘(ℝ)).prod I₃) ∞ (fun x : TrineProduct ↦ (t,x)) :=
      contMDiff_const.prodMk contMDiff_id
    have hm : MDifferentiableAt I₃ I₃ (chordFlow D t 0) a :=
      (hFlow.comp hArg).mdifferentiableAt (by simp)
    exact (hm.mfderiv_eq_fderiv_extChartAt_conj (hFixed t)).symm
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have he : trineSpatialInverseFlowDifferential D a =
      fun s ↦ (fderiv ℝ Φ (s,w)).comp (ContinuousLinearMap.inr ℝ ℝ Fibre) := by
    funext s
    rw [← chartFibreFDeriv_eq_comp_inr ((hΦ s).differentiableAt (by simp)), hEq s]
    rfl
  rw [he]
  exact (((hΦ t).fderiv_right (m := ∞) (by simp)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const

end JainFirst.Pairwise.TrineAmbient
