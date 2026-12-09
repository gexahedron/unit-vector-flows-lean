module

public import JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility

/-!
# Compact central frames for the original spliced source

A smooth invertible central frame transports a fixed projection to the
literal inverse-image plane. Compactness supplies continuity of its
value and longitudinal derivative in the supremum norm. No uniform
higher-derivative tail estimate is required.
-/

public noncomputable section

open Function Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection

open TauCeti JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Pt" => ℝ × ℝ

/-- A fixed finite-dimensional plane admits a bounded projection in its
given norm. -/
theorem exists_fixedProjection [FiniteDimensional ℝ V] (P : Submodule ℝ V) :
    ∃ p : Endo, (∀ v, p v ∈ P) ∧ (∀ v ∈ P, p v = v) := by
  obtain ⟨Q,hQ⟩ := exists_isCompl P
  refine ⟨(P.projection Q hQ).toContinuousLinearMap,?_,?_⟩
  · intro v
    exact Submodule.projection_apply_mem hQ v
  · intro v hv
    exact Submodule.projection_apply_of_mem_left hQ hv

/-- Pull back a fixed bounded projection through the actual frame. -/
@[expose] def conjugate (p J : Endo) : Endo := J.inverse * p * J

theorem conjugate_projection (P : Submodule ℝ V) (p J : Endo)
    (hp : ∀ v, p v ∈ P) (hfix : ∀ v ∈ P, p v = v)
    (hJ : J.IsInvertible) :
    (∀ v, conjugate p J v ∈ P.comap J.toLinearMap) ∧
      (∀ v ∈ P.comap J.toLinearMap, conjugate p J v = v) := by
  constructor
  · intro v
    change J (J.inverse (p (J v))) ∈ P
    rw [clm_apply_inverse_apply_of_isInvertible hJ]
    exact hp (J v)
  · intro v hv
    change J.inverse (p (J v)) = v
    rw [hfix (J v) hv,clm_inverse_apply_apply_of_isInvertible hJ]

theorem contDiffOn_conjugate {O : Set Pt} (p : Endo) (J : Pt → Endo)
    [CompleteSpace V]
    (hJ : ContDiffOn ℝ ∞ J O) (hInv : ∀ z ∈ O, (J z).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z ↦ conjugate p (J z)) O :=
  ((hJ.clm_inverse hInv).mul contDiffOn_const).mul hJ

/-- A jointly smooth finite central field gives continuous compact
value and first-derivative profiles. After the fixed smooth retraction,
the same profiles describe the true full-line derivative. -/
theorem exists_centralProfiles (U : Set ℝ) (O : Set Pt) (hO : IsOpen O)
    (H : Pt → Endo) (hH : ContDiffOn ℝ ∞ H O)
    (hU : U ×ˢ Icc (-3 : ℝ) 3 ⊆ O) :
    ∃ c dc : U → C(Window,Endo), Continuous c ∧ Continuous dc ∧
      (∀ (a : U) (s : Window), c a s = H (a,s)) ∧
      (∀ a : U, ContDiff ℝ ∞ (extend (c a))) ∧
      ∀ (a : U) s, HasDerivAt (extend (c a))
        (retractDeriv s • extend (dc a) s) s := by
  have hHd : ContDiffOn ℝ ∞ (fderiv ℝ H) O := hH.fderiv_of_isOpen hO (by simp)
  have hC : Continuous (fun p : U × Window ↦ H ((p.1 : ℝ),(p.2 : ℝ))) :=
    hH.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p ↦ hU ⟨p.1.property,p.2.property⟩)
  have hD : Continuous (fun p : U × Window ↦
      fderiv ℝ H ((p.1 : ℝ),(p.2 : ℝ)) (0,1)) :=
    (hHd.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p ↦ hU ⟨p.1.property,p.2.property⟩)).clm_apply continuous_const
  let c (a : U) : C(Window,Endo) :=
    ⟨fun s ↦ H (a,s),hC.comp (continuous_const.prodMk continuous_id)⟩
  let dc (a : U) : C(Window,Endo) :=
    ⟨fun s ↦ fderiv ℝ H (a,s) (0,1),hD.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c,dc,ContinuousMap.continuous_of_continuous_uncurry c hC,
    ContinuousMap.continuous_of_continuous_uncurry dc hD,fun _ _ ↦ rfl,?_,?_⟩
  · intro a
    have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((a : ℝ),retract s)) :=
      contDiff_const.prodMk contDiff_retract
    have h := hH.comp hmap.contDiffOn
      (show MapsTo (fun s : ℝ ↦ ((a : ℝ),retract s)) univ O from
        fun s _ ↦ hU ⟨a.property,retract_mem s⟩)
    exact contDiffOn_univ.mp h
  · intro a s
    have hmem : ((a : ℝ),retract s) ∈ O := hU ⟨a.property,retract_mem s⟩
    have hdiff := ((hH _ hmem).contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
    have hret := (contDiff_retract.differentiable (by simp) s).hasDerivAt
    have h := hdiff.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (a : ℝ)).prodMk hret)
    have he : fderiv ℝ H ((a : ℝ),retract s) (0,deriv retract s) =
        deriv retract s • fderiv ℝ H ((a : ℝ),retract s) (0,1) := by
      rw [← map_smul]
      simp only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero]
    exact he ▸ h

end JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
