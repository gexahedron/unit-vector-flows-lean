module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourLinePhase
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import all Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-! The physical sphere maps of holomorphic homogeneous lifts and their contact determinants. -/

public noncomputable section

open Complex Filter Function Matrix Set TauCeti
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- Only nonzero homogeneous vectors are used on physical sources. -/
def sphereOfHomogeneous (v : Fin 2 → ℂ) : OnePoint ℂ :=
  if h : v ≠ 0 then (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v h)
  else OnePoint.infty

theorem sphereOfHomogeneous_of_ne {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    sphereOfHomogeneous v = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v hv) :=
  dite_eq_left hv

def trineWedge (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

theorem trineWedge_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    trineWedge (M *ᵥ u) (M *ᵥ v) = M.det * trineWedge u v := by
  simp [trineWedge, Matrix.det_fin_two]
  ring

theorem trineWedge_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    trineWedge (c • u) v = c * trineWedge u v := by
  simp [trineWedge, smul_eq_mul]
  ring

theorem trineWedge_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    trineWedge u (c • v) = c * trineWedge u v := by
  simp [trineWedge, smul_eq_mul]
  ring

@[simp] theorem trineWedge_self (u : Fin 2 → ℂ) : trineWedge u u = 0 := by
  simp [trineWedge, mul_comm]

theorem sphereOfHomogeneous_eq_iff {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    sphereOfHomogeneous u = sphereOfHomogeneous v ↔ trineWedge u v = 0 := by
  rw [sphereOfHomogeneous_of_ne hu, sphereOfHomogeneous_of_ne hv,
    (OnePoint.equivProjectivization ℂ).symm.injective.eq_iff, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, rfl⟩
    rw [trineWedge_smul_left, trineWedge_self, mul_zero]
  · intro h
    have hw : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.1 h
    by_cases he : v 0 = 0
    · have hn : v 1 ≠ 0 := by
        intro ht
        apply hv
        funext i
        fin_cases i
        · exact he
        · exact ht
      have hu0 : u 0 = 0 := by
        rw [he, mul_zero] at hw
        exact (mul_eq_zero.1 hw).resolve_right hn
      refine ⟨u 1 / v 1, ?_⟩
      funext i
      fin_cases i
      · simp [he, hu0]
      · exact div_mul_cancel₀ _ hn
    · refine ⟨u 0 / v 0, ?_⟩
      funext i
      fin_cases i
      · exact div_mul_cancel₀ _ he
      · change u 0 / v 0 * v 1 = u 1
        rw [div_mul_eq_mul_div, div_eq_iff he, hw]

theorem sphereOfHomogeneous_smul {u : Fin 2 → ℂ} (hu : u ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    sphereOfHomogeneous (c • u) = sphereOfHomogeneous u := by
  rw [sphereOfHomogeneous_eq_iff (smul_ne_zero hc hu) hu, trineWedge_smul_left,
    trineWedge_self, mul_zero]

theorem generalLinear_mulVec_ne_zero (G : GL (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    G.val *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have he := congrArg (fun p ↦ (G⁻¹ : GL (Fin 2) ℂ).val *ᵥ p) h
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at he

theorem sphereOfHomogeneous_mulVec (G : GL (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    sphereOfHomogeneous (G.val *ᵥ v) = G • sphereOfHomogeneous v := by
  rw [sphereOfHomogeneous_of_ne (generalLinear_mulVec_ne_zero G hv), sphereOfHomogeneous_of_ne hv]
  apply (OnePoint.equivProjectivization ℂ).injective
  rw [OnePoint.equivProjectivization_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Projectivization.smul_mk]
  rfl

/-- Analytic coordinates give a genuine sphere-valued holomorphic map at every
point where the homogeneous lift is nonzero. -/
theorem contMDiffAt_sphereOfHomogeneous {a : ℂ → Fin 2 → ℂ} {z : ℂ}
    (ha : ∀ i, AnalyticAt ℂ (fun w ↦ a w i) z) (hn : a z ≠ 0) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w ↦ sphereOfHomogeneous (a w)) z := by
  let f (w : ℂ) := OnePoint.equivProjectivization ℂ (sphereOfHomogeneous (a w))
  have hA : ContDiffAt ℂ ω a z := contDiffAt_pi.2 fun i ↦ (ha i).contDiffAt
  have hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω f z := by
    apply Projectivization.contMDiffAt_of_eventually_eq_mk hA.contMDiffAt
    filter_upwards [hA.continuousAt.eventually_ne hn] with w hw
    exact ⟨hw, by simp only [f, sphereOfHomogeneous_of_ne hw, Equiv.apply_symm_apply]⟩
  have h := OnePoint.contMDiff_equivProjectivization_symm.contMDiffAt.comp z hf
  simpa only [Function.comp_def, f, Equiv.symm_apply_apply] using h

end JainFirst
