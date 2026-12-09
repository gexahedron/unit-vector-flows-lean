module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionPhaseGauges
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSphereGauge
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionPhaseGauges
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSphereGauge

/-!
# Sphere collapse for arbitrary phase radii

The same physical disc involution acts on the whole Riemann sphere.
In the affine chart with the nodal point at infinity, the fractional
linear formula extends jointly to radius one and collapses to the node.
-/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev radiusC (r : GhostRadius) : ℂ := (r.val : ℂ)

private theorem radiusC_square_sub_one_ne (r : GhostRadius) : radiusC r ^ 2 - 1 ≠ 0 := by
  have h₁ : radiusC r ≠ 1 := by
    intro h
    have hr : r.val = 1 := congrArg Complex.re h
    exact r.property.2.ne hr
  have h₂ : radiusC r ≠ -1 := by
    intro h
    have hr : r.val = -1 := congrArg Complex.re h
    linarith [r.property.1]
  rw [show radiusC r ^ 2 - 1 = (radiusC r - 1) * (radiusC r + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (fun h ↦ h₂ (by linear_combination h))

private def radiusMatrix (r : GhostRadius) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1, radiusC r; -(radiusC r), 1]

private def radiusChartMatrix (r : GhostRadius) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![radiusC r - 1, 1; 1 - radiusC r, radiusC r]

private def radiusGL (r : GhostRadius) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (radiusMatrix r) (by
    convert radiusC_square_sub_one_ne r using 1
    simp [radiusMatrix, Matrix.det_fin_two]
    ring)

private def radiusChartGL (r : GhostRadius) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (radiusChartMatrix r) (by
    convert radiusC_square_sub_one_ne r using 1
    simp [radiusChartMatrix, Matrix.det_fin_two]
    ring)

private theorem radiusChartGL_mul_hGL (r : GhostRadius) : radiusChartGL r * hGL = radiusGL r := by
  apply Units.ext
  change radiusChartMatrix r * hMat = radiusMatrix r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radiusChartMatrix, hMat, radiusMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def radiusSquareScalar (r : GhostRadius) : ℂˣ :=
  Units.mk0 (1 - radiusC r ^ 2) (by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (radiusC_square_sub_one_ne r))

private theorem radiusGL_mul_self (r : GhostRadius) :
    radiusGL r * radiusGL r = GeneralLinearGroup.scalar (Fin 2) (radiusSquareScalar r) := by
  apply Units.ext
  change radiusMatrix r * radiusMatrix r = Matrix.scalar (Fin 2) (1 - radiusC r ^ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radiusMatrix, Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, pow_two] <;> ring

/-- The whole-sphere realization of the physical disc gauge. -/
def ghostRadiusSphereGauge (r : GhostRadius) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (radiusGL r)

theorem ghostRadiusSphereGauge_inv (r : GhostRadius) (w : OnePoint ℂ) :
    (ghostRadiusSphereGauge r).symm w = ghostRadiusSphereGauge r w := by
  have h : ghostRadiusSphereGauge r (ghostRadiusSphereGauge r w) = w := by
    simp only [ghostRadiusSphereGauge, Diffeomorph.constSmul_apply]
    rw [← mul_smul, radiusGL_mul_self, scalar_smul_onePoint_eq_self]
  exact (ghostRadiusSphereGauge r).injective
    (((ghostRadiusSphereGauge r).apply_symm_apply w).trans h.symm)

theorem ghostRadiusSphereGauge_disc (r : GhostRadius) {z : ℂ} (hz : z ∈ closedDisc) :
    ghostRadiusSphereGauge r (z : OnePoint ℂ) = ((ghostRadiusGauge r).toFun z : OnePoint ℂ) := by
  have hden := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (ghostRadius_norm r)
  rw [Complex.conj_ofReal] at hden
  have hne : (radiusGL r) 1 0 * z + (radiusGL r) 1 1 ≠ 0 := by
    change -(radiusC r) * z + 1 ≠ 0
    rwa [neg_mul, neg_add_eq_sub]
  rw [ghostRadiusSphereGauge, Diffeomorph.constSmul_apply]
  rw [OnePoint.smul_some_eq_ite, ite_eq_right hne, ghostRadiusGauge_apply]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  change ((-1) * z + radiusC r) / (-(radiusC r) * z + 1) =
    (radiusC r - z) / (1 - radiusC r * z)
  congr 1 <;> ring

theorem ghostRadiusSphereGauge_image_disc (r : GhostRadius) :
    (ghostRadiusSphereGauge r) '' (((↑) : ℂ → OnePoint ℂ) '' closedDisc) =
      (((↑) : ℂ → OnePoint ℂ) '' closedDisc) := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(ghostRadiusGauge r).toFun z, (ghostRadiusGauge r).mapsTo_closed hz,
      (ghostRadiusSphereGauge_disc r hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    let w := (ghostRadiusGauge r).invFun z
    have hw := (ghostRadiusGauge r).mapsTo_closed_inv hz
    exact ⟨(w : OnePoint ℂ), ⟨w, hw, rfl⟩,
      (ghostRadiusSphereGauge_disc r hw).trans
        (congrArg ((↑) : ℂ → OnePoint ℂ) ((ghostRadiusGauge r).inverse.2 hz))⟩

private theorem radiusSphere_eq_chartFormula (r : GhostRadius) {w : OnePoint ℂ}
    (hw : w ≠ ((1 : ℂ) : OnePoint ℂ)) (hden : denom (r.val, coord w) ≠ 0) :
    ghostRadiusSphereGauge r w = (chartFormula (r.val, coord w) : OnePoint ℂ) := by
  rw [ghostRadiusSphereGauge, Diffeomorph.constSmul_apply]
  rw [← radiusChartGL_mul_hGL, mul_smul]
  rw [← Diffeomorph.constSmul_apply (I := 𝓘(ℂ)) (n := ∞) hGL w, ← chart]
  rw [← coord_coe hw, OnePoint.smul_some_eq_ite]
  have hc : radiusChartGL r 1 0 * coord w + radiusChartGL r 1 1 ≠ 0 := hden
  rw [ite_eq_right hc]
  rfl

/-- The whole-sphere annular transition collapses for every sequence of
physical radii tending to one, uniformly in compacta off the node. -/
theorem ghostRadiusSphereGauge_collapses (r : ℕ → GhostRadius)
    (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1))
    (S : Set (OnePoint ℂ)) (hS : IsCompact S)
    (havoid : ∀ z ∈ S, z ≠ ((1 : ℂ) : OnePoint ℂ))
    (U : Set (OnePoint ℂ)) (hU : U ∈ 𝓝 ((1 : ℂ) : OnePoint ℂ)) :
    ∀ᶠ n in atTop, MapsTo (ghostRadiusSphereGauge (r n)) S U := by
  have hC : IsCompact (coord '' S) := hS.image_of_continuousOn
    (fun z hz ↦ (continuousAt_affine (havoid z hz)).continuousWithinAt)
  have hOpen : IsOpen {q : ℝ × ℂ | denom q ≠ 0} :=
    isOpen_compl_singleton.preimage (by unfold denom; fun_prop)
  have hLoc (z : ℂ) : ∀ᶠ q : ℝ × ℂ in 𝓝 (1,z),
      denom q ≠ 0 ∧ (chartFormula q : OnePoint ℂ) ∈ U := by
    have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 (1,z), denom q ≠ 0 :=
      hOpen.mem_nhds (show denom (1,z) ≠ 0 from by simp [denom])
    have h2 := (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (continuousAt_chartFormula_one z).tendsto).eventually
      (show U ∈ 𝓝 (chartFormula (1,z) : OnePoint ℂ) from (chartFormula_one z).symm ▸ hU)
    exact h1.and h2
  have he := hr.eventually (hC.eventually_forall_of_forall_eventually
    (P := fun a z ↦ denom (a,z) ≠ 0 ∧ (chartFormula (a,z) : OnePoint ℂ) ∈ U)
    (fun z _ ↦ hLoc z))
  filter_upwards [he] with n hn w hw
  obtain ⟨hd, hm⟩ := hn (coord w) (mem_image_of_mem _ hw)
  rw [radiusSphere_eq_chartFormula (r n) (havoid w hw) hd]
  exact hm

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
