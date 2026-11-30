module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge

/-!
# The colliding unary charts on the full Riemann sphere

The physical closed-disc gauge extends as a literal Möbius involution.
The change of coordinates collapses on every compact subset off the node,
including neighbourhoods containing the point at infinity.
-/

public noncomputable section

open Filter Function Matrix Metric Set TauCeti
open JainFirst.Floer
open scoped Classical ContDiff Manifold MatrixGroups Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev r (n : ℕ) : ℂ := collisionRadius n

private def aMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![-1, r n; -(r n), 1]
private def hMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 1]
private def bMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![r n - 1, 1; 1 - r n, r n]

private theorem radius_square_sub_one_ne (n : ℕ) : r n ^ 2 - 1 ≠ 0 := by
  have h : r n ^ 2 - 1 = (r n - 1) * (r n + 1) := by ring
  rw [h]
  exact mul_ne_zero (sub_ne_zero.mpr (radius_ne_eq n))
    (fun hr ↦ radius_ne_neg_one n (by linear_combination hr))

private def aGL (n : ℕ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (aMat n) (by
    convert radius_square_sub_one_ne n using 1
    simp [aMat, Matrix.det_fin_two]
    ring)

private def bGL (n : ℕ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (bMat n) (by
    convert radius_square_sub_one_ne n using 1
    simp [bMat, Matrix.det_fin_two]
    ring)

private def hGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero hMat (by norm_num [hMat, Matrix.det_fin_two])

private theorem bGL_mul_hGL (n : ℕ) : bGL n * hGL = aGL n := by
  apply Units.ext
  change bMat n * hMat = aMat n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bMat, hMat, aMat, Matrix.mul_apply, Fin.sum_univ_two]

private def squareScalar (n : ℕ) : ℂˣ :=
  Units.mk0 (1 - r n ^ 2) (by rw [← neg_sub]; exact neg_ne_zero.mpr (radius_square_sub_one_ne n))

private theorem aGL_mul_self (n : ℕ) :
    aGL n * aGL n = GeneralLinearGroup.scalar (Fin 2) (squareScalar n) := by
  apply Units.ext
  change aMat n * aMat n = Matrix.scalar (Fin 2) (1 - r n ^ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aMat, Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, pow_two] <;> ring

/-- The genuine sphere reparametrization of the colliding source. -/
def collisionSphereGauge (n : ℕ) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (aGL n)

theorem collisionSphereGauge_inv (n : ℕ) (w : OnePoint ℂ) :
    (collisionSphereGauge n).symm w = collisionSphereGauge n w := by
  have h : collisionSphereGauge n (collisionSphereGauge n w) = w := by
    simp only [collisionSphereGauge, Diffeomorph.constSmul_apply]
    rw [← mul_smul, aGL_mul_self, scalar_smul_onePoint_eq_self]
  exact (collisionSphereGauge n).injective
    (((collisionSphereGauge n).apply_symm_apply w).trans h.symm)

/-- The sphere chart agrees on the physical source with the actual disc chart. -/
theorem collisionSphereGauge_disc (n : ℕ) {z : ℂ} (hz : z ∈ closedDisc) :
    collisionSphereGauge n (z : OnePoint ℂ) = ((collisionGauge n).toFun z : OnePoint ℂ) := by
  have hden := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (radius_norm n)
  rw [Complex.conj_ofReal] at hden
  have hne : (aGL n) 1 0 * z + (aGL n) 1 1 ≠ 0 := by
    change -(r n) * z + 1 ≠ 0
    rwa [neg_mul, neg_add_eq_sub]
  rw [collisionSphereGauge, Diffeomorph.constSmul_apply]
  rw [OnePoint.smul_some_eq_ite, ite_eq_right hne, collisionGauge_apply]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  change ((-1) * z + r n) / (-(r n) * z + 1) = (r n - z) / (1 - r n * z)
  congr 1 <;> ring

theorem collisionSphereGauge_image_disc (n : ℕ) :
    (collisionSphereGauge n) '' (((↑) : ℂ → OnePoint ℂ) '' closedDisc) =
      (((↑) : ℂ → OnePoint ℂ) '' closedDisc) := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(collisionGauge n).toFun z, (collisionGauge n).mapsTo_closed hz,
      (collisionSphereGauge_disc n hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    let w := (collisionGauge n).invFun z
    have hw := (collisionGauge n).mapsTo_closed_inv hz
    exact ⟨(w : OnePoint ℂ), ⟨w, hw, rfl⟩,
      (collisionSphereGauge_disc n hw).trans
        (congrArg ((↑) : ℂ → OnePoint ℂ) ((collisionGauge n).inverse.2 hz))⟩

private def chart : SphereAutomorphism := Diffeomorph.constSmul 𝓘(ℂ) ∞ hGL

private theorem chart_one : chart ((1 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  rw [chart, Diffeomorph.constSmul_apply]
  rw [OnePoint.smul_some_eq_ite]
  change (if (-1 : ℂ) * 1 + 1 = 0 then OnePoint.infty else _) = OnePoint.infty
  norm_num

private def coord (w : OnePoint ℂ) : ℂ := (chart w).elim 0 id

private theorem coord_coe {w : OnePoint ℂ} (hw : w ≠ ((1 : ℂ) : OnePoint ℂ)) :
    (coord w : OnePoint ℂ) = chart w := by
  have hne : chart w ≠ OnePoint.infty := fun h ↦ hw (chart.injective (h.trans chart_one.symm))
  unfold coord
  cases h : chart w using OnePoint.rec
  · exact (hne h).elim
  · rfl

private theorem continuousAt_affine {w : OnePoint ℂ} (hw : w ≠ ((1 : ℂ) : OnePoint ℂ)) :
    ContinuousAt coord w := by
  have hc (z : ℂ) : ContinuousAt (fun a : OnePoint ℂ ↦ a.elim 0 id) (z : OnePoint ℂ) := by
    rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
    exact tendsto_id
  have h := hc (coord w)
  rw [coord_coe hw] at h
  exact ContinuousAt.comp (f := chart) (x := w) h chart.continuous.continuousAt

private def denom (q : ℝ × ℂ) : ℂ := (1 - (q.1 : ℂ)) * q.2 + (q.1 : ℂ)
private def chartFormula (q : ℝ × ℂ) : ℂ := (((q.1 : ℂ) - 1) * q.2 + 1) / denom q

private theorem chartFormula_one (z : ℂ) : chartFormula (1, z) = 1 := by
  simp [chartFormula, denom]

private theorem continuousAt_chartFormula_one (z : ℂ) : ContinuousAt chartFormula (1, z) := by
  have hc : denom (1, z) ≠ 0 := by simp [denom]
  unfold chartFormula denom at *
  fun_prop

private theorem sphere_eq_chartFormula (n : ℕ) {w : OnePoint ℂ}
    (hw : w ≠ ((1 : ℂ) : OnePoint ℂ)) (hden : denom (collisionRadius n, coord w) ≠ 0) :
    collisionSphereGauge n w = (chartFormula (collisionRadius n, coord w) : OnePoint ℂ) := by
  rw [collisionSphereGauge, Diffeomorph.constSmul_apply]
  rw [← bGL_mul_hGL, mul_smul]
  rw [← Diffeomorph.constSmul_apply (I := 𝓘(ℂ)) (n := ∞) hGL w, ← chart]
  rw [← coord_coe hw, OnePoint.smul_some_eq_ite]
  have hc : bGL n 1 0 * coord w + bGL n 1 1 ≠ 0 := hden
  rw [ite_eq_right hc]
  rfl

/-- The actual sphere change of coordinates collapses in every compact set off
the node, including compact sets through infinity. -/
theorem collisionSphereGauge_collapses (S : Set (OnePoint ℂ)) (hS : IsCompact S)
    (havoid : ∀ z ∈ S, z ≠ ((1 : ℂ) : OnePoint ℂ))
    (U : Set (OnePoint ℂ)) (hU : U ∈ 𝓝 ((1 : ℂ) : OnePoint ℂ)) :
    ∀ᶠ n in atTop, MapsTo (collisionSphereGauge n) S U := by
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
  have he := radius_tendsto.eventually (hC.eventually_forall_of_forall_eventually
    (P := fun a z ↦ denom (a,z) ≠ 0 ∧ (chartFormula (a,z) : OnePoint ℂ) ∈ U)
    (fun z _ ↦ hLoc z))
  filter_upwards [he] with n hn w hw
  obtain ⟨hd, hm⟩ := hn (coord w) (mem_image_of_mem _ hw)
  rw [sphere_eq_chartFormula n (havoid w hw) hd]
  exact hm

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
