module

public import JainFirst.Pairwise.SphereEndHamiltonianFlows
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all JainFirst.Pairwise.PlaneHandleSmoothing

/-! Explicit integral curves of the two sphere-end Hamiltonians. -/

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "S" => (angleDomain × angleDomain)
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ, Plane) 𝓘(ℝ, Plane))
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The nonpolar lift of height `2h`, reduced angle `x` and fibre angle `θ`. -/
def sphereEndLiftChart (h : heightDomain) (x θ : ℝ) : S :=
  (⟨(θ + (Real.pi + 2 * x), h), h.property⟩,
    ⟨(θ, -(h : ℝ)), (EdgeCircleLift.negHeight h).property⟩)

@[simp] theorem sphereEndLiftChart_zero (h : heightDomain) (θ : ℝ) :
    sphereEndLiftChart h 0 θ = sphereEndAntidiagonalChart h θ := by
  simp [sphereEndLiftChart, sphereEndAntidiagonalChart]

@[simp] theorem edgeReducedAngle_sphereEndLiftChart (h : heightDomain) (x θ : ℝ) :
    edgeReducedAngle (edgeAngleRead (sphereEndLiftChart h x θ)) = x := by
  change (θ + (Real.pi + 2 * x) - θ) / 2 - Real.pi / 2 = x
  ring

private theorem hasMFDerivAt_angleCurve {z : ℝ → angleDomain} {w : Plane} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (z s : Plane)) w t) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Plane) z t ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  have ha : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Plane) ((Subtype.val : angleDomain → Plane) ∘ z)
      t ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    h.hasFDerivAt.hasMFDerivAt
  have hz := Manifold.mdifferentiableAt_subtype_val_comp_iff.mp ha.mdifferentiableAt
  apply hz.hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro s
  exact (Manifold.mfderiv_subtype_val_comp_apply (U := angleDomain) (f := z)
    (I := 𝓘(ℝ, Plane)) (J := 𝓘(ℝ)) s).symm.trans (DFunLike.congr_fun ha.mfderiv s)

private theorem hasMFDerivAt_edgeAngleMap_curve {z : ℝ → S} {v₁ v₂ : Plane} {t : ℝ}
    (h₁ : HasDerivAt (fun s ↦ ((z s).1 : Plane)) v₁ t)
    (h₂ : HasDerivAt (fun s ↦ ((z s).2 : Plane)) v₂ t) :
    HasMFDerivAt 𝓘(ℝ) I₂ (fun s ↦ edgeAngleMap (z s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv IS I₂ edgeAngleMap (z t) (v₁, v₂))) := by
  have hz : HasMFDerivAt 𝓘(ℝ) IS z t ((1 : ℝ →L[ℝ] ℝ).smulRight (v₁, v₂)) :=
    ((hasMFDerivAt_angleCurve h₁).prodMk (hasMFDerivAt_angleCurve h₂)).congr_mfderiv (by
      apply ContinuousLinearMap.ext
      intro s
      rfl)
  have he : MDifferentiableAt IS I₂ edgeAngleMap (z t) :=
    contMDiff_edgeAngleMap.mdifferentiableAt (by simp)
  apply (he.hasMFDerivAt.comp t hz).congr_mfderiv
  exact ContinuousLinearMap.comp_toSpanSingleton _ _

/-- Each nonpolar antidiagonal point follows the advertised opposite rotations. -/
theorem nativeSphereEndRotationFlow_antidiagonal {R : ℝ} (D : SphereEndShearData R)
    (h : heightDomain) (θ t : ℝ) :
    nativeSphereEndRotationFlow D t (edgeAngleMap (sphereEndAntidiagonalChart h θ)) =
      edgeAngleMap (sphereEndLiftChart h (t * D.longitudeGraph (2 * h.val))
        (θ - t * D.longitudeGraph (2 * h.val))) := by
  let x := D.longitudeGraph (2 * h.val)
  let z : ℝ → S := fun s ↦ sphereEndLiftChart h (s * x) (θ - s * x)
  have hz0 : z 0 = sphereEndAntidiagonalChart h θ := by simp [z]
  have hγ : IsMIntegralCurve (fun s ↦ edgeAngleMap (z s))
      (edgeHamiltonianField (nativeSphereEndRotationHamiltonian D)) := by
    intro s
    have hl : HasDerivAt (fun q : ℝ ↦ q * x) x s := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const x
    have h₁ : HasDerivAt (fun q ↦ ((z q).1 : Plane)) (x, 0) s := by
      have ha := (hl.const_add (θ + Real.pi)).prodMk (hasDerivAt_const s h.val)
      convert ha using 1
      funext q
      change (θ - q * x + (Real.pi + 2 * (q * x)), h.val) =
        (θ + Real.pi + q * x, h.val)
      congr 1
      ring
    have h₂ : HasDerivAt (fun q ↦ ((z q).2 : Plane)) (-x, 0) s :=
      (hl.const_sub θ).prodMk (hasDerivAt_const s (-h.val))
    have hh : (z s).1.val.2 - (z s).2.val.2 = 2 * h.val := by
      change h.val - (-h.val) = 2 * h.val
      ring
    rw [edgeHamiltonianField, nativeSphereEndRotationHamiltonian_angular_vectorField, hh]
    exact hasMFDerivAt_edgeAngleMap_curve h₁ h₂
  have hf := flowOf_eq_of_isMIntegralCurve
    ((contMDiff_edgeHamiltonianField
      (contMDiff_nativeSphereEndRotationHamiltonian D)).of_le (by simp)) hγ t
  change nativeSphereEndRotationFlow D t (edgeAngleMap (z 0)) = edgeAngleMap (z t) at hf
  rw [hz0] at hf
  exact hf

/-- The reparametrized arc has no pole on the original open parameter interval. -/
def sphereEndShearedHeightParameter {R : ℝ} (D : SphereEndShearData R)
    (d : smoothedSurgeryArcSource) : heightDomain :=
  ⟨D.height d / 2, by
    have hlo := D.strictMono_height d.property.1
    have hhi := D.strictMono_height d.property.2
    rw [show D.height (-2) = -2 from D.lower_tail _ (by norm_num)] at hlo
    rw [show D.height (Real.pi + 2) = 2 by
      rw [show D.height (Real.pi + 2) = (Real.pi + 2) - Real.pi from
        D.upper_tail _ (by linarith)]
      ring] at hhi
    exact ⟨by linarith, by linarith⟩⟩

private def sphereEndClampedTime (t : ℝ) : ℝ := max (-1) (min t 2)

private theorem sphereEndClampedTime_mem (t : ℝ) : sphereEndClampedTime t ∈ Icc (-1 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem sphereEndClampedTime_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    sphereEndClampedTime t = t := by
  rw [sphereEndClampedTime, min_eq_left ht.2.le, max_eq_right ht.1.le]

/-- On the moving arc, the compactly supported native flow really is the
explicit height shear, with both cutoffs equal to one throughout the trajectory. -/
theorem nativeSphereEndShearFlow_moving {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (D : SphereEndShearData R) (hscale : D.scale < (D.angularParameter - 1) / 4)
    (d : smoothedSurgeryArcSource) (θ : ℝ)
    (hzero : sphereEndLongitude R d ≠ 0) (hpi : sphereEndLongitude R d ≠ Real.pi) :
    nativeSphereEndShearFlow D.angularParameter D.scale 1
      (edgeAngleMap (sphereEndLiftChart (smoothedSurgeryArcParametrization hR hsmall d).1
        (sphereEndLongitude R d) θ)) =
      edgeAngleMap (sphereEndLiftChart (sphereEndShearedHeightParameter D d)
        (sphereEndLongitude R d) θ) := by
  let x := sphereEndLongitude R d
  let v := D.scale * EdgeShear.shift D.angularParameter x
  let H := sphereEndHeight R d
  let h : ℝ → ℝ := fun s ↦ (H + sphereEndClampedTime s * v) / 2
  have hhalf (s : ℝ) : |h s| < 1 / 2 := by
    have hb := abs_sphereEndShearTrajectory_lt_one hR hsmall D.parameter_gt_one
      D.scale_pos hscale (sphereEndClampedTime_mem s) hzero hpi
    change |(H + sphereEndClampedTime s * v) / 2| < 1 / 2
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [H, v, x, mul_assoc] using hb
  let hh (s : ℝ) : heightDomain := ⟨h s, abs_lt.mp ((hhalf s).trans (by norm_num))⟩
  let z : ℝ → S := fun s ↦ sphereEndLiftChart (hh s) x θ
  have hγ : IsMIntegralCurveOn (fun s ↦ edgeAngleMap (z s))
      (edgeHamiltonianField (nativeSphereEndShearHamiltonian D.angularParameter D.scale))
      (Ioo (-1 : ℝ) 2) := by
    intro s hs
    have hl : HasDerivAt (fun q : ℝ ↦ (H + q * v) / 2) (v / 2) s := by
      simpa only [one_mul, id_eq] using (((hasDerivAt_id s).mul_const v).const_add H).div_const 2
    have hd : HasDerivAt h (v / 2) s := by
      apply hl.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
      simp only [h, sphereEndClampedTime_eq hq]
    have h₁ : HasDerivAt (fun q ↦ ((z q).1 : Plane)) (0, v / 2) s :=
      (hasDerivAt_const s (θ + (Real.pi + 2 * x))).prodMk hd
    have h₂ : HasDerivAt (fun q ↦ ((z q).2 : Plane)) (0, -(v / 2)) s :=
      (hasDerivAt_const s θ).prodMk hd.neg
    have hp : |(z s).1.val.2| < 1 / 2 := hhalf s
    have hq : |(z s).2.val.2| < 1 / 2 := by
      change |-(h s)| < 1 / 2
      simpa only [abs_neg] using hhalf s
    rw [edgeHamiltonianField, nativeSphereEndShearHamiltonian_vectorField
      D.parameter_gt_one D.scale (z s) hp hq]
    have hv : edgeShearVelocity D.angularParameter D.scale (edgeAngleRead (z s)) =
        ((0, v / 2), (0, -(v / 2))) := by
      simp [edgeShearVelocity, z, v]
    rw [hv]
    exact (hasMFDerivAt_edgeAngleMap_curve h₁ h₂).hasMFDerivWithinAt
  have hz0 : z 0 = sphereEndLiftChart (smoothedSurgeryArcParametrization hR hsmall d).1 x θ := by
    apply congrArg (fun h ↦ sphereEndLiftChart h x θ)
    apply Subtype.ext
    change h 0 = H / 2
    simp [h, sphereEndClampedTime_eq (t := 0) (by norm_num)]
  have hz1 : z 1 = sphereEndLiftChart (sphereEndShearedHeightParameter D d) x θ := by
    apply congrArg (fun h ↦ sphereEndLiftChart h x θ)
    apply Subtype.ext
    change h 1 = D.height d / 2
    simp [h, sphereEndClampedTime_eq (t := 1) (by norm_num), H, v, x, SphereEndShearData.height,
      sphereEndShearedHeight]
  have hf := edgeHamiltonianFlow_eq_of_isMIntegralCurveOn
    (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale) hγ
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) (by norm_num : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2)
  change nativeSphereEndShearFlow D.angularParameter D.scale 1 (edgeAngleMap (z 0)) =
    edgeAngleMap (z 1) at hf
  rw [hz0, hz1] at hf
  exact hf

end JainFirst.Pairwise.GraphTrace
