module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTest
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualCore
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckFrozenWithin
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Pull the physical dual test back to its actual two native edges.
Integration by parts leaves the true angular trace term, which is not
discarded merely because the frozen plane is Lagrangian. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem discNeckLogRectangle_restricted_measure :
    ((volume : Measure ℝ).restrict (Ioc 0 1)).prod ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)) =
      (volume : Measure Point).restrict discNeckLogRectangle := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    Measure.prod_restrict,← Measure.volume_eq_prod,discNeckLogRectangle]

/-- On the real rectangle, differentiating curved, physical sections
only uses the clause on the literal closed strip. -/
theorem discNeckLogPolar_pullback_contDiffOn
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (ξ ∘ discNeckLogPolar upper node R) K :=
  hξ.comp ((contDiff_discNeckLogPolar upper node R).of_le (by simp)).contDiffOn
    (discNeckLogPolar_mapsTo_closedStrip upper node hR)

theorem discNeckLogRectangle_hasDerivWithinAt_angular
    (u : Point → E) (hu : ContDiffOn ℝ 1 u K)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    HasDerivWithinAt (fun v ↦ u (s,v)) (fderivWithin ℝ u K (s,t) (0,1))
      (Icc (0 : ℝ) Real.pi) t := by
  have hd := (hu.differentiableOn one_ne_zero (s,t) ⟨hs,ht⟩).hasFDerivWithinAt
  have hLine : HasDerivAt (fun v : ℝ ↦ (s,v)) (0,1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact hd.comp_hasDerivWithinAt t hLine.hasDerivWithinAt (fun _ hv ↦ ⟨hs,hv⟩)

private theorem discNeckLogRectangle_hasDerivAt_longitudinal
    (u : Point → E) (hu : ContDiffOn ℝ 1 u K)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    HasDerivAt (fun v ↦ u (v,t)) (fderivWithin ℝ u K (s,t) (1,0)) s := by
  have hd := (hu.differentiableOn one_ne_zero (s,t) ⟨Ioo_subset_Icc_self hs,ht⟩).hasFDerivWithinAt
  have hLine : HasDerivAt (fun v : ℝ ↦ (v,t)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hMaps : MapsTo (fun v : ℝ ↦ (v,t)) (Icc (0 : ℝ) 1) K :=
    fun _ hv ↦ ⟨hv,ht⟩
  have hD : HasDerivWithinAt (fun v ↦ u (v,t))
      (fderivWithin ℝ u K (s,t) (1,0)) (Icc (0 : ℝ) 1) s :=
    hd.comp_hasDerivWithinAt s hLine.hasDerivWithinAt hMaps
  exact hD.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Pairing the physical native frozen operator on a true core section
gives the longitudinal cutoff derivative and *both* actual trace terms.
The weight in the literal measured jets disappears by exact cancellation. -/
theorem discNeckOriginalTargetTest_physical_frozen_pairing
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (upper : Bool) (node δ : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) (ℓ : E →L[ℝ] ℝ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0) :
    let p := discNeckLogPolar upper node R
    let μ := faceConformalMeasure upper node ε
    let U := discNeckPhysicalWindow upper node R
    let f := discNeckDualPhysicalRaw upper node ε δ R J ℓ β
    let jet := originalDiscNeckCoreJets upper node ε δ ξ
    (∫ z in U, f z ((jet z).2.1 + J ((jet z).2.2)) ∂μ) =
      -(∫ q in discNeckLogRectangle, deriv β q.1 * ℓ (ξ (p q))) +
        R * (∫ s in Ioo (0 : ℝ) 1,
          β s * (ℓ (J (ξ (p (s,Real.pi)))) - ℓ (J (ξ (p (s,0)))))) := by
  let p := discNeckLogPolar upper node R
  let u := ξ ∘ p
  let v := ℓ ∘ u
  let w := (ℓ.comp J) ∘ u
  let ds : Point → ℝ := fun q ↦ fderivWithin ℝ v K q (1,0)
  let dt : Point → ℝ := fun q ↦ fderivWithin ℝ w K q (0,1)
  let μ := faceConformalMeasure upper node ε
  let f := discNeckDualPhysicalRaw upper node ε δ R J ℓ β
  let jet := originalDiscNeckCoreJets upper node ε δ ξ
  have hu := discNeckLogPolar_pullback_contDiffOn ξ hξ upper node hR
  have hv : ContDiffOn ℝ 1 v K := ℓ.contDiff.comp_contDiffOn hu
  have hw : ContDiffOn ℝ 1 w K := (ℓ.comp J).contDiff.comp_contDiffOn hu
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc Real.pi_pos)
  have hdv : ContinuousOn ds K :=
    (hv.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const
  have hdw : ContinuousOn dt K :=
    (hw.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const
  have h₀ : (∫ q in discNeckLogRectangle, β q.1 * (R⁻¹ * ds q + dt q)) =
      -R⁻¹ * (∫ q in discNeckLogRectangle, deriv β q.1 * v q) +
        ∫ s in Ioo (0 : ℝ) 1, β s * (w (s,Real.pi) - w (s,0)) := by
    have hz := longNeck_covector_pairing_with_angular_defect_of_within R Real.pi Real.pi_pos.le
      v w ds dt hv.continuousOn hw.continuousOn hdv hdw
      (fun s hs t ht ↦ discNeckLogRectangle_hasDerivAt_longitudinal v hv hs (Ioo_subset_Icc_self ht))
      (fun s hs t ht ↦ (discNeckLogRectangle_hasDerivWithinAt_angular w hw
        (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      β hβ hβ₀ hβ₁
    rw [discNeckLogRectangle_restricted_measure,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hz
    exact hz
  have hRead :
      (∫ z in p '' discNeckLogRectangle, f z ((jet z).2.1 + J ((jet z).2.2)) ∂μ) =
        R * (∫ q in discNeckLogRectangle, β q.1 * (R⁻¹ * ds q + dt q)) := by
    rw [discNeckLogPolar_conformal_change upper node hε hR
      (fun z ↦ f z ((jet z).2.1 + J ((jet z).2.2))),← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    let z := p q
    let ζ := sideCoordinate upper node z
    let a := faceSourceFactor upper node ε z
    let r := discNeckLogRadius R q.1
    let weight := discNeckWeight δ z
    let σ := sideSign upper
    let d := fderivWithin ℝ ξ Floer.closedStrip z
    let d₁ := d (1,0)
    let d₂ := d (0,1)
    have ha : 0 < a := faceSourceFactor_pos upper node hε z
    have hr : 0 < r := discNeckLogRadius_pos R q.1
    have hWeight : 0 < weight := Real.exp_pos _
    have hN : ‖ζ‖ = r := discNeckLogPolar_sideCoordinate_norm upper node R q
    have hInv := discNeckLogPolar_inverseCoordinates upper node hR hq
    have ht : discNeckPhysicalClock upper node R z = q.1 := congrArg Prod.fst hInv
    have hθ : ζ.arg = q.2 := congrArg Prod.snd hInv
    have hqK : q ∈ K := ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    obtain ⟨hDs,hDt⟩ := discNeckLogPolar_pullback_within_firstJets ξ hξ upper node hR hqK
    have hS : ds q = ℓ ((σ * R * r) • (Real.cos q.2 • d₁ + Real.sin q.2 • d₂)) := by
      dsimp only [ds,v]
      rw [ContinuousLinearMap.fderivWithin_comp_left _
        (hu.differentiableOn one_ne_zero _ hqK) (hK _ hqK)]
      exact congrArg ℓ hDs
    have hT : dt q = ℓ (J ((σ * r) • (-Real.sin q.2 • d₁ + Real.cos q.2 • d₂))) := by
      dsimp only [dt,w]
      rw [ContinuousLinearMap.fderivWithin_comp_left _
        (hu.differentiableOn one_ne_zero _ hqK) (hK _ hqK)]
      exact congrArg (ℓ.comp J) hDt
    have hCov (y : E) :
        (Real.cos q.2 • ℓ - Real.sin q.2 • ℓ.comp J) y =
          ℓ (discNeckPolarGauge J (Real.cos q.2) (Real.sin q.2) y) := by
      simp [discNeckPolarGauge_apply,map_sub,map_smul]
    change (R * (r / a)^2) *
      ((β (discNeckPhysicalClock upper node R z) * σ * (a/(‖ζ‖*weight))) *
        ((Real.cos ζ.arg • ℓ - Real.sin ζ.arg • ℓ.comp J)
          ((a * weight) • d₁ + J ((a * weight) • d₂)))) = _
    rw [hN,ht,hθ,hCov,map_smul,← smul_add,mul_comm a weight]
    calc
      _ = R * ((r^2 / a^2) * (β q.1 * (σ * (a/(r*weight))) *
          ℓ (discNeckPolarGauge J (Real.cos q.2) (Real.sin q.2)
            ((weight*a) • (d₁+J d₂))))) := by rw [div_pow]; ring
      _ = R * (β q.1 * ℓ ((σ*r) • (Real.cos q.2 • d₁ + Real.sin q.2 • d₂) +
          J ((σ*r) • (-Real.sin q.2 • d₁ + Real.cos q.2 • d₂)))) := by
        rw [discNeckPolarGauge_original_weight_pairing J hJ ℓ _ _ σ _ ha.ne' hr.ne' hWeight.ne']
      _ = _ := by
        let eS := Real.cos q.2 • d₁ + Real.sin q.2 • d₂
        have hSd : R⁻¹ * ds q = ℓ ((σ*r) • eS) := by
          change ds q = ℓ ((σ*R*r) • eS) at hS
          rw [hS,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
          calc
            _ = (R⁻¹ * R) * ((σ*r) * ℓ eS) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hR.ne',one_mul]
        rw [hSd,hT,map_add]
  change (∫ z in p '' discNeckLogRectangle, f z ((jet z).2.1 + J ((jet z).2.2)) ∂μ) = _
  rw [hRead,h₀,mul_add]
  rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hR.ne',neg_mul,one_mul]
  rfl

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_physical_frozen_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_physical_frozen_pairing
