module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalCancellation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The centred angular mean of the same original physical section has
a pointwise derivative. The two actual angular endpoint values remain in
the answer; no exact frozen trace hypothesis is imposed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi

private theorem angularIntegral_hasDerivAt_left
    (f : Point → ℝ) (hf : ContDiffOn ℝ 1 f K)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ∫ θ in 0..Real.pi, f (t,θ))
      (∫ θ in 0..Real.pi, fderivWithin ℝ f K (s,θ) (1,0)) s := by
  let F (t θ : ℝ) := f (t,θ)
  let U := Ioo (0 : ℝ) 1
  let A := Icc (0 : ℝ) Real.pi
  have hU : IsOpen U := isOpen_Ioo
  have hA : IsCompact A := isCompact_Icc
  have hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ A) :=
    hf.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl))
  have hSl (θ : ℝ) (hθ : θ ∈ A) :
      HasDerivAt (fun t ↦ f (t,θ)) (fderivWithin ℝ f K (s,θ) (1,0)) s := by
    have hl : HasDerivAt (fun t : ℝ ↦ (t,θ)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
    have hfd := (hf.differentiableOn one_ne_zero (s,θ)
      ⟨Ioo_subset_Icc_self hs,hθ⟩).hasFDerivWithinAt
    have hMaps : MapsTo (fun t : ℝ ↦ (t,θ)) (Icc (0 : ℝ) 1) K :=
      fun _ ht ↦ ⟨ht,hθ⟩
    have h : HasDerivWithinAt (fun t ↦ f (t,θ))
        (fderivWithin ℝ f K (s,θ) (1,0)) (Icc (0 : ℝ) 1) s :=
      hfd.comp_hasDerivWithinAt s hl.hasDerivWithinAt hMaps
    exact h.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hAμ : (volume : Measure ℝ) A ≠ ⊤ := hA.measure_lt_top.ne
  have hFD := hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure ℝ))
    (f := F) (u := U) (k := A) (s := A) (hU.mem_nhds hs) hA hAμ (Subset.rfl) hF
  have hSlice : ContinuousOn
      (fun θ ↦ fderiv ℝ (fun t ↦ F t θ) s) A :=
    ((hF.fderiv_left hU (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hθ ↦ ⟨hs,hθ⟩)
  have hInt : IntegrableOn (fun θ ↦ fderiv ℝ (fun t ↦ F t θ) s) A :=
    hSlice.integrableOn_compact hA
  have hD := hFD.hasDerivAt
  change HasDerivAt (fun t ↦ ∫ θ in A, F t θ)
    ((∫ θ in A, fderiv ℝ (fun t ↦ F t θ) s) 1) s at hD
  rw [ContinuousLinearMap.integral_apply hInt] at hD
  have hfderiv (θ : ℝ) (hθ : θ ∈ A) :
      fderiv ℝ (fun t ↦ F t θ) s 1 = fderivWithin ℝ f K (s,θ) (1,0) := by
    change fderiv ℝ (fun t ↦ f (t,θ)) s 1 = _
    rw [(hSl θ hθ).hasFDerivAt.fderiv]
    simp
  rw [setIntegral_congr_fun measurableSet_Icc hfderiv] at hD
  simpa only [F,A,intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Icc_eq_integral_Ioc] using hD

/-- The measured physical slots read back the frozen Cauchy--Riemann
angular mean derivative in the centred variable x=R(t−1/2). Both
angular endpoints are retained on the same original attaching edge.
The equation is on a C¹ physical representative and uses no choice
of representative for an Lᵖ class at an endpoint. -/
theorem discNeckOriginalCore_frozenMean_hasDerivAt_with_flux
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (upper : Bool) (node δ : ℝ) {R : ℝ} (hR : 0 < R)
    (J₀ : E →L[ℝ] E) (hJ₀ : ∀ w, J₀ (J₀ w) = -w) (ℓ : E →L[ℝ] ℝ)
    {x : ℝ} (hx : x ∈ Ioo (-R/2) (R/2)) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R
    let t (y : ℝ) := 1/2 + y/R
    let jet : Point → E × E × E := originalDiscNeckCoreJets upper node ε δ ξ
    let mean (y : ℝ) := Real.pi⁻¹ * (∫ θ in 0..Real.pi, ℓ (ξ (p (t y,θ))))
    let radial (q : Point) :=
      let z := p q
      let a := faceSourceFactor upper node ε z
      let r := discNeckLogRadius R q.1
      let w := discNeckWeight δ z
      (sideSign upper * (r/(a*w))) *
        ℓ (discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2)
          ((jet z).2.1 + J₀ ((jet z).2.2)))
    let flux (s : ℝ) := ℓ (J₀ (ξ (p (s,Real.pi)))) - ℓ (J₀ (ξ (p (s,0))))
    HasDerivAt mean
      (Real.pi⁻¹ * ((∫ θ in 0..Real.pi, radial (t x,θ)) - flux (t x))) x := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let t (y : ℝ) := 1/2 + y/R
  let jet : Point → E × E × E := originalDiscNeckCoreJets upper node ε δ ξ
  let u := ξ ∘ p
  let f := ℓ ∘ u
  let g := (ℓ.comp J₀) ∘ u
  let X (q : Point) := fderivWithin ℝ f K q (1,0)
  let Θ (q : Point) := fderivWithin ℝ g K q (0,1)
  let radial (q : Point) :=
    let z := p q
    let a := faceSourceFactor upper node ε z
    let r := discNeckLogRadius R q.1
    let w := discNeckWeight δ z
    (sideSign upper * (r/(a*w))) *
      ℓ (discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2)
        ((jet z).2.1 + J₀ ((jet z).2.2)))
  let flux (s : ℝ) := g (s,Real.pi) - g (s,0)
  have ht : t x ∈ Ioo (0 : ℝ) 1 := by
    have h₀ : -(1/2 : ℝ) < x/R := (lt_div_iff₀ hR).2 (by linarith [hx.1])
    have h₁ : x/R < (1/2 : ℝ) := (div_lt_iff₀ hR).2 (by linarith [hx.2])
    change 0 < 1/2+x/R ∧ 1/2+x/R < 1
    exact ⟨by linarith,by linarith⟩
  have ht' : HasDerivAt t R⁻¹ x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / R) R⁻¹ x := by
      simpa only [id_eq,one_div] using (hasDerivAt_id x).div_const R
    exact hdiv.const_add ((1 : ℝ) / 2)
  have hε : 0 < ε := Real.exp_pos _
  have hu : ContDiffOn ℝ 1 u K := discNeckLogPolar_pullback_contDiffOn ξ hξ upper node hR
  have hf : ContDiffOn ℝ 1 f K := ℓ.contDiff.comp_contDiffOn hu
  have hg : ContDiffOn ℝ 1 g K := (ℓ.comp J₀).contDiff.comp_contDiffOn hu
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc Real.pi_pos)
  have hX : ContinuousOn X K :=
    (hf.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const
  have hΘ : ContinuousOn Θ K :=
    (hg.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const
  have hRead (q : Point) (hq : q ∈ K) : radial q = R⁻¹ * X q + Θ q := by
    let z := p q
    let a := faceSourceFactor upper node ε z
    let r := discNeckLogRadius R q.1
    let w := discNeckWeight δ z
    let σ := sideSign upper
    let d := fderivWithin ℝ ξ Floer.closedStrip z
    let d₁ := d (1,0)
    let d₂ := d (0,1)
    let C := discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2)
    let e₁ := Real.cos q.2 • d₁ + Real.sin q.2 • d₂
    let e₂ := -Real.sin q.2 • d₁ + Real.cos q.2 • d₂
    have ha : 0 < a := faceSourceFactor_pos upper node hε z
    have hr : 0 < r := discNeckLogRadius_pos R q.1
    have hw : 0 < w := Real.exp_pos _
    obtain ⟨hDs,hDt⟩ := discNeckLogPolar_pullback_within_firstJets ξ hξ upper node hR hq
    have hS : X q = ℓ ((σ * R * r) • e₁) := by
      dsimp only [X,f]
      rw [ContinuousLinearMap.fderivWithin_comp_left _
        (hu.differentiableOn one_ne_zero _ hq) (hK _ hq)]
      exact congrArg ℓ hDs
    have hT : Θ q = ℓ (J₀ ((σ * r) • e₂)) := by
      dsimp only [Θ,g]
      rw [ContinuousLinearMap.fderivWithin_comp_left _
        (hu.differentiableOn one_ne_zero _ hq) (hK _ hq)]
      exact congrArg (ℓ.comp J₀) hDt
    have hS' : R⁻¹ * X q = ℓ ((σ * r) • e₁) := by
      rw [hS,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      calc
        _ = (R⁻¹ * R) * ((σ*r) * ℓ e₁) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hR.ne',one_mul]
    have hGauge := discNeckPolarGauge_original_weight_pairing J₀ hJ₀ ℓ
      (Real.cos q.2) (Real.sin q.2) σ 1 ha.ne' hr.ne' hw.ne' d₁ d₂
    have hJ : (a*w) • d₁ + J₀ ((a*w) • d₂) = (w*a) • (d₁+J₀ d₂) := by
      rw [J₀.map_smul,smul_add,mul_comm w a]
    change (σ*(r/(a*w))) * ℓ (C ((a*w) • d₁ + J₀ ((a*w) • d₂))) = _
    rw [hJ]
    calc
      _ = (r^2/a^2) * (1 * (σ*(a/(r*w))) * ℓ (C ((w*a) • (d₁+J₀ d₂)))) := by
        field_simp [ha.ne',hr.ne',hw.ne']
      _ = 1 * ℓ ((σ*r) • e₁ + J₀ ((σ*r) • e₂)) := hGauge
      _ = _ := by rw [one_mul,map_add,← hS',← hT]
  have hSlice : MapsTo (fun θ : ℝ ↦ (t x,θ)) (Icc 0 Real.pi) K :=
    fun _ hθ ↦ ⟨Ioo_subset_Icc_self ht,hθ⟩
  have hLine : Continuous (fun θ : ℝ ↦ (t x,θ)) := continuous_const.prodMk continuous_id
  have hXs := hX.comp hLine.continuousOn hSlice
  have hΘs := hΘ.comp hLine.continuousOn hSlice
  have hGs := hg.continuousOn.comp hLine.continuousOn hSlice
  have hFlux : (∫ θ in 0..Real.pi, Θ (t x,θ)) = flux (t x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hGs ?_
      (hΘs.intervalIntegrable_of_Icc Real.pi_pos.le)
    intro θ hθ
    exact (discNeckLogRectangle_hasDerivWithinAt_angular g hg (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  have hInt : (∫ θ in 0..Real.pi, radial (t x,θ)) =
      R⁻¹ * (∫ θ in 0..Real.pi, X (t x,θ)) + flux (t x) := by
    calc
      _ = ∫ θ in 0..Real.pi, R⁻¹ * X (t x,θ) + Θ (t x,θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        exact hRead _ (hSlice hθ)
      _ = _ := by
        have hA : IntervalIntegrable (fun θ : ℝ ↦ R⁻¹ * X (t x,θ)) volume 0 Real.pi :=
          ((continuousOn_const.mul hXs).intervalIntegrable_of_Icc Real.pi_pos.le)
        have hB : IntervalIntegrable (fun θ : ℝ ↦ Θ (t x,θ)) volume 0 Real.pi :=
          hΘs.intervalIntegrable_of_Icc Real.pi_pos.le
        calc
          _ = (∫ θ in 0..Real.pi, R⁻¹ * X (t x,θ)) + ∫ θ in 0..Real.pi, Θ (t x,θ) :=
            intervalIntegral.integral_add hA hB
          _ = _ := by rw [intervalIntegral.integral_const_mul,hFlux]
  have hM := ((angularIntegral_hasDerivAt_left f hf ht).const_mul (Real.pi⁻¹)).scomp x ht'
  let I : ℝ := ∫ θ in 0..Real.pi, X (t x,θ)
  have hScalar : Real.pi⁻¹ * (R⁻¹ * I) = R⁻¹ • (Real.pi⁻¹ * I) := by
    change Real.pi⁻¹ * (R⁻¹ * I) = R⁻¹ * (Real.pi⁻¹ * I)
    exact mul_left_comm _ _ _
  have hComp :
      (fun y : ℝ ↦ Real.pi⁻¹ * ∫ θ in 0..Real.pi, f (t y,θ)) =
        (fun y : ℝ ↦ Real.pi⁻¹ * ∫ θ in 0..Real.pi, f (y,θ)) ∘ t := rfl
  change HasDerivAt (fun y : ℝ ↦ Real.pi⁻¹ * ∫ θ in 0..Real.pi, f (t y,θ))
    (Real.pi⁻¹ * ((∫ θ in 0..Real.pi, radial (t x,θ)) - flux (t x))) x
  rw [hInt, add_sub_cancel_right]
  change HasDerivAt (fun y : ℝ ↦ Real.pi⁻¹ * ∫ θ in 0..Real.pi, f (t y,θ))
    (Real.pi⁻¹ * (R⁻¹ * I)) x
  rw [hComp, hScalar]
  exact hM

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_frozenMean_hasDerivAt_with_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_frozenMean_hasDerivAt_with_flux
