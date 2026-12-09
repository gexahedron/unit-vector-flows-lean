module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedHalfMeasure
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalAngularMean
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalAngular
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The anchored real angular mean on the original physical neck. Both
physical trace endpoints enter its exact flux. The coefficient defects
and trace cost are kept explicit; this is not a right inverse. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 90000

local notation "Point" => (ℝ × ℝ)
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)

private theorem ordinary_markedAngularIntegral_continuousOn
    (f : Point → ℝ) (hf : ContinuousOn f K) :
    ContinuousOn (fun t ↦ ∫ θ in 0..Real.pi, f (t,θ)) (Icc (0 : ℝ) 1) := by
  let c (q : Point) : Point :=
    ((projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ),
      (projIcc (0 : ℝ) Real.pi Real.pi_pos.le q.2 : ℝ))
  have hc : Continuous c :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hK : MapsTo c univ K :=
    fun q _ ↦ ⟨(projIcc (0 : ℝ) 1 zero_le_one q.1).2,
      (projIcc (0 : ℝ) Real.pi Real.pi_pos.le q.2).2⟩
  let f' (t θ : ℝ) := f (c (t,θ))
  have hf' : Continuous (Function.uncurry f') :=
    continuousOn_univ.1 (hf.comp hc.continuousOn hK)
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hf' (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi))
  apply h.continuousOn.congr
  intro t ht
  change (∫ θ in 0..Real.pi, f (t,θ)) = ∫ θ in Icc (0 : ℝ) Real.pi, f' t θ
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ hθ
  change f (t,θ) = f (c (t,θ))
  simp only [c, projIcc_of_mem _ ht, projIcc_of_mem _ hθ]

private theorem ordinary_markedFourth_norm_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (d f : X → ℝ)
    (hd : AEMeasurable d μ) (hf : AEStronglyMeasurable f μ)
    (hd₀ : ∀ᵐ z ∂μ, 0 ≤ d z)
    (hI : Integrable (fun z ↦ d z * ‖f z‖ ^ (4 : ℕ)) μ) :
    eLpNorm f 4 (μ.withDensity fun z ↦ ENNReal.ofReal (d z)) =
      (ENNReal.ofReal (∫ z, d z * ‖f z‖ ^ (4 : ℕ) ∂μ)) ^ (1 / 4 : ℝ) := by
  let w (z : X) := ENNReal.ofReal (d z)
  have haf := hf.mono_ac (withDensity_absolutelyContinuous μ w)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) haf,
    show (4 : ℝ≥0∞).toReal = 4 by norm_num]
  have hfn : AEMeasurable (fun z ↦ ‖f z‖ₑ ^ (4 : ℝ)) μ := by
    simpa only [ENNReal.rpow_ofNat] using (hf.aemeasurable.eNorm.pow_const (4 : ℕ))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd.ennreal_ofReal hfn]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (hd₀.mono fun z hz ↦ mul_nonneg hz (pow_nonneg (norm_nonneg _) _))]
  apply lintegral_congr_ae
  filter_upwards [hd₀] with z hz
  change ENNReal.ofReal (d z) * ‖f z‖ₑ ^ (4 : ℝ) =
    ENNReal.ofReal (d z * ‖f z‖ ^ (4 : ℕ))
  rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_mul hz]

private theorem ordinary_markedCore_density_continuous (upper : Bool) (node R : ℝ) :
    Continuous (markedLogAnnulusDensity upper node R) := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let ζ := sideCoordinate upper node ∘ p
  let ρ (q : Point) := radialRadius ε (ζ q)
  let a := faceSourceFactor upper node ε ∘ p
  let r (q : Point) := discNeckLogRadius R q.1
  have hε : 0 < ε := Real.exp_pos _
  have hp := (contDiff_discNeckLogPolar upper node R).continuous
  have hζ : Continuous ζ := (sideCoordinate_contDiff upper node).continuous.comp hp
  have hρ : Continuous ρ := (contDiff_radialRadius hε).continuous.comp hζ
  have ha : Continuous a := (faceSourceFactor_smooth upper node hε).continuous.comp hp
  have hr : Continuous r := by
    change Continuous (fun q : Point ↦ Real.exp (R * (q.1 - 2)))
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hw : Continuous (fun q : Point ↦ Real.sqrt (ρ q / (ρ q ^ 2 + ε))) :=
    Real.continuous_sqrt.comp (hρ.div ((hρ.pow 2).add continuous_const) (fun q ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg (ρ q)) hε).ne'))
  exact (hw.pow 4).mul ((hr.div ha
    (fun q ↦ (faceSourceFactor_pos upper node hε (p q)).ne')).pow 2)

private theorem norm_discNeckOriginalCore_radial_le_actualSlots
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : Point → E) (upper : Bool) (node : ℝ) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    {q : Point} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)
    (J J₀ Z : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) :
    let ε := Real.exp (-3 * R)
    let z := discNeckLogPolar upper node R q
    let a := faceSourceFactor upper node ε z
    let w := Real.exp (δ * |z.1|)
    let r := discNeckLogRadius R q.1
    let j := originalDiscNeckCoreJets upper node ε δ ξ z
    let f := j.2.1 + J j.2.2 + Z j.1
    ‖(JainFirst.Unconditional.DiscResidual.sideSign upper * (r / (a * w))) *
      ℓ (discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2)
        (j.2.1 + J₀ j.2.2))‖ ≤
      (2 * ‖ℓ‖ * (1 + ‖J₀‖)) *
        (‖f‖ + ‖J - J₀‖ * ‖j.2.2‖ + ‖Z‖ * ‖j.1‖) := by
  let ε := Real.exp (-3 * R)
  let z := discNeckLogPolar upper node R q
  let a := faceSourceFactor upper node ε z
  let w := Real.exp (δ * |z.1|)
  let r := discNeckLogRadius R q.1
  let j := originalDiscNeckCoreJets upper node ε δ ξ z
  let f := j.2.1 + J j.2.2 + Z j.1
  let f₀ := j.2.1 + J₀ j.2.2
  let C := discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2)
  have ha : 0 < a := faceSourceFactor_pos upper node (Real.exp_pos _) z
  have hr : 0 < r := discNeckLogRadius_pos R q.1
  have hw : 1 ≤ w := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hδ (abs_nonneg _))
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hRatio : r / a ≤ 2 := (discNeckLogPolar_ratio upper node hR hHead hq).2.2
  have hra : r ≤ 2 * a := (div_le_iff₀ ha).1 hRatio
  have haw : a ≤ a*w := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw ha.le
  have hRawRatio : r / (a*w) ≤ 2 :=
    (div_le_iff₀ (mul_pos ha hw₀)).2 (hra.trans
      (mul_le_mul_of_nonneg_left haw (by norm_num)))
  have hSign : |JainFirst.Unconditional.DiscResidual.sideSign upper| = 1 := by cases upper <;> norm_num [JainFirst.Unconditional.DiscResidual.sideSign]
  have hσ : |JainFirst.Unconditional.DiscResidual.sideSign upper * (r/(a*w))| ≤ 2 := by
    rw [abs_mul,hSign,one_mul,abs_of_nonneg (div_nonneg hr.le (mul_nonneg ha.le hw₀.le))]
    exact hRawRatio
  have hC (u : E) : ‖C u‖ ≤ (1 + ‖J₀‖) * ‖u‖ := by
    change ‖discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2) u‖ ≤ _
    rw [discNeckPolarGauge_apply]
    have hcos : ‖Real.cos q.2 • u‖ ≤ ‖u‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hsin : ‖Real.sin q.2 • J₀ u‖ ≤ ‖J₀ u‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    calc
      _ ≤ ‖Real.cos q.2 • u‖ + ‖Real.sin q.2 • J₀ u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖J₀‖ * ‖u‖ := add_le_add hcos (hsin.trans (J₀.le_opNorm u))
      _ = _ := by rw [add_mul,one_mul]
  have hrow : f - f₀ = (J - J₀) j.2.2 + Z j.1 :=
    discNeck_original_slot_difference J J₀ Z j.2.1 j.2.2 j.1
  have hf₀ : ‖f₀‖ ≤ ‖f‖ + ‖J - J₀‖ * ‖j.2.2‖ + ‖Z‖ * ‖j.1‖ := by
    calc
      _ = ‖f - (f - f₀)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f‖ + ‖f - f₀‖ := norm_sub_le _ _
      _ = ‖f‖ + ‖(J - J₀) j.2.2 + Z j.1‖ := by rw [hrow]
      _ ≤ ‖f‖ + (‖J - J₀‖ * ‖j.2.2‖ + ‖Z‖ * ‖j.1‖) :=
        add_le_add_right ((norm_add_le _ _).trans
          (add_le_add ((J - J₀).le_opNorm j.2.2) (Z.le_opNorm j.1))) _
      _ = _ := (add_assoc _ _ _).symm
  have hℓ : ‖ℓ (C f₀)‖ ≤ ‖ℓ‖ * ((1 + ‖J₀‖) *
      (‖f‖ + ‖J - J₀‖ * ‖j.2.2‖ + ‖Z‖ * ‖j.1‖)) :=
    (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hC f₀).trans (mul_le_mul_of_nonneg_left hf₀ (by positivity))) (norm_nonneg _))
  change ‖(JainFirst.Unconditional.DiscResidual.sideSign upper * (r / (a*w))) * ℓ (C f₀)‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (JainFirst.Unconditional.DiscResidual.sideSign upper * (r / (a*w)))]
  calc
    _ ≤ 2 * (‖ℓ‖ * ((1 + ‖J₀‖) *
      (‖f‖ + ‖J - J₀‖ * ‖j.2.2‖ + ‖Z‖ * ‖j.1‖))) :=
      mul_le_mul hσ hℓ (norm_nonneg _) (by norm_num)
    _ = _ := by simp only [f,j,z,ε,mul_assoc]



/-- On the original node-zero physical signed half-window, bound the
anchored real angular mean by the true three-slot coefficient expression,
its two explicit defects from the fixed principal, and the actual
boundary cost. The positive-scale physical shape, continuation weight
and original marked fourth-power density are unchanged. The cost B may
be arbitrarily large; its only hypothesis bounds the original ℓJ₀
reading at each of the two actual angular edge points. The resulting
flux is not discarded or assumed zero. -/
theorem discNeckOriginalCore_markedAngularMean_anchored_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (side : Bool)
    {δ R T σ B : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (hT : 0 ≤ T) (hTR : T ≤ R/2) (hσ : σ = 1 ∨ σ = -1)
    (J₀ : E →L[ℝ] E) (hJ₀ : ∀ w, J₀ (J₀ w) = -w) (ℓ : E →L[ℝ] ℝ)
    (J Z : Point → E →L[ℝ] E)
    (hJ : ContinuousOn J Floer.closedStrip) (hZ : ContinuousOn Z Floer.closedStrip)
    (hB₀ : 0 ≤ B)
    (hTrace : ∀ v ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, θ = 0 ∨ θ = Real.pi →
      let z := discNeckLogPolar side 0 R (v,θ)
      ‖ℓ (J₀ (ξ z))‖ ≤ B * ‖ξ z‖) :
    let ε := Real.exp (-3*R)
    let p := discNeckLogPolar side 0 R
    let t (x : ℝ) := 1/2+x/R
    let m (x : ℝ) := Real.pi⁻¹ * ∫ θ in 0..Real.pi, ℓ (ξ (p (t x,θ)))
    let j := originalDiscNeckCoreJets side 0 ε δ ξ
    let f (z : Point) := (j z).2.1 + J z (j z).2.2 + Z z (j z).1
    let C := 2 * ‖ℓ‖ * (1 + ‖J₀‖)
    let A : Set Point := discNeckPhysicalWindow side 0 R ∩
      {z | σ * (R * (discNeckPhysicalClock side 0 R z - 1/2)) ∈ Icc (0 : ℝ) T}
    let μ := ((faceConformalMeasure side 0 ε).restrict A).withDensity
      (fun z ↦ ENNReal.ofReal (markedPunctureNeckWeight ε (sideCoordinate side 0 z) ^ 4))
    let ν := ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).withDensity
      (fun y ↦ ENNReal.ofReal (markedLogAnnulusDensity side 0 R (t (σ*y),Real.pi/2)))
    eLpNorm (fun y ↦ m (σ*y) - m 0) 4 ν ≤
      (2 * ENNReal.ofReal (Real.sqrt 6)) *
        ((ENNReal.ofReal (Real.pi⁻¹)) ^ (1/4 : ℝ) *
          eLpNorm (fun z ↦ C * (‖f z‖ +
            ‖J z - J₀‖ * ‖(j z).2.2‖ + ‖Z z‖ * ‖(j z).1‖) +
              (2/Real.pi+4)*B * ‖j z‖) 4 μ) := by
  let ε := Real.exp (-3*R)
  have hε : 0 < ε := Real.exp_pos _
  let p := discNeckLogPolar side 0 R
  let t (x : ℝ) := 1/2+x/R
  let j := originalDiscNeckCoreJets side 0 ε δ ξ
  let a := faceSourceFactor side 0 ε
  let f (z : Point) := (j z).2.1 + J z (j z).2.2 + Z z (j z).1
  let C := 2 * ‖ℓ‖ * (1 + ‖J₀‖)
  let Cb := (2/Real.pi+4)*B
  let S (z : Point) := ‖f z‖ + ‖J z - J₀‖ * ‖(j z).2.2‖ + ‖Z z‖ * ‖(j z).1‖
  let H (z : Point) := C * S z + Cb * ‖j z‖
  let m (x : ℝ) := Real.pi⁻¹ * ∫ θ in 0..Real.pi, ℓ (ξ (p (t x,θ)))
  let rad (q : Point) :=
    let z := p q
    (JainFirst.Unconditional.DiscResidual.sideSign side * (discNeckLogRadius R q.1 / (a z * discNeckWeight δ z))) *
      ℓ (discNeckPolarGauge J₀ (Real.cos q.2) (Real.sin q.2) ((j z).2.1 + J₀ (j z).2.2))
  let flux (v : ℝ) := ℓ (J₀ (ξ (p (v,Real.pi)))) - ℓ (J₀ (ξ (p (v,0))))
  let g (x : ℝ) := Real.pi⁻¹ * ((∫ θ in 0..Real.pi, rad (t x,θ)) - flux (t x))
  have hj := continuousOn_originalDiscNeckCoreJets side 0 hε δ ξ hξ
  have hp := (contDiff_discNeckLogPolar side 0 R).continuous
  have hMaps := discNeckLogPolar_mapsTo_closedStrip side 0 hR
  have ha := (faceSourceFactor_smooth side 0 hε).continuous
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have hH₀ (z : Point) : 0 ≤ H z := by dsimp only [H,S]; positivity
  have hTCont : Continuous t :=
    continuous_const.add (continuous_id.div_const R)
  have hSlice (x : ℝ) (hx : x ∈ Icc (-T) T) : t x ∈ Icc (0 : ℝ) 1 := by
    have hh₁ : -(1/2 : ℝ) ≤ x/R := (le_div_iff₀ hR).2 (by linarith [hx.1])
    have hh₂ : x/R ≤ (1/2 : ℝ) := (div_le_iff₀ hR).2 (by linarith [hx.2])
    change 0 ≤ 1/2 + x/R ∧ 1/2 + x/R ≤ 1
    exact ⟨by linarith, by linarith⟩
  have hf : ContinuousOn f Floer.closedStrip :=
    (hj.snd.fst.add (hJ.clm_apply hj.snd.snd)).add (hZ.clm_apply hj.fst)
  have hS : ContinuousOn S Floer.closedStrip :=
    (hf.norm.add (((hJ.sub continuousOn_const).norm).mul hj.snd.snd.norm)).add
      (hZ.norm.mul hj.fst.norm)
  have hH : ContinuousOn H Floer.closedStrip :=
    (continuousOn_const.mul hS).add (continuousOn_const.mul hj.norm)
  have hpc : ContinuousOn (ξ ∘ p) K := hξ.continuousOn.comp hp.continuousOn hMaps
  have hrad : ContinuousOn rad K := by
    have hb₀ : Continuous (fun q : Point ↦ a (p q) * discNeckWeight δ (p q)) :=
      (ha.comp hp).mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst.abs)).comp hp)
    have hr : Continuous (fun q : Point ↦ discNeckLogRadius R q.1) := by
      unfold discNeckLogRadius
      fun_prop
    have hh : ContinuousOn (fun q : Point ↦
        discNeckLogRadius R q.1 / (a (p q) * discNeckWeight δ (p q))) K :=
      hr.continuousOn.div hb₀.continuousOn (fun q _ ↦
        (mul_pos (faceSourceFactor_pos side 0 hε (p q)) (Real.exp_pos _)).ne')
    have hjp := hj.comp hp.continuousOn hMaps
    have hRow := hjp.snd.fst.add (J₀.continuous.comp_continuousOn hjp.snd.snd)
    have hPol : ContinuousOn (fun q : Point ↦ discNeckPolarGauge J₀
        (Real.cos q.2) (Real.sin q.2) ((j (p q)).2.1 + J₀ (j (p q)).2.2)) K := by
      simp only [discNeckPolarGauge_apply]
      exact ((Real.continuous_cos.comp continuous_snd).continuousOn.smul hRow).sub
        ((Real.continuous_sin.comp continuous_snd).continuousOn.smul
          (J₀.continuous.comp_continuousOn hRow))
    exact (continuousOn_const.mul hh).mul (ℓ.continuous.comp_continuousOn hPol)
  have hμm : ContinuousOn m (Icc (-T) T) :=
    continuousOn_const.mul ((ordinary_markedAngularIntegral_continuousOn
      (fun q ↦ ℓ (ξ (p q))) (ℓ.continuous.comp_continuousOn hpc)).comp
        hTCont.continuousOn hSlice)
  have hFlux : ContinuousOn flux (Icc (0 : ℝ) 1) :=
    ((ℓ.comp J₀).continuous.comp_continuousOn (hpc.comp
      (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h ↦ ⟨h,⟨Real.pi_pos.le,le_rfl⟩⟩))).sub
      ((ℓ.comp J₀).continuous.comp_continuousOn (hpc.comp
        (continuous_id.prodMk continuous_const).continuousOn
          (fun _ h ↦ ⟨h,⟨le_rfl,Real.pi_pos.le⟩⟩)))
  have hg : ContinuousOn g (Icc (-T) T) :=
    continuousOn_const.mul (((ordinary_markedAngularIntegral_continuousOn rad hrad).sub hFlux).comp
      hTCont.continuousOn hSlice)
  have hd (x : ℝ) (hx : x ∈ Ioo (-T) T) : HasDerivAt m (g x) x := by
    have hh : x ∈ Ioo (-R/2) (R/2) := ⟨by linarith [hx.1],hx.2.trans_le hTR⟩
    simpa only [m,g,t,rad,flux,p,j,a,ε] using
      discNeckOriginalCore_frozenMean_hasDerivAt_with_flux ξ hξ side 0 δ hR J₀ hJ₀ ℓ hh
  have hPoint (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (θ : ℝ)
      (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
      ‖rad (v,θ)‖ ≤ C * S (p (v,θ)) :=
    norm_discNeckOriginalCore_radial_le_actualSlots ξ side 0 hδ hR hHead
      ⟨hv,hθ⟩ (J (p (v,θ))) J₀ (Z (p (v,θ))) ℓ
  have hFluxBound (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      ‖flux v‖ ≤ Cb * ∫ θ in 0..Real.pi, ‖j (p (v,θ))‖ := by
    have h0 := hTrace v hv 0 (Or.inl rfl)
    have hπ := hTrace v hv Real.pi (Or.inr rfl)
    calc
      _ ≤ ‖ℓ (J₀ (ξ (p (v,Real.pi))))‖ + ‖ℓ (J₀ (ξ (p (v,0))))‖ := norm_sub_le _ _
      _ ≤ B * (‖ξ (p (v,0))‖ + ‖ξ (p (v,Real.pi))‖) := by
        linarith only [h0,hπ,mul_add B ‖ξ (p (v,0))‖ ‖ξ (p (v,Real.pi))‖]
      _ ≤ B * ((2/Real.pi+4) * ∫ θ in 0..Real.pi, ‖j (p (v,θ))‖) :=
        mul_le_mul_of_nonneg_left
          (discNeckOriginalCore_angularTrace_slice_norm_le ξ hξ side 0 hδ hR hHead hv) hB₀
      _ = _ := by dsimp only [Cb]; ring
  have hAvg (x : ℝ) (hx : x ∈ Icc (-T) T) :
      ‖g x‖ ≤ Real.pi⁻¹ * ∫ θ in Ioo (0 : ℝ) Real.pi, H (p (t x,θ)) := by
    let v := t x
    have hv := hSlice x hx
    have hline : MapsTo (fun θ : ℝ ↦ (v,θ)) (Icc 0 Real.pi) K :=
      fun _ hθ ↦ ⟨hv,hθ⟩
    have hlineC : Continuous (fun θ : ℝ ↦ (v,θ)) := continuous_const.prodMk continuous_id
    have hr := (hrad.comp hlineC.continuousOn hline).norm
    have hcS : ContinuousOn (fun θ : ℝ ↦ C * S (p (v,θ))) (Icc 0 Real.pi) :=
      ((continuousOn_const.mul hS).comp hp.continuousOn hMaps).comp
        hlineC.continuousOn hline
    have hcj : ContinuousOn (fun θ : ℝ ↦ Cb * ‖j (p (v,θ))‖) (Icc 0 Real.pi) :=
      ((continuousOn_const.mul hj.norm).comp hp.continuousOn hMaps).comp
        hlineC.continuousOn hline
    have hi := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) Real.pi_pos.le
      (hr.intervalIntegrable_of_Icc Real.pi_pos.le) (hcS.intervalIntegrable_of_Icc Real.pi_pos.le)
      (fun θ hθ ↦ hPoint v hv θ hθ)
    have he : (∫ θ in 0..Real.pi, H (p (v,θ))) =
        (∫ θ in 0..Real.pi, C * S (p (v,θ))) + Cb * ∫ θ in 0..Real.pi, ‖j (p (v,θ))‖ := by
      change (∫ θ in 0..Real.pi, C * S (p (v,θ)) + Cb * ‖j (p (v,θ))‖) = _
      rw [intervalIntegral.integral_add (μ := (volume : Measure ℝ)) (hcS.intervalIntegrable_of_Icc Real.pi_pos.le)
        (hcj.intervalIntegrable_of_Icc Real.pi_pos.le), intervalIntegral.integral_const_mul Cb]
    change ‖Real.pi⁻¹ * ((∫ θ in 0..Real.pi, rad (v,θ)) - flux v)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le),
      ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, he]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le).trans hi)
        (hFluxBound v hv))) (inv_nonneg.mpr Real.pi_pos.le)
  let A : Set Point := discNeckPhysicalWindow side 0 R ∩
    {z | σ * (R * (discNeckPhysicalClock side 0 R z - 1/2)) ∈ Icc (0 : ℝ) T}
  let μa := faceConformalMeasure side 0 ε
  let μ₀ := μa.restrict A
  let dP (z : Point) := markedPunctureNeckWeight ε (sideCoordinate side 0 z) ^ (4 : ℕ)
  let dR (y : ℝ) := markedLogAnnulusDensity side 0 R (t (σ*y),Real.pi/2)
  let μ := μ₀.withDensity fun z ↦ ENNReal.ofReal (dP z)
  let ν₀ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) T)
  let ν := ν₀.withDensity fun y ↦ ENNReal.ofReal (dR y)
  let k (y : ℝ) := g (σ*y)
  have hSign (y : ℝ) (hy : y ∈ Icc (0 : ℝ) T) : σ*y ∈ Icc (-T) T := by
    rcases hσ with rfl | rfl
    · simp only [one_mul]; exact ⟨by linarith [hy.1],hy.2⟩
    · simp only [neg_one_mul]; exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have htc : Continuous (fun y : ℝ ↦ σ*y) := continuous_const.mul continuous_id
  have hk := hg.comp htc.continuousOn hSign
  have hdR : Continuous dR := (ordinary_markedCore_density_continuous side 0 R).comp
    ((hTCont.comp htc).prodMk continuous_const)
  have hdR₀ (y : ℝ) : 0 ≤ dR y := by dsimp only [dR,markedLogAnnulusDensity]; positivity
  have hρ := (contDiff_radialRadius hε).continuous.comp (sideCoordinate_contDiff side 0).continuous
  have hdP : Continuous dP := by
    change Continuous (fun z : Point ↦ (Real.sqrt
      (radialRadius ε (sideCoordinate side 0 z) /
        (radialRadius ε (sideCoordinate side 0 z)^2 + ε))) ^ (4 : ℕ))
    refine (Continuous.sqrt (hρ.div ((hρ.pow 2).add continuous_const) ?_)).pow 4
    intro z
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
  have hdP₀ (z : Point) : 0 ≤ dP z := by dsimp only [dP]; positivity
  let Qc := p '' K
  have hQc : IsCompact Qc := (isCompact_Icc.prod isCompact_Icc).image hp
  have hqmaps : Qc ⊆ Floer.closedStrip := by
    rintro z ⟨q,hq,rfl⟩
    exact hMaps hq
  have hA : A ⊆ Qc := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := hz.1
    exact ⟨q,⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩,rfl⟩
  let : IsLocallyFiniteMeasure μa := by
    dsimp only [μa]
    rw [faceConformalMeasure_exact side 0 hε]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      ((contDiff_conformalDensity hε).continuous.comp (sideCoordinate_contDiff side 0).continuous)
  have hHμ : AEStronglyMeasurable H μ₀ :=
    (((hH.mono hqmaps).integrableOn_compact (μ := μa) hQc).mono_set hA).aestronglyMeasurable
  have hkν : AEStronglyMeasurable k ν₀ :=
    (hk.integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).aestronglyMeasurable
  have hM₁ : Integrable (fun y ↦ dR y * ‖k y‖ ^ (4 : ℕ)) ν₀ :=
    (hdR.continuousOn.mul (hk.norm.pow 4)).integrableOn_compact isCompact_Icc
  have hM₂ : Integrable (fun z ↦ dP z * ‖H z‖ ^ (4 : ℕ)) μ₀ :=
    ((hdP.continuousOn.mul ((hH.mono hqmaps).norm.pow 4)).integrableOn_compact
      (μ := μa) hQc).mono_set hA
  let Javg (v : ℝ) := Real.pi⁻¹ * ∫ θ in Ioo (0 : ℝ) Real.pi, H (p (v,θ))
  have hJavg : ContinuousOn Javg (Icc (0 : ℝ) 1) := by
    simp only [Javg, ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    exact continuousOn_const.mul (ordinary_markedAngularIntegral_continuousOn
      (fun q ↦ H (p q)) (hH.comp hp.continuousOn hMaps))
  have hIntAvg : Integrable (fun y ↦ dR y * (Javg (t (σ*y))) ^ (4 : ℕ)) ν₀ :=
    (hdR.continuousOn.mul ((hJavg.comp (hTCont.comp htc).continuousOn
      (fun y hy ↦ hSlice _ (hSign y hy))).pow 4)).integrableOn_compact isCompact_Icc
  have hFourth :
      (∫ y, dR y * ‖k y‖ ^ (4 : ℕ) ∂ν₀) ≤
        Real.pi⁻¹ * ∫ z, dP z * ‖H z‖ ^ (4 : ℕ) ∂μ₀ := by
    calc
      _ ≤ ∫ y, dR y * (Javg (t (σ*y))) ^ (4 : ℕ) ∂ν₀ :=
        setIntegral_mono_on hM₁ hIntAvg measurableSet_Icc (fun y hy ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hAvg _ (hSign y hy)) _) (hdR₀ y))
      _ ≤ _ := by
        have hAb (z : Point) : ‖H z‖ = H z := Real.norm_of_nonneg (hH₀ z)
        simp only [hAb]
        exact integral_markedLogAnnulus_signed_average_fourth_le side 0 hR hHead hT hTR hσ
          H hH (fun z _ ↦ hH₀ z)
  have hRHS :
      eLpNorm k 4 ν ≤ (ENNReal.ofReal (Real.pi⁻¹)) ^ (1/4 : ℝ) * eLpNorm H 4 μ := by
    rw [ordinary_markedFourth_norm_eq ν₀ dR k hdR.measurable.aemeasurable hkν
        (ae_of_all _ hdR₀) hM₁,
      ordinary_markedFourth_norm_eq μ₀ dP H hdP.measurable.aemeasurable hHμ
        (ae_of_all _ hdP₀) hM₂]
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hFourth)
      (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/4)] at h
    exact h
  have hHardy := eLpNorm_markedLogAnnulus_signedAnchor_le side 0 hR hHead hT hTR
    (show Real.pi/2 ∈ Icc (0 : ℝ) Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
    hσ m g hμm hg hd
  change eLpNorm (fun y ↦ m (σ*y) - m 0) 4 ν ≤ _
  exact hHardy.trans (mul_le_mul_right hRHS _)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_markedAngularMean_anchored_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_markedAngularMean_anchored_le
