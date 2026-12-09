module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTest
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact signed half-window integral for the original marked conformal
measure. The outer angle integral and the inner anchored radial density
are the original ones. There is no assertion of a right inverse. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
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

private theorem markedLogAnnulusDensity_continuous (upper : Bool) (node R : ℝ) :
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

/-- The density of the literal marked annulus is independent of the
angular coordinate on the certified closed middle window. This uses
the exact formula, not the two-sided comparison bound. -/
theorem markedLogAnnulusDensity_equal_angle (upper : Bool) (node : ℝ)
    {R t θ η : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (ht : t ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hη : η ∈ Icc (0 : ℝ) Real.pi) :
    markedLogAnnulusDensity upper node R (t,θ) =
      markedLogAnnulusDensity upper node R (t,η) := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let r := discNeckLogRadius R t
  let ρ (u : ℝ) := radialRadius ε (sideCoordinate upper node (p (t,u)))
  have hρ (u : ℝ) : ρ u = Real.sqrt (ε ^ 2 + r ^ 2) := by
    change Real.sqrt (ε ^ 2 + ‖sideCoordinate upper node (p (t,u))‖ ^ 2) = _
    rw [discNeckLogPolar_sideCoordinate_norm upper node R (t,u)]
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) Real.pi) :
      markedLogAnnulusDensity upper node R (t,u) =
        r ^ 2 * (1 + ρ u) ^ 2 / (r ^ 2 + ε + ε ^ 2) ^ 2 :=
    (markedLogAnnulusDensity_eq_and_bounds upper node hR hHead ⟨ht,hu⟩).1
  rw [he θ hθ, he η hη, hρ θ, hρ η]

private theorem marked_signed_half_integral (F : ℝ → ℝ)
    {H T σ : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) (hσ : σ = 1 ∨ σ = -1) :
    (∫ x in -H..H, ({x : ℝ | σ*x ∈ Icc (0 : ℝ) T} : Set ℝ).indicator F x) =
      ∫ y in Icc (0 : ℝ) T, F (σ*y) := by
  let A : Set ℝ := {x : ℝ | σ*x ∈ Icc (0 : ℝ) T}
  have hHm : 0 ≤ H := hT.trans hTH
  have hAA : MeasurableSet A := measurableSet_Icc.preimage
    (continuous_const.mul continuous_id).measurable
  have hAH : A ⊆ Icc (-H) H := by
    intro x hx
    change 0 ≤ σ*x ∧ σ*x ≤ T at hx
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hx
      exact ⟨(neg_nonpos.mpr hHm).trans hx.1,hx.2.trans hTH⟩
    · simp only [neg_one_mul] at hx
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  change (∫ x in -H..H, A.indicator F x) = _
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr hHm).trans hHm),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hAA, inter_eq_right.mpr hAH]
  rcases hσ with rfl | rfl
  · have hA : A = Icc (0 : ℝ) T := by ext x; simp [A]
    rw [hA]
    simp only [one_mul]
  · have hA : A = Icc (-T) (0 : ℝ) := by
      ext x
      change ((0 ≤ (-1 : ℝ)*x ∧ (-1 : ℝ)*x ≤ T) ↔ (-T ≤ x ∧ x ≤ 0))
      simp only [neg_one_mul]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
    rw [hA]
    calc
      _ = ∫ y in -T..0, F y := by
        rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hT),integral_Icc_eq_integral_Ioc]
      _ = ∫ y in 0..T, F (-y) := by
        simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := T) F).symm
      _ = _ := by
        simp only [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc, neg_one_mul]

/-- Restrict the original conformal integral to one of the two literal
centred radial half-windows. The fourth-power multiplier is on the
physical side, and the same radial density as the signed Hardy estimate
is on the coordinate side. An open angular integral retains the source
measure; its two endpoints are null for integration, not for traces. -/
theorem integral_markedLogAnnulus_signed_half_original (upper : Bool) (node : ℝ)
    {R T σ : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (hT : 0 ≤ T) (hTR : T ≤ R/2) (hσ : σ = 1 ∨ σ = -1)
    (f : Point → ℝ) (hf : ContinuousOn f Floer.closedStrip) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R
    let x (z : Point) := R * (discNeckPhysicalClock upper node R z - 1/2)
    let A : Set Point := {z | σ * x z ∈ Icc (0 : ℝ) T}
    let t (y : ℝ) := 1/2 + σ*y/R
    (∫ z in discNeckPhysicalWindow upper node R ∩ A,
      markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4 * f z
        ∂faceConformalMeasure upper node ε) =
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ y in Icc (0 : ℝ) T,
        markedLogAnnulusDensity upper node R (t y,Real.pi/2) * f (p (t y,θ)) := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let x (z : Point) := R * (discNeckPhysicalClock upper node R z - 1/2)
  let A : Set Point := {z | σ * x z ∈ Icc (0 : ℝ) T}
  let B : Set Point := {q | σ * (R * (q.1 - 1/2)) ∈ Icc (0 : ℝ) T}
  let N := discNeckLogRectangle
  let D := markedLogAnnulusDensity upper node R
  let w (z : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node z)
  let M (q : Point) := (R * D q) * f (p q)
  let g (q : Point) := B.indicator (fun u ↦ f (p u)) q
  let t (y : ℝ) := 1/2 + σ*y/R
  let m := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  let n := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)
  have hN : MeasurableSet N := measurableSet_Ioo.prod measurableSet_Ioo
  have hWin : MeasurableSet (discNeckPhysicalWindow upper node R) :=
    discNeckPhysicalWindow_measurable upper node hR
  have hLog : Measurable (fun z : Point ↦ Real.log ‖sideCoordinate upper node z‖) :=
    Real.measurable_log.comp (sideCoordinate_contDiff upper node).continuous.measurable.norm
  have hClockM : Measurable (discNeckPhysicalClock upper node R) :=
    (Measurable.div_const hLog R).add_const 2
  have hAm : MeasurableSet A := measurableSet_Icc.preimage
    (measurable_const.mul (measurable_const.mul (hClockM.sub_const (1/2))))
  have hBm : MeasurableSet B := measurableSet_Icc.preimage
    (continuous_const.mul (continuous_const.mul (continuous_fst.sub continuous_const))).measurable
  have hRead (q : Point) (hq : q ∈ N) : p q ∈ A ↔ q ∈ B := by
    have hc : discNeckPhysicalClock upper node R (p q) = q.1 :=
      congrArg Prod.fst (discNeckLogPolar_inverseCoordinates upper node hR hq)
    change σ * (R * (discNeckPhysicalClock upper node R (p q) - 1/2)) ∈
      Icc (0 : ℝ) T ↔ σ * (R * (q.1 - 1/2)) ∈ Icc (0 : ℝ) T
    rw [hc]
  have hpush :
      (∫ z in discNeckPhysicalWindow upper node R ∩ A, w z ^ 4 * f z
        ∂faceConformalMeasure upper node ε) = ∫ q in N, B.indicator M q := by
    calc
      _ = ∫ z in discNeckPhysicalWindow upper node R, w z ^ 4 * A.indicator f z
          ∂faceConformalMeasure upper node ε := by
        rw [← setIntegral_indicator hAm]
        apply setIntegral_congr_fun hWin
        intro z _
        by_cases hz : z ∈ A
        · simp only [Set.indicator_of_mem hz]
        · simp only [Set.indicator_of_notMem hz,mul_zero]
      _ = ∫ q in N, (R * D q) * A.indicator f (p q) :=
        integral_markedLogAnnulusDensity_original upper node hR (A.indicator f)
      _ = _ := by
        apply setIntegral_congr_fun hN
        intro q hq
        have hmem := hRead q hq
        change R * D q * A.indicator f (p q) = B.indicator M q
        by_cases h : q ∈ B
        · rw [Set.indicator_of_mem (hmem.mpr h),Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (fun hz ↦ h (hmem.mp hz)),
            Set.indicator_of_notMem h,mul_zero]
  have hMK : ContinuousOn M K :=
    (continuousOn_const.mul (markedLogAnnulusDensity_continuous upper node R).continuousOn).mul
      (hf.comp (contDiff_discNeckLogPolar upper node R).continuous.continuousOn
        (discNeckLogPolar_mapsTo_closedStrip upper node hR))
  have hMN : Integrable M ((volume : Measure Point).restrict N) :=
    (hMK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hm : m.prod n = (volume : Measure Point).restrict N := by
    dsimp only [m,n,N]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,discNeckLogRectangle]
  have hInt : Integrable (B.indicator M) (m.prod n) := by
    rw [hm]
    exact hMN.indicator hBm
  change (∫ z in discNeckPhysicalWindow upper node R ∩ A, w z ^ 4 * f z
    ∂faceConformalMeasure upper node ε) = ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ y in Icc (0 : ℝ) T,
      D (t y,Real.pi/2) * f (p (t y,θ))
  rw [hpush, ← hm, integral_prod_symm (B.indicator M) hInt]
  change (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ s, B.indicator M (s,θ) ∂m) =
    ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ y in Icc (0 : ℝ) T,
      D (t y,Real.pi/2) * f (p (t y,θ))
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  let F (z : ℝ) := D (z/R+1/2,θ) * f (p (z/R+1/2,θ))
  let C : Set ℝ := {z | σ*z ∈ Icc (0 : ℝ) T}
  calc
    (∫ s, B.indicator M (s,θ) ∂m) =
        ∫ s in (0 : ℝ)..1, (R * D (s,θ)) * g (s,θ) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      change (∫ s in Ioo (0 : ℝ) 1, B.indicator M (s,θ)) = _
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      by_cases hs : (s,θ) ∈ B
      · simp only [M,g,Set.indicator_of_mem hs]
      · simp only [g,Set.indicator_of_notMem hs,mul_zero]
    _ = ∫ z in (-R/2)..(R/2), D (z/R+1/2,θ) * g (z/R+1/2,θ) :=
      integral_markedLogAnnulus_centered_slice upper node hR θ g
    _ = ∫ z in (-R/2)..(R/2), C.indicator F z := by
      apply intervalIntegral.integral_congr
      intro z _
      have hB (z : ℝ) : (z/R+1/2,θ) ∈ B ↔ z ∈ C := by
        change σ * (R * ((z/R+1/2)-1/2)) ∈ Icc (0 : ℝ) T ↔
          σ*z ∈ Icc (0 : ℝ) T
        have he : R * ((z/R+1/2)-1/2) = z := by
          rw [add_sub_cancel_right,mul_comm R,div_mul_cancel₀ _ hR.ne']
        rw [he]
      by_cases hz : z ∈ C
      · simp only [g,F,Set.indicator_of_mem hz,Set.indicator_of_mem ((hB z).mpr hz)]
      · simp only [g,Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun hb ↦ hz ((hB z).mp hb)),mul_zero]
    _ = ∫ y in Icc (0 : ℝ) T, F (σ*y) := by
      simpa only [C, neg_div] using marked_signed_half_integral F hT hTR hσ
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have hyb : -(R/2) ≤ σ*y ∧ σ*y ≤ R/2 := by
        rcases hσ with rfl | rfl
        · simp only [one_mul]
          exact ⟨by linarith [hy.1,hR],hy.2.trans hTR⟩
        · simp only [neg_one_mul]
          exact ⟨by linarith [hy.2],by linarith [hy.1,hR]⟩
      have hty : t y ∈ Icc (0 : ℝ) 1 := by
        have h₀ : -(1/2 : ℝ) ≤ σ*y/R := (le_div_iff₀ hR).2 (by linarith [hyb.1])
        have h₁ : σ*y/R ≤ (1/2 : ℝ) := (div_le_iff₀ hR).2 (by linarith [hyb.2])
        change 0 ≤ 1/2+σ*y/R ∧ 1/2+σ*y/R ≤ 1
        exact ⟨by linarith,by linarith⟩
      have hAngle := markedLogAnnulusDensity_equal_angle upper node hR hHead hty
        (Ioo_subset_Icc_self hθ)
        (show Real.pi/2 ∈ Icc (0 : ℝ) Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
      change D (σ*y/R+1/2,θ) * f (p (σ*y/R+1/2,θ)) = _
      rw [add_comm (σ*y/R) (1/2 : ℝ)]
      exact congrArg (fun a : ℝ ↦ a * f (p (t y,θ))) hAngle

private theorem marked_angleAverage_pow_four_le
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) Real.pi))
    (hPos : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 ≤ f θ) :
    (Real.pi⁻¹ * (∫ θ in Ioo (0 : ℝ) Real.pi, f θ)) ^ (4 : ℕ) ≤
      Real.pi⁻¹ * ∫ θ in Ioo (0 : ℝ) Real.pi, f θ ^ (4 : ℕ) := by
  let A := Ioo (0 : ℝ) Real.pi
  let μ : Measure ℝ := volume
  have hm : μ A = ENNReal.ofReal Real.pi := by
    change volume (Ioo (0 : ℝ) Real.pi) = _
    rw [Real.volume_Ioo,sub_zero]
  have hmr : μ.real A = Real.pi := by
    rw [measureReal_def,hm,ENNReal.toReal_ofReal Real.pi_pos.le]
  have h0 : μ A ≠ 0 := by
    rw [hm]
    exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  have ht : μ A ≠ ⊤ := by
    rw [hm]
    exact ENNReal.ofReal_ne_top
  have hA : ∀ᵐ θ ∂μ.restrict A, f θ ∈ Ici (0 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun θ hθ ↦
      hPos θ (Ioo_subset_Icc_self hθ)
  have hI : IntegrableOn f A μ :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI4 : IntegrableOn ((fun a : ℝ ↦ a ^ (4 : ℕ)) ∘ f) A μ :=
    ((hf.pow 4).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hPow (z : ℝ) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := Real.rpow_natCast z (4 : ℕ)
  have hC : ConvexOn ℝ (Ici (0 : ℝ)) (fun a : ℝ ↦ a ^ (4 : ℕ)) := by
    simpa only [hPow] using (_root_.convexOn_rpow (p := (4 : ℝ)) (by norm_num))
  have hj := hC.map_set_average_le
    ((continuous_id.pow 4).continuousOn) isClosed_Ici h0 ht hA hI hI4
  simp only [setAverage_eq, hmr, smul_eq_mul] at hj
  exact hj

/-- Fourth-power Jensen on the exact marked physical half-window. This
uses the actual original pullback and its angle-independent signed
density; the factor is the genuine inverse angular length. Only the
original closed-strip continuity and nonnegativity of the integrand
are required. -/
theorem integral_markedLogAnnulus_signed_average_fourth_le
    (upper : Bool) (node : ℝ) {R T σ : ℝ}
    (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (hT : 0 ≤ T) (hTR : T ≤ R/2) (hσ : σ = 1 ∨ σ = -1)
    (f : Point → ℝ) (hf : ContinuousOn f Floer.closedStrip)
    (hPos : ∀ z ∈ Floer.closedStrip, 0 ≤ f z) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R
    let x (z : Point) := R * (discNeckPhysicalClock upper node R z - 1/2)
    let A : Set Point := {z | σ * x z ∈ Icc (0 : ℝ) T}
    let t (y : ℝ) := 1/2 + σ*y/R
    let D (y : ℝ) := markedLogAnnulusDensity upper node R (t y,Real.pi/2)
    (∫ y in Icc (0 : ℝ) T, D y *
        (Real.pi⁻¹ * (∫ θ in Ioo (0 : ℝ) Real.pi, f (p (t y,θ)))) ^ (4 : ℕ)) ≤
      Real.pi⁻¹ * ∫ z in discNeckPhysicalWindow upper node R ∩ A,
        markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4 * (f z) ^ (4 : ℕ)
          ∂faceConformalMeasure upper node ε := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let x (z : Point) := R * (discNeckPhysicalClock upper node R z - 1/2)
  let A : Set Point := {z | σ * x z ∈ Icc (0 : ℝ) T}
  let t (y : ℝ) := 1/2 + σ*y/R
  let D (y : ℝ) := markedLogAnnulusDensity upper node R (t y,Real.pi/2)
  let Y := Icc (0 : ℝ) T
  let Θ := Ioo (0 : ℝ) Real.pi
  let Θc := Icc (0 : ℝ) Real.pi
  let m := (volume : Measure ℝ).restrict Y
  let n := (volume : Measure ℝ).restrict Θ
  let G (q : Point) := f (p (t q.1,q.2))
  let V (q : Point) := D q.1 * (G q) ^ (4 : ℕ)
  let L (y : ℝ) := D y * (Real.pi⁻¹ * ∫ θ, G (y,θ) ∂n) ^ (4 : ℕ)
  let U (y : ℝ) := Real.pi⁻¹ * ∫ θ, V (y,θ) ∂n
  have htime (y : ℝ) (hy : y ∈ Y) : t y ∈ Icc (0 : ℝ) 1 := by
    have hyb : -(R/2) ≤ σ*y ∧ σ*y ≤ R/2 := by
      rcases hσ with rfl | rfl
      · simp only [one_mul]
        exact ⟨by linarith [hy.1,hR],hy.2.trans hTR⟩
      · simp only [neg_one_mul]
        exact ⟨by linarith [hy.2],by linarith [hy.1,hR]⟩
    have h₀ : -(1/2 : ℝ) ≤ σ*y/R := (le_div_iff₀ hR).2 (by linarith [hyb.1])
    have h₁ : σ*y/R ≤ (1/2 : ℝ) := (div_le_iff₀ hR).2 (by linarith [hyb.2])
    change 0 ≤ 1/2+σ*y/R ∧ 1/2+σ*y/R ≤ 1
    exact ⟨by linarith,by linarith⟩
  have htc : Continuous t :=
    continuous_const.add ((continuous_const.mul continuous_id).div_const R)
  have hp := (contDiff_discNeckLogPolar upper node R).continuous
  have hD : Continuous D := (markedLogAnnulusDensity_continuous upper node R).comp
    (htc.prodMk continuous_const)
  have hD₀ (y : ℝ) : 0 ≤ D y := by
    dsimp only [D,markedLogAnnulusDensity]
    positivity
  have hMaps : MapsTo (fun q : Point ↦ p (t q.1,q.2)) (Y ×ˢ Θc) Floer.closedStrip := by
    intro q hq
    exact discNeckLogPolar_mapsTo_closedStrip upper node hR ⟨htime q.1 hq.1,hq.2⟩
  have hG : ContinuousOn G (Y ×ˢ Θc) :=
    hf.comp (hp.comp ((htc.comp continuous_fst).prodMk continuous_snd)).continuousOn hMaps
  have hGpos (q : Point) (hq : q ∈ Y ×ˢ Θc) : 0 ≤ G q :=
    hPos _ (hMaps hq)
  have hV : ContinuousOn V (Y ×ˢ Θc) :=
    (hD.comp continuous_fst).continuousOn.mul (hG.pow 4)
  have hprod :
      m.prod n = (volume : Measure Point).restrict (Y ×ˢ Θ) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hGInt : Integrable G (m.prod n) := by
    rw [hprod]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Subset.rfl) Ioo_subset_Icc_self)
  have hVInt : Integrable V (m.prod n) := by
    rw [hprod]
    exact (hV.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Subset.rfl) Ioo_subset_Icc_self)
  have hU : Integrable U m := hVInt.integral_prod_left.const_mul _
  have hLU (y : ℝ) (hy : y ∈ Y) : L y ≤ U y := by
    have hline : MapsTo (fun θ : ℝ ↦ (y,θ)) Θc (Y ×ˢ Θc) :=
      fun _ hθ ↦ ⟨hy,hθ⟩
    have hc : ContinuousOn (fun θ : ℝ ↦ G (y,θ)) Θc :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn hline
    have hh := marked_angleAverage_pow_four_le (fun θ ↦ G (y,θ)) hc
      (fun θ hθ ↦ hGpos (y,θ) ⟨hy,hθ⟩)
    calc
      _ ≤ D y * (Real.pi⁻¹ * ∫ θ, G (y,θ) ^ (4 : ℕ) ∂n) :=
        mul_le_mul_of_nonneg_left hh (hD₀ y)
      _ = _ := by
        change _ = Real.pi⁻¹ * ∫ θ, D y * G (y,θ) ^ (4 : ℕ) ∂n
        rw [integral_const_mul,mul_left_comm]
  have hLMeas : AEStronglyMeasurable L m := by
    exact hD.aestronglyMeasurable.mul
      ((hGInt.integral_prod_left.const_mul Real.pi⁻¹).aestronglyMeasurable.pow 4)
  have hL : Integrable L m :=
    hU.mono_nonneg hLMeas
      (ae_of_all _ fun y ↦ mul_nonneg (hD₀ y) (by positivity))
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hLU))
  have hFub :
      (∫ y, ∫ θ, V (y,θ) ∂n ∂m) = ∫ θ, ∫ y, V (y,θ) ∂m ∂n :=
    (integral_prod V hVInt).symm.trans (integral_prod_symm V hVInt)
  have hHalf :=
    integral_markedLogAnnulus_signed_half_original upper node hR hHead hT hTR hσ
      (fun z ↦ f z ^ (4 : ℕ)) (hf.pow 4)
  change (∫ y in Y, L y) ≤ Real.pi⁻¹ * ∫ z in discNeckPhysicalWindow upper node R ∩ A,
    markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4 * (f z) ^ (4 : ℕ)
      ∂faceConformalMeasure upper node ε
  calc
    _ ≤ ∫ y in Y, U y := setIntegral_mono_on hL hU measurableSet_Icc hLU
    _ = Real.pi⁻¹ * (∫ y, ∫ θ, V (y,θ) ∂n ∂m) := integral_const_mul _ _
    _ = Real.pi⁻¹ * (∫ θ, ∫ y, V (y,θ) ∂m ∂n) := congrArg (Real.pi⁻¹ * ·) hFub
    _ = _ := congrArg (Real.pi⁻¹ * ·) hHalf.symm


end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulusDensity_equal_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulusDensity_equal_angle

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_signed_half_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_signed_half_original

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_signed_average_fourth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_signed_average_fourth_le
