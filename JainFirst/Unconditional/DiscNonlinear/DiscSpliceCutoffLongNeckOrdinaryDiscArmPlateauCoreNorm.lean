module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLinear
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauPullback
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmPhysicalSpatialGerm
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDiscArmHardy

/-! Fixed-scale norm estimate on the original real smooth marked disc
generators. The cutoff is strictly supported in the signed Cayley
plateau. Its entire compact support contributes to the lower-order
term; only the genuine pullback term uses the plateau Jacobian.
No completion or transition estimate is asserted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μS" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jD" => surfaceJet compactDiscNorm Floer.closedDisc

private theorem oldDiscPlateauNorm_uniqueDiffOn :
    UniqueDiffOn ℝ (Floer.closedDisc : Set ℂ) := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

private theorem oldDiscPlateauNorm_fourth_lp {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {ν : Measure X} (b : Lp Y 4 ν) :
    (∫⁻ z, ENNReal.ofReal (‖b z‖ ^ 4) ∂ν) = ENNReal.ofReal (‖b‖ ^ 4) := by
  rw [markedPuncture_fourth_lintegral_eq_eLpNorm (Lp.aestronglyMeasurable b),
    ENNReal.ofReal_pow (norm_nonneg b), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top b)]

private theorem oldDiscPlateauNorm_fourth_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  calc
    _ ≤ (x + y) ^ 4 + (x - y) ^ 2 * (7*x^2 + 10*x*y + 7*y^2) :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (by nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg hx hy]))
    _ = _ := by ring

private theorem oldDiscPlateauNorm_fourth_three {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 4 ≤ 64 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  calc
    _ ≤ 8 * ((x+y)^4 + z^4) := oldDiscPlateauNorm_fourth_two (add_nonneg hx hy) hz
    _ ≤ 8 * (8*(x^4+y^4) + z^4) :=
      mul_le_mul_of_nonneg_left (add_le_add (oldDiscPlateauNorm_fourth_two hx hy) (le_refl (z^4))) (by norm_num)
    _ ≤ _ := by nlinarith [pow_nonneg hz 4]

/-- The old disc raw first jet uses the actual real basis `1,I`. -/
private theorem oldDiscPlateauNorm_fderiv_le {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (ξ : ℂ → Y) (w : ℂ) :
    ‖fderivWithin ℝ ξ Floer.closedDisc w‖ ≤ 2 * ‖jD ξ w‖ := by
  let D := fderivWithin ℝ ξ Floer.closedDisc w
  have hJ : jD ξ w = (ξ w,D 1,D Complex.I) := by
    simp [surfaceJet,compactDiscNorm,D]
  have h1 : ‖D 1‖ ≤ ‖jD ξ w‖ := by
    rw [hJ]
    exact (norm_fst_le (D 1,D Complex.I)).trans (norm_snd_le (ξ w,D 1,D Complex.I))
  have hI : ‖D Complex.I‖ ≤ ‖jD ξ w‖ := by
    rw [hJ]
    exact (norm_snd_le (D 1,D Complex.I)).trans (norm_snd_le (ξ w,D 1,D Complex.I))
  apply D.opNorm_le_bound (by positivity)
  intro z
  have hSplit : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  calc
    ‖D z‖ = ‖z.re • D 1 + z.im • D Complex.I‖ := by
      rw [← map_smul,← map_smul,← map_add,hSplit]
    _ ≤ ‖z.re • D 1‖ + ‖z.im • D Complex.I‖ := norm_add_le _ _
    _ ≤ ‖z‖ * ‖jD ξ w‖ + ‖z‖ * ‖jD ξ w‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul (Complex.abs_re_le_norm z) h1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm z) hI (norm_nonneg _) (norm_nonneg _))
    _ = (2 * ‖jD ξ w‖) * ‖z‖ := by ring

/-- Quantitative core of the bound. The old Lp elements and exact jets
are inputs, not comparison norms; `Γ` is produced below on the actual
original old section and its physical zero frame. -/
private theorem oldDiscPlateauNorm_of_frame {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (δ : ℝ) (q : Point → ℂ)
    (hqSm : ContDiffOn ℝ ∞ q Floer.closedStrip)
    (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
    (κ : Point → ℝ) (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (Γ : Point → Y →L[ℝ] Y) (hΓ : ContDiffOn ℝ ∞ Γ Floer.closedStrip)
    (Rnorm : ℝ) (hRnorm : 0 ≤ Rnorm) (P : ℝ) (hP : 0 ≤ P)
    (hPull : ∀ (dir : Point), dir = (1,0) ∨ dir = (0,1) → ∀ g : ℂ → ℝ≥0∞,
      (∫⁻ z in Floer.openStrip ∩ Function.support κ,
        ENNReal.ofReal ((‖κ z‖ * ‖fderivWithin ℝ q Floer.closedStrip z dir‖) ^ 4) * g (q z)) ≤
        ENNReal.ofReal P * ∫⁻ w in Floer.openDisc, g w) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ξ : ℂ → Y) (v : Lp (Y × Y × Y) 4 μD) (b : Lp (Y × Y × Y) 4 μS)
        (u : Point → Y),
        ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        ((v : ℂ → Y × Y × Y) =ᵐ[μD] jD ξ) →
        (∀ w ∈ Floer.closedDisc, ‖ξ w‖ ≤ Rnorm * ‖v‖) →
        EqOn u (fun z ↦ κ z • Γ z (ξ (q z))) Floer.closedStrip →
        ((b : Point → Y × Y × Y) =ᵐ[μS] stripJet δ u) →
        ‖b‖ ≤ C * ‖v‖ := by
  let K := tsupport κ ∩ Floer.closedStrip
  let H (z : Point) := κ z • Γ z
  let e (z : Point) := Real.exp (δ * |z.1|)
  have hKS : K ⊆ Floer.closedStrip := inter_subset_right
  have hS : IsClosed (Floer.closedStrip : Set Point) := isClosed_Icc.preimage continuous_snd
  have hO : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hOS : Floer.openStrip ⊆ Floer.closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hK : IsCompact K := hκc.inter_right hS
  have hKfin : μS K ≠ (∞ : ℝ≥0∞) :=
    ne_of_lt ((Measure.restrict_apply_le Floer.openStrip K).trans_lt hK.measure_lt_top)
  have hH : ContDiffOn ℝ ∞ H Floer.closedStrip := hκ.contDiffOn.smul hΓ
  let DH := fderivWithin ℝ H Floer.closedStrip
  have hDH := hH.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hKS)
  obtain ⟨M₁,hM₁⟩ := hK.exists_bound_of_continuousOn (hDH.mono hKS)
  obtain ⟨M₂,hM₂⟩ := hK.exists_bound_of_continuousOn (hΓ.continuousOn.mono hKS)
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  obtain ⟨M₃,hM₃⟩ := hK.exists_bound_of_continuousOn he.continuousOn
  let M := max 0 (max M₀ (max M₁ M₂))
  let E₀ := max 0 M₃
  let B := M * E₀
  have hM : 0 ≤ M := le_max_left _ _
  have hE : 0 ≤ E₀ := le_max_left _ _
  have hB : 0 ≤ B := mul_nonneg hM hE
  have hB0 (z : Point) (hz : z ∈ K) : ‖H z‖ ≤ M :=
    (hM₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB1 (z : Point) (hz : z ∈ K) : ‖DH z‖ ≤ M :=
    (hM₁ z hz).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB2 (z : Point) (hz : z ∈ K) : ‖Γ z‖ ≤ M :=
    (hM₂ z hz).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have heB (z : Point) (hz : z ∈ K) : e z ≤ E₀ := by
    have hp : 0 ≤ e z := (Real.exp_pos _).le
    exact (by simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using hM₃ z hz : e z ≤ M₃).trans
      (le_max_right _ _)
  let D := 64 * (2*B)^4
  let L := (μS K).toReal
  let C₀ := D * (L * Rnorm^4 + (P+P))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨1+C₀,by positivity,?_⟩
  intro ξ v b u hξ hVJet hR hRead hBJet
  let j := jD ξ
  let a := Rnorm * ‖v‖
  let g (w : ℂ) := ENNReal.ofReal (‖j w‖^4)
  let R (dir z : Point) := ‖κ z‖ * ‖fderivWithin ℝ q Floer.closedStrip z dir‖ * ‖j (q z)‖
  let T₀ : Point → ℝ≥0∞ := K.indicator (fun _ ↦ ENNReal.ofReal (a^4))
  let T (dir z : Point) := ENNReal.ofReal ((‖κ z‖ * ‖fderivWithin ℝ q Floer.closedStrip z dir‖)^4) * g (q z)
  let u₀ (z : Point) := H z (ξ (q z))
  have hu : EqOn u u₀ Floer.closedStrip := by
    intro z hz
    simpa only [u₀,H,smul_apply] using hRead hz
  have ha : 0 ≤ a := mul_nonneg hRnorm (norm_nonneg _)
  have hRz (dir z : Point) : 0 ≤ R dir z := by dsimp [R]; positivity
  have hT (dir z : Point) : ENNReal.ofReal ((R dir z)^4) = T dir z := by
    dsimp only [R,T,g]
    rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) 4)]
  have hPoint (z : Point) (hz : z ∈ Floer.openStrip) :
      ENNReal.ofReal (‖stripJet δ u z‖ ^ 4) ≤
        ENNReal.ofReal D * (T₀ z + T (1,0) z + T (0,1) z) := by
    have hzS := hOS hz
    by_cases hzK : z ∈ K
    · have hX : ‖ξ (q z)‖ ≤ a := hR (q z) (hq hzS)
      have huVal : ‖u z‖ ≤ M*a := by
        rw [hu hzS]
        exact ((H z).le_opNorm _).trans (mul_le_mul (hB0 z hzK) hX (norm_nonneg _) hM)
      have hQd := ((hqSm.differentiableOn (by simp)) z hzS).hasFDerivWithinAt
      have hXd := (((hξ.differentiableOn (by simp)) (q z) (hq hzS)).hasFDerivWithinAt).comp z hQd hq
      have hHd := ((hH.differentiableOn (by simp)) z hzS).hasFDerivWithinAt
      have hd := (hHd.clm_apply hXd).fderivWithin (uniqueDiffOn_closedStrip z hzS)
      simp only [Function.comp_apply] at hd
      have hDir (dir : Point) (hdir : ‖dir‖ = 1) :
          ‖fderivWithin ℝ u Floer.closedStrip z dir‖ ≤ M * (a+2*R dir z) := by
        rw [fderivWithin_congr' hu hzS]
        change ‖fderivWithin ℝ (fun y ↦ H y (ξ (q y))) Floer.closedStrip z dir‖ ≤ _
        rw [hd]
        simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
        have hMain :
            ‖H z (fderivWithin ℝ ξ Floer.closedDisc (q z)
              (fderivWithin ℝ q Floer.closedStrip z dir))‖ ≤ M * (2*R dir z) := by
          simp only [H,smul_apply,norm_smul]
          calc
            _ ≤ ‖κ z‖ * (M * ((2*‖j (q z)‖) * ‖fderivWithin ℝ q Floer.closedStrip z dir‖)) := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact ((Γ z).le_opNorm _).trans
                (mul_le_mul (hB2 z hzK)
                  (((fderivWithin ℝ ξ Floer.closedDisc (q z)).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (oldDiscPlateauNorm_fderiv_le ξ (q z)) (norm_nonneg _)))
                  (norm_nonneg _) hM)
            _ = _ := by dsimp only [R]; ring
        have hTail : ‖DH z dir (ξ (q z))‖ ≤ M*a := by
          apply ((DH z dir).le_opNorm _).trans
          refine mul_le_mul ?_ hX (norm_nonneg _) hM
          calc
            ‖DH z dir‖ ≤ ‖DH z‖ * ‖dir‖ := (DH z).le_opNorm _
            _ ≤ M := by rw [hdir,mul_one]; exact hB1 z hzK
        exact (norm_add_le _ _).trans (by rw [mul_add,add_comm (M*a)]; exact add_le_add hMain hTail)
      have hRaw :
          ‖(u z,fderivWithin ℝ u Floer.closedStrip z (1,0),
            fderivWithin ℝ u Floer.closedStrip z (0,1))‖ ≤
            M*(2*(a+R (1,0) z+R (0,1) z)) := by
        simp only [Prod.norm_def,max_le_iff]
        refine ⟨huVal.trans ?_,(hDir (1,0) (by simp [Prod.norm_def])).trans ?_,
          (hDir (0,1) (by simp [Prod.norm_def])).trans ?_⟩ <;>
          apply mul_le_mul_of_nonneg_left _ hM <;>
          linarith [hRz (1,0) z,hRz (0,1) z]
      have hWeighted :
          ‖stripJet δ u z‖ ≤ (2*B)*(a+R (1,0) z+R (0,1) z) := by
        simp only [stripJet,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        change e z * _ ≤ _
        exact (mul_le_mul (heB z hzK) hRaw (norm_nonneg _) hE).trans_eq (by dsimp only [B]; ring)
      have hFourth : ‖stripJet δ u z‖ ^ 4 ≤
          (2*B)^4 * (64*(a^4+R (1,0) z ^4+R (0,1) z ^4)) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hWeighted 4).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (oldDiscPlateauNorm_fourth_three ha (hRz _ _) (hRz _ _))
          (pow_nonneg (by positivity : 0 ≤ 2*B) 4)
      refine (ENNReal.ofReal_le_ofReal hFourth).trans_eq ?_
      rw [show (2*B)^4 * (64*(a^4+R (1,0) z ^4+R (0,1) z ^4)) =
          D*(a^4+R (1,0) z ^4+R (0,1) z ^4) by dsimp only [D]; ring,
        ENNReal.ofReal_mul hD,ENNReal.ofReal_add
          (add_nonneg (pow_nonneg ha 4) (pow_nonneg (hRz _ _) 4)) (pow_nonneg (hRz _ _) 4),
        ENNReal.ofReal_add (pow_nonneg ha 4) (pow_nonneg (hRz _ _) 4),hT,hT]
      simp only [T₀,Set.indicator_of_mem hzK]
    · have hzK' : z ∉ tsupport κ := fun h ↦ hzK ⟨h,hzS⟩
      have hSupp : Function.support u₀ ⊆ Function.support κ := by
        intro y hy
        by_contra hn
        exact hy (by simp [u₀,H,notMem_support.mp hn])
      have hSupport : tsupport u₀ ⊆ tsupport κ := closure_mono hSupp
      have hn : z ∉ tsupport u₀ := fun hp ↦ hzK' (hSupport hp)
      have hv0 : u₀ z = 0 := notMem_support.mp (fun hp ↦ hn (subset_closure hp))
      have hd0 : fderivWithin ℝ u₀ Floer.closedStrip z = 0 :=
        (HasFDerivWithinAt.of_notMem_tsupport ℝ hn).fderivWithin (uniqueDiffOn_closedStrip z hzS)
      simp only [stripJet,hu hzS,fderivWithin_congr' hu hzS,hv0,hd0,zero_apply]
      change ENNReal.ofReal (‖e z • (0 : Y × Y × Y)‖ ^ 4) ≤ _
      simp
  have hΞd := hξ.continuousOn_fderivWithin oldDiscPlateauNorm_uniqueDiffOn (by simp)
  have hJ₁ : ContinuousOn (fun w ↦ fderivWithin ℝ ξ Floer.closedDisc w 1)
      Floer.closedDisc := hΞd.clm_apply continuousOn_const
  have hJI : ContinuousOn (fun w ↦ fderivWithin ℝ ξ Floer.closedDisc w Complex.I)
      Floer.closedDisc := hΞd.clm_apply continuousOn_const
  have hJc : ContinuousOn j Floer.closedDisc := by
    change ContinuousOn (fun w : ℂ ↦ (1 : ℝ) •
      (ξ w, fderivWithin ℝ ξ Floer.closedDisc w 1,
        fderivWithin ℝ ξ Floer.closedDisc w Complex.I)) Floer.closedDisc
    simpa only [one_smul] using hξ.continuousOn.prodMk (hJ₁.prodMk hJI)
  have hQdc := hqSm.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  have hTm (dir : Point) : AEMeasurable (T dir) μS := by
    have hd : ContinuousOn (fun z ↦ ‖fderivWithin ℝ q Floer.closedStrip z dir‖)
        Floer.closedStrip := (hQdc.clm_apply continuousOn_const).norm
    have hMain := ((hκ.continuous.continuousOn.norm.mul hd).pow 4).mono hOS
    have hOld := (((hJc.comp hqSm.continuousOn hq).norm).pow 4).mono hOS
    exact (hMain.aemeasurable hO.measurableSet).ennreal_ofReal.mul
      (hOld.aemeasurable hO.measurableSet).ennreal_ofReal
  have hT₀m : Measurable T₀ := measurable_const.indicator hK.measurableSet
  have hμD : μD = (volume : Measure ℂ).restrict Floer.openDisc := by
    change ((volume : Measure ℂ).withDensity 1).restrict Floer.openDisc = _
    rw [MeasureTheory.withDensity_one]
  have hg : (∫⁻ w in Floer.openDisc, g w) = ENNReal.ofReal (‖v‖ ^ 4) := by
    rw [← hμD,← oldDiscPlateauNorm_fourth_lp v]
    apply lintegral_congr_ae
    filter_upwards [hVJet] with w hw
    simp only [g,j,hw]
  have hT₀ : (∫⁻ z, T₀ z ∂μS) = ENNReal.ofReal L * ENNReal.ofReal (a^4) := by
    change (∫⁻ z, K.indicator (fun _ ↦ ENNReal.ofReal (a^4)) z ∂μS) = _
    rw [lintegral_indicator_const hK.measurableSet,ENNReal.ofReal_toReal hKfin,mul_comm]
  have hN : MeasurableSet (Function.support κ) :=
    (isClosed_singleton.isOpen_compl.preimage hκ.continuous).measurableSet
  have hTi (dir : Point) (hi : dir = (1,0) ∨ dir = (0,1)) :
      (∫⁻ z, T dir z ∂μS) ≤ ENNReal.ofReal P * ENNReal.ofReal (‖v‖^4) := by
    have hEq : T dir =ᵐ[μS] (Function.support κ).indicator (T dir) := by
      apply ae_of_all
      intro z
      by_cases hz : z ∈ Function.support κ
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        simp [T,notMem_support.mp hz]
    rw [lintegral_congr_ae hEq,lintegral_indicator hN,Measure.restrict_restrict hN,inter_comm,← hg]
    exact hPull dir hi g
  have hIntegral :
      ENNReal.ofReal (‖b‖^4) ≤ ENNReal.ofReal (C₀ * ‖v‖^4) := by
    rw [← oldDiscPlateauNorm_fourth_lp b]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal D * (T₀ z + T (1,0) z + T (0,1) z) ∂μS := by
        apply lintegral_mono_ae
        filter_upwards [hBJet,Floer.openStrip_ae] with z hz hzO
        rw [hz]
        exact hPoint z hzO
      _ = ENNReal.ofReal D * ((∫⁻ z, T₀ z ∂μS) + (∫⁻ z, T (1,0) z ∂μS) +
          (∫⁻ z, T (0,1) z ∂μS)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hTm (0,1)),lintegral_add_left hT₀m]
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal L * ENNReal.ofReal (a^4) +
          ENNReal.ofReal P * ENNReal.ofReal (‖v‖^4) + ENNReal.ofReal P * ENNReal.ofReal (‖v‖^4)) := by
        rw [hT₀]
        gcongr
        · exact hTi (1,0) (Or.inl rfl)
        · exact hTi (0,1) (Or.inr rfl)
      _ = _ := by
        have hN : 0 ≤ ‖v‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
        have hTerm : C₀*‖v‖^4 = D*(L*a^4 + P*‖v‖^4 + P*‖v‖^4) := by
          dsimp only [C₀,a]
          ring
        rw [hTerm,ENNReal.ofReal_mul hD,ENNReal.ofReal_add
          (add_nonneg (mul_nonneg hL (pow_nonneg ha 4)) (mul_nonneg hP hN)) (mul_nonneg hP hN),
          ENNReal.ofReal_add (mul_nonneg hL (pow_nonneg ha 4)) (mul_nonneg hP hN),
          ENNReal.ofReal_mul hL,ENNReal.ofReal_mul hP]
  have hPow : ‖b‖^4 ≤ C₀ * ‖v‖^4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hIntegral
  have hC : C₀ ≤ (1+C₀)^4 := by
    calc
      _ ≤ 1+C₀ := by linarith
      _ ≤ _ := by
        simpa only [pow_one] using pow_le_pow_right₀
          (show (1:ℝ) ≤ 1+C₀ by linarith) (by norm_num : (1:ℕ) ≤ 4)
  have hPow' : ‖b‖^4 ≤ ((1+C₀) * ‖v‖)^4 := by
    rw [mul_pow]
    exact hPow.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg _) 4))
  by_contra! hn
  exact (not_lt_of_ge hPow') (pow_lt_pow_left₀ hn (by positivity) (by norm_num : (4:ℕ) ≠ 0))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)
  (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))
  (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "side" => c.2.1
local notation "q" => ordinaryMarkedDiscArmSource s c f node ε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "CoreD" => ordinaryDiscArmSmoothGenerators planesD
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

/-- The literal held-scale core-linear map is bounded with the actual
old and retained raw norms. The argument accepts the same original
marked-source witness used by the smooth-core map, rather than
choosing another automorphism. The support inclusion is strictly
inside the actual plateau. -/
theorem exists_ordinaryMarkedDiscArm_plateau_core_norm_of_source
    (hGeom : GraphDiscPhysicalGeometry Bside
      (ordinaryMarkedDiscArmCastSupport (ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side) S))
    (hDomains : W.PhysicalDomains)
    (hqSm : ContDiffOn ℝ ∞ q Floer.closedStrip)
    (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
    (hOld : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)))
      (stripMap ((Qₓ).map 0)) Floer.closedStrip)
    (κ : Point → ℝ) (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκCore : Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 8})
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
    (hR : ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
      (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD] jD ξ → ∀ w : Floer.closedDisc, R v w = ξ w)
    (U : CoreD →ₗ[ℝ] StripW1p δ (Qₓ).native.chart.planes 4)
    (hU : ∀ v : CoreD,
      ((U v).val : Point → Fibre × Fibre × Fibre) =ᵐ[μS]
        stripJet δ (ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : CoreD, ‖U v‖ ≤ C * ‖v‖ := by
  let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
  have hCentre : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (S.map 0 (q z)))
      (stripMap ((Qₓ).map 0)) Floer.closedStrip := fun z hz ↦ by
    change chordFlow (P.data s) (sideTime side) z.2 (S.map 0 (q z)) = stripMap ((Qₓ).map 0) z
    rw [S.map_zero]
    exact hOld hz
  obtain ⟨A,hA,hPhys⟩ := exists_ordinaryDiscArm_physical_oldTube_ambientFrame
    W s c old S f node ε hε hGeom hDomains hqSm hq hCentre
  obtain ⟨hL,hFrame⟩ := ordinaryMeasured_markedTail_zeroFrame_readback W s c node ε hε hDomains
  let Γ (z : Point) := (L z).comp (A z)
  have hΓ : ContDiffOn ℝ ∞ Γ Floer.closedStrip := hL.clm_comp hA
  obtain ⟨P₀,hP₀,hPull⟩ := exists_ordinaryMarkedDiscArm_plateau_pullback_fourth s c f node ε hε
    κ hκ.continuous hκc hκCore
  obtain ⟨C,hC,hBound⟩ :=
    oldDiscPlateauNorm_of_frame δ q hqSm hq κ hκ hκc Γ hΓ ‖R‖ (ContinuousLinearMap.opNorm_nonneg R) P₀ hP₀ hPull
  refine ⟨C,hC,?_⟩
  intro v
  obtain ⟨ξ,hξ,_,_,hξj⟩ := v.property
  let u := ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val
  have hRBound (w : ℂ) (hw : w ∈ Floer.closedDisc) : ‖ξ w‖ ≤ ‖R‖ * ‖v.val.val‖ := by
    rw [← hR ξ v.val hξ hξj ⟨w,hw⟩]
    exact (ContinuousMap.norm_coe_le_norm (R v.val) ⟨w,hw⟩).trans (R.le_opNorm _)
  have hRead : EqOn u (fun z ↦ κ z • Γ z (ξ (q z))) Floer.closedStrip := by
    intro z hz
    have hv : R v.val ⟨q z,hq hz⟩ = ξ (q z) := hR ξ v.val hξ hξj ⟨q z,hq hz⟩
    simp only [u,ordinaryMarkedDiscArmCoreValue,dite_eq_left hz]
    rw [hv]
    change κ z • ((Qₓ).frame 0 z)
        (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z) = _
    exact congrArg (κ z • ·) ((hFrame z hz (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z)).trans
      (congrArg (L z) (hPhys ξ v.val hξ hξj hz)).symm)
  exact hBound ξ v.val.val (U v).val u hξ hξj hRBound hRead (hU v)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_norm_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_norm_of_source
