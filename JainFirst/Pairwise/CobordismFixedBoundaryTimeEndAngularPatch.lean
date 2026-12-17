module

public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exact angular localization on the actual native strip domain

Each transverse bump is an exact multiplier on the literal completed
three-jet domain, preserving its original two boundary planes. On a
patch where the actual time coefficient is sufficiently close to one
compatible constant coefficient, the native constant inverse absorbs
the entire principal defect. The remaining commutator is controlled by
the value alone.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩



private theorem fixedBoundary_timeCutoff_derivative_map
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (z : Point) :
    let A (w : Point) : Endo := φ w.2 • ContinuousLinearMap.id ℝ V
    fderiv ℝ A z (1, 0) = 0 ∧
      fderiv ℝ A z (0, 1) = deriv φ z.2 • ContinuousLinearMap.id ℝ V := by
  have h := (((hφ.differentiable one_ne_zero z.2).hasDerivAt.hasFDerivAt).comp z hasFDerivAt_snd).smul
    (hasFDerivAt_const (ContinuousLinearMap.id ℝ V) z)
  have he : (φ ∘ (Prod.snd : Point → ℝ)) • (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) =
      (fun w : Point ↦ φ w.2 • ContinuousLinearMap.id ℝ V) := rfl
  have hs := DFunLike.congr_fun h.fderiv (1, 0)
  have ht := DFunLike.congr_fun h.fderiv (0, 1)
  rw [he] at hs ht
  exact ⟨by simpa using hs, by simpa using ht⟩

/-- The actual native angular multiplier and its exact first-jet product rule. -/
theorem exists_cobordismFixedBoundary_timeEndAngularMultiplier
    (P : Planes) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφran : range φ ⊆ Icc (0 : ℝ) 1) :
    ∃ B ≥ (0 : ℝ), ∃ F : StripFibreMap P P,
      (∀ t, ‖deriv φ t‖ ≤ B) ∧
      (∀ (δ : ℝ) (x : StripW1p δ P 4), (F.sourceMap δ 4 x).val =ᵐ[ν]
        fun z ↦ (φ z.2 • (x.val z).1, φ z.2 • (x.val z).2.1,
          φ z.2 • (x.val z).2.2 + deriv φ z.2 • (x.val z).1)) := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hdφ : Continuous (deriv φ) := hφ₁.continuous_deriv_one
  have hdc : HasCompactSupport (deriv φ) := hφc.deriv
  obtain ⟨k, hk⟩ := hdφ.bounded_above_of_compact_support hdc
  let B := max k 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBound (t : ℝ) : ‖deriv φ t‖ ≤ B := (hk t).trans (le_max_left _ _)
  let χ (z : Point) := φ z.2
  have hχ : ContDiff ℝ ∞ χ := hφ.comp contDiff_snd
  have hχD (z : Point) : ‖fderiv ℝ χ z‖ ≤ B := by
    have h := (hφ₁.differentiable one_ne_zero z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd
    change ‖fderiv ℝ (φ ∘ (Prod.snd : Point → ℝ)) z‖ ≤ B
    rw [h.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro w
    change ‖w.2 • deriv φ z.2‖ ≤ B * ‖w‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul (norm_snd_le w) (hBound z.2) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨F, hF, -⟩ := exists_stripFibreMap_cutoff_uniform P P isOpen_univ χ hχ
    (subset_univ (tsupport χ)) (fun _ ↦ ContinuousLinearMap.id ℝ V) contDiffOn_const
    (fun s ↦ ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩)
    (B := 1) (C := 0) (k := B) zero_le_one le_rfl hB
    (fun z _ ↦ by
      have hr := hφran (mem_range_self z.2)
      rw [show χ z = φ z.2 from rfl, abs_of_nonneg hr.1]
      exact hr.2) (fun z _ ↦ hχD z)
    (fun _ _ ↦ ContinuousLinearMap.norm_id_le) (fun z _ ↦ by
      have h := fderiv_const_apply (𝕜 := ℝ) (x := z) (ContinuousLinearMap.id ℝ V)
      rw [h]
      exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (E := Point) (F := Endo)).le)
  refine ⟨B, hB, F, hBound, fun δ x ↦ ?_⟩
  filter_upwards [stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound δ P P F.mapsPlanes 4 x] with z hz
  change (F.sourceMap δ 4 x).val z = _ at hz
  rw [hz, stripFibreJetField_apply, hF]
  change (_, _ + fderiv ℝ (fun w : Point ↦ φ w.2 • ContinuousLinearMap.id ℝ V) z (1, 0) _,
    _ + fderiv ℝ (fun w : Point ↦ φ w.2 • ContinuousLinearMap.id ℝ V) z (0, 1) _) = _
  rcases fixedBoundary_timeCutoff_derivative_map (V := V) hφ₁ z with ⟨hs, ht⟩
  rw [hs, ht]
  simp [χ]

private theorem fixedBoundary_timeEnd_norm_lp_le_three {A B C D : Type}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C] [NormedAddCommGroup D]
    {f : Lp A 4 ν} {g : Lp B 4 ν} {h : Lp C 4 ν} {k : Lp D 4 ν}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPt : ∀ᵐ z ∂ν, ‖f z‖ ≤ ‖g z‖ + a * ‖h z‖ + b * ‖k z‖) :
    ‖f‖ ≤ ‖g‖ + a * ‖h‖ + b * ‖k‖ := by
  let g' := Lp.normLp g
  let h' := a • Lp.normLp h
  let k' := b • Lp.normLp k
  have hRaw : ‖f‖ ≤ ‖(g' + h') + k'‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hPt, Lp.coeFn_add (g' + h') k', Lp.coeFn_add g' h',
      Lp.coeFn_normLp g, Lp.coeFn_normLp h, Lp.coeFn_normLp k,
      Lp.coeFn_smul a (Lp.normLp h), Lp.coeFn_smul b (Lp.normLp k)]
      with z hPt hAll hSum hg hh hk ha' hb'
    rw [hAll, Pi.add_apply, hSum, Pi.add_apply]
    change ‖f z‖ ≤ ‖Lp.normLp g z + (a • Lp.normLp h) z + (b • Lp.normLp k) z‖
    rw [ha', Pi.smul_apply, hb', Pi.smul_apply, hg, hh, hk,
      smul_eq_mul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact hPt
  refine hRaw.trans ((norm_add_le _ _).trans ((add_le_add (norm_add_le g' h') (le_rfl (a := ‖k'‖))).trans_eq ?_))
  dsimp only [g', h', k']
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    Lp.norm_normLp, Lp.norm_normLp, Lp.norm_normLp]

/-- One compact angular patch of a nonautonomous end has a uniform native
W¹,⁴ estimate up to the value norm. The constant inverse is used only for the
frozen model at the centre, not for the actual time path. -/
theorem cobordismFixedBoundary_timeEndAngularPatch_norm_le
    (P : Planes) (J₀ : Endo) (J : ℝ → Endo)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2)
    {C : ℝ} (hC : 0 < C)
    (hInv : ∀ x : StripW1p 0 P 4, ‖x‖ ≤ C * ‖stripConstantPrincipal J₀ 0 P 4 x‖)
    (φ : ℝ → ℝ) (hφran : range φ ⊆ Icc (0 : ℝ) 1)
    {B : ℝ} (hB : 0 ≤ B) (hφD : ∀ t, ‖deriv φ t‖ ≤ B)
    (hClose : ∀ t ∈ tsupport φ, t ∈ Ioo (0 : ℝ) 1 → ‖J₀ - J t‖ ≤ (2 * C)⁻¹)
    (F : StripFibreMap P P)
    (hF : ∀ x : StripW1p 0 P 4, (F.sourceMap 0 4 x).val =ᵐ[ν]
      fun z ↦ (φ z.2 • (x.val z).1, φ z.2 • (x.val z).2.1,
        φ z.2 • (x.val z).2.2 + deriv φ z.2 • (x.val z).1))
    (x : StripW1p 0 P 4) :
    ‖F.sourceMap 0 4 x‖ ≤ 2 * C * (‖stripJetOperator 0 P 4 M x‖ +
      ((‖J₀‖ + (2 * C)⁻¹) * B) * ‖stripGrowingValueL 0 P 4 x‖) := by
  let y := F.sourceMap 0 4 x
  let D := stripJetOperator 0 P 4 M
  let D₀ := stripConstantPrincipal J₀ 0 P 4
  let v := stripGrowingValueL 0 P 4 x
  let ε := (2 * C)⁻¹
  let A := (‖J₀‖ + ε) * B
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hSmall : C * ε = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hP : ∀ᵐ z ∂ν, ‖D₀ y z‖ ≤ ‖D x z‖ + ε * ‖y.val z‖ + A * ‖v z‖ := by
    filter_upwards [stripConstantPrincipal_ae J₀ 0 P 4 y, stripJetOperator_ae 0 P 4 M x,
      hM, hF x, stripGrowingValueL_ae 0 P 4 x, Floer.openStrip_ae]
      with z h₀ h₁ hCoeff hy hv hz
    change D₀ y z = (y.val z).2.1 + J₀ (y.val z).2.2 at h₀
    change D x z = M z (x.val z) at h₁
    change y.val z = _ at hy
    change v z = _ at hv
    by_cases hφz : z.2 ∈ tsupport φ
    · have hJ' := hClose z.2 hφz hz
      have hJBound : ‖J z.2‖ ≤ ‖J₀‖ + ε := by
        have H := norm_sub_le J₀ (J₀ - J z.2)
        rw [sub_sub_cancel] at H
        exact H.trans (add_le_add le_rfl hJ')
      have hDefect : D₀ y z = φ z.2 • D x z + (J₀ - J z.2) (y.val z).2.2 +
          deriv φ z.2 • J z.2 (v z) := by
        rw [h₀, h₁, hCoeff, hv, hy]
        simp only [sub_apply, map_add, map_smul, smul_add, smul_sub]
        abel
      have hφle : ‖φ z.2‖ ≤ 1 := by
        have h := hφran (mem_range_self z.2)
        simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
      rw [hDefect]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · refine add_le_add ?_ ?_
        · rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) hφle
        · exact (((J₀ - J z.2).le_opNorm _).trans (mul_le_mul hJ'
            ((norm_snd_le (y.val z).2).trans (norm_snd_le (y.val z))) (norm_nonneg _) hε.le))
      · rw [norm_smul, show A = B * (‖J₀‖ + ε) by simp only [A, mul_comm], mul_assoc]
        exact mul_le_mul (hφD z.2) (((J z.2).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hJBound (norm_nonneg _))) (norm_nonneg _) hB
    · have hφ0 := image_eq_zero_of_notMem_tsupport hφz
      have hφ' : deriv φ z.2 = 0 := deriv_of_notMem_tsupport hφz
      rw [h₀, hy, hφ0, hφ']
      simp only [zero_smul, add_zero, map_zero, norm_zero]
      positivity
  have hE := fixedBoundary_timeEnd_norm_lp_le_three hε.le hA₀ hP
  have hEst := (hInv y).trans (mul_le_mul_of_nonneg_left hE hC.le)
  change ‖y‖ ≤ C * (‖D x‖ + ε * ‖y‖ + A * ‖v‖) at hEst
  change ‖y‖ ≤ 2 * C * (‖D x‖ + A * ‖v‖)
  nlinarith only [hEst, congrArg (fun c : ℝ ↦ c * ‖y‖) hSmall]

end JainFirst.Pairwise
