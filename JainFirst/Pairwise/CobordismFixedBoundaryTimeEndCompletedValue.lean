module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFourValue
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import JainFirst.Native.StripAnalysis.Rellich
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockCEnergy
import all JainFirst.Native.StripAnalysis.Rellich
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The time-end L⁴ value bound on the actual native completion

Finite sums of original compact smooth core jets admit genuine `C²`
representatives with the given two edge values. The pure L⁴ value
coercivity thus holds on the native dense span, then on its actual
closure, with the original jet multiplication as the equation map.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.Slice.Block
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => stdComplexLineReal
local notation "dt" => stdComplexLineImag
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩



private def fixedBoundary_timeEndTestJet (u : Point → V) (z : Point) : Jet :=
  (u z, fderiv ℝ u z ds, fderiv ℝ u z dt)

private def fixedBoundary_timeEndRepresented (L₀ L₁ : Submodule ℝ V) : Submodule ℝ (Lp Jet 4 ν) where
  carrier := {x | ∃ u : Point → V, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
    (∀ s, u (s, 0) ∈ L₀) ∧ (∀ s, u (s, 1) ∈ L₁) ∧
    (x : Point → Jet) =ᵐ[ν] fixedBoundary_timeEndTestJet u}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ ↦ L₀.zero_mem,
      fun _ ↦ L₁.zero_mem, ?_⟩
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall (fun z ↦ by
      simpa [fixedBoundary_timeEndTestJet] using (show (0 : Jet) = (0, 0, 0) from rfl)))
  add_mem' := by
    rintro x y ⟨u, hu, huc, hu₀, hu₁, huAE⟩ ⟨v, hv, hvc, hv₀, hv₁, hvAE⟩
    refine ⟨u + v, hu.add hv, huc.add hvc, fun s ↦ L₀.add_mem (hu₀ s) (hv₀ s),
      fun s ↦ L₁.add_mem (hu₁ s) (hv₁ s), ?_⟩
    filter_upwards [Lp.coeFn_add x y, huAE, hvAE] with z hA hU hV
    have H := ((hu.differentiable (by norm_num) z).hasFDerivAt.add
      (hv.differentiable (by norm_num) z).hasFDerivAt).fderiv
    rw [hA, Pi.add_apply, hU, hV]
    simp only [fixedBoundary_timeEndTestJet, H, Pi.add_apply, add_apply, Prod.mk_add_mk]
  smul_mem' := by
    rintro a x ⟨u, hu, huc, hu₀, hu₁, huAE⟩
    refine ⟨a • u, hu.const_smul a, huc.smul_left, fun s ↦ L₀.smul_mem a (hu₀ s),
      fun s ↦ L₁.smul_mem a (hu₁ s), ?_⟩
    filter_upwards [Lp.coeFn_smul a x, huAE] with z hA hU
    have H := ((hu.differentiable (by norm_num) z).hasFDerivAt.const_smul a).fderiv
    rw [hA, Pi.smul_apply, hU]
    simp only [fixedBoundary_timeEndTestJet, H, Pi.smul_apply, smul_apply, Prod.smul_mk]

private theorem fixedBoundary_timeEnd_core_subset_represented (L₀ L₁ : Submodule ℝ V) :
    stripCore 0 (fun side (_ : ℝ) ↦ if side = true then L₁ else L₀) 4 ⊆
      fixedBoundary_timeEndRepresented L₀ L₁ := by
  intro x hx
  obtain ⟨u, hu, huc, hb, hAE⟩ := exists_stripCore_contDiff_two_representative 0 _ 4 x hx
  refine ⟨u, hu, huc, (fun s ↦ by simpa using (hb s).1), (fun s ↦ by simpa using (hb s).2), ?_⟩
  filter_upwards [hAE, Floer.openStrip_ae] with z hU hz
  rw [hU]
  simp only [stripJet, zero_mul, Real.exp_zero, one_smul,
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), fixedBoundary_timeEndTestJet,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

private theorem fixedBoundary_timeEnd_norm_four_eq_integral {W : Type} [NormedAddCommGroup W]
    (f : Lp W 4 ν) (g : Point → W) (h : f =ᵐ[ν] g) :
    ‖f‖ ^ 4 = ∫ z in S, ‖g z‖ ^ 4 := by
  have pow4 (r : ℝ) : r ^ (4 : ℝ) = r ^ (4 : ℕ) := by
    change r ^ ((4 : ℕ) : ℝ) = _
    exact Real.rpow_natCast r 4
  have hNorm : (∫ z, ‖f z‖ ^ 4 ∂ν) = ‖f‖ ^ 4 := by
    have H := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f
    simp_rw [ENNReal.toReal_ofNat, pow4] at H
    exact H
  rw [← hNorm]
  have he : (∫ z, ‖f z‖ ^ 4 ∂ν) = ∫ z, ‖g z‖ ^ 4 ∂ν :=
    integral_congr_ae (h.mono (fun z hz ↦ by change ‖f z‖ ^ 4 = ‖g z‖ ^ 4; rw [hz]))
  rw [he, restrict_openStrip_eq_closedStrip]

variable [FiniteDimensional ℝ V]

/-- The nonautonomous homogeneous CR operator controls the value in exactly
its unweighted native completed domain and equation target. -/
theorem exists_cobordismFixedBoundary_uniform_timeEnd_completedValue
    {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (σ : SymplecticForm V) (J : X → ℝ → AlmostComplexStructure V)
    (hJ : ∀ p ∈ K, ∀ t ∈ Width, σ.Compatible (J p t))
    (hJc : ContinuousOn (fun p : X × ℝ ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (K ×ˢ Width))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) (M : X → Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ p ∈ K, ∀ᵐ z ∂ν, ∀ q : Jet,
      M p z q = q.2.1 + (J p z.2).toLinearMap.toContinuousLinearMap q.2.2) :
    let P (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
    ∃ B > (0 : ℝ), ∀ p ∈ K, ∀ x : StripW1p 0 P 4,
      ‖stripGrowingValueL 0 P 4 x‖ ≤ B * ‖stripJetOperator 0 P 4 (M p) x‖ := by
  obtain ⟨C, hC, hValue⟩ := exists_cobordismFixedBoundary_uniform_timeEnd_valueFour
    hK σ J hJ hJc hL₀ hL₁ hL
  let P (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
  let B := max C 1
  let V' : Lp Jet 4 ν →L[ℝ] Lp V 4 ν := (ContinuousLinearMap.fst ℝ V (V × V)).compLpL 4 ν
  let D' (p : X) : Lp Jet 4 ν →L[ℝ] Lp V 4 ν := Lp.operatorMultiplication 4 (M p)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨B, hB, fun p hp x ↦ ?_⟩
  let U := {x : Lp Jet 4 ν | ‖V' x‖ ≤ B * ‖D' p x‖}
  have hU : IsClosed U := isClosed_le V'.continuous.norm (continuous_const.mul (D' p).continuous.norm)
  have hEstimate : (fixedBoundary_timeEndRepresented L₀ L₁ : Set (Lp Jet 4 ν)) ⊆ U := by
    rintro x ⟨u, hu, huc, hb, ht, hAE⟩
    have hV' : V' x =ᵐ[ν] u := by
      filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x, hAE] with z h₁ h₂
      change V' x z = _ at h₁
      rw [h₁, h₂]
      rfl
    have hD' : D' p x =ᵐ[ν] cobordismFixedBoundary_timeEndCR (J p) u := by
      filter_upwards [Lp.operatorMultiplication_ae (M p) x, hM p hp, hAE] with z h₁ h₂ h₃
      change D' p x z = _ at h₁
      rw [h₁, h₂, h₃]
      rfl
    have he := hValue p hp u hu huc hb ht
    rw [← fixedBoundary_timeEnd_norm_four_eq_integral _ _ hV',
      ← fixedBoundary_timeEnd_norm_four_eq_integral _ _ hD'] at he
    have hBC : C ≤ B ^ 4 := (le_max_left _ _).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ (le_max_right C 1) (by norm_num : (1 : ℕ) ≤ 4)))
    change ‖V' x‖ ≤ B * ‖D' p x‖
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1
    rw [mul_pow]
    exact he.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
  have hSpan : (Submodule.span ℝ (stripCore 0 P 4) : Set (Lp Jet 4 ν)) ⊆ U := by
    have H : Submodule.span ℝ (stripCore 0 P 4) ≤ fixedBoundary_timeEndRepresented L₀ L₁ :=
      Submodule.span_le.2 (fixedBoundary_timeEnd_core_subset_represented L₀ L₁)
    exact fun _ hx ↦ hEstimate (H hx)
  have hx : x.val ∈ closure (Submodule.span ℝ (stripCore 0 P 4) : Set (Lp Jet 4 ν)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact x.property
  exact closure_minimal hSpan hU hx

end JainFirst.Pairwise
