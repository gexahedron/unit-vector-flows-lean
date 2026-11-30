module

public import JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripModeSlice

/-! Linear mode readouts and finite modal spanning on the actual strip measure. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)
local notation "Longitudinal" => (ℝ →ₘ[(volume : Measure ℝ)] ℝ)

theorem scalarStripModeSlice_congr_ae {f g : Point → ℂ} (h : f =ᵐ[μStrip] g) (k : ℤ) :
    scalarStripModeSlice k f =ᵐ[volume] scalarStripModeSlice k g := by
  rw [scalarStripMeasure_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  change (∫ t, scalarStripModeProbe k f (s, t) ∂ν) = ∫ t, scalarStripModeProbe k g (s, t) ∂ν
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  simp only [scalarStripModeProbe, ht]

private def modeAt (k : ℤ) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((ContinuousLinearMap.mul ℂ ℂ)
    (Complex.exp (((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I))).restrictScalars ℝ)

private theorem modeProbe_eq (k : ℤ) (f : Point → ℂ) (z : Point) :
    scalarStripModeProbe k f z = modeAt k z.2 (f z) := rfl

private theorem integrable_modeSlice_probe {f : Point → ℂ} {s : ℝ}
    (hf : Integrable (fun t ↦ f (s, t)) ν) (k : ℤ) :
    Integrable (fun t ↦ scalarStripModeProbe k f (s, t)) ν := by
  have he := ((continuous_modeProbeMultiplier k).comp
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ ↦ (s, t)))).aestronglyMeasurable
      (μ := ν)
  exact hf.norm.mono' ((he.mul hf.aestronglyMeasurable).re)
    (ae_of_all _ fun t ↦ norm_modeProbe_le k f (s, t))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def scalarStripModeClass (k : ℤ) (x : Lp ℂ p μStrip) : Longitudinal :=
  AEEqFun.mk (scalarStripModeSlice k x)
    (locallyIntegrable_scalarStripModeSlice (show 1 ≤ p from Fact.out) (Lp.memLp x) k).aestronglyMeasurable

private theorem scalarStripModeClass_ae (k : ℤ) (x : Lp ℂ p μStrip) :
    scalarStripModeClass k x =ᵐ[volume] scalarStripModeSlice k x :=
  AEEqFun.coeFn_mk _ _

/-- The genuine longitudinal mode coefficients as almost-everywhere function classes. -/
def scalarStripModeReadout (k : ℤ) : Lp ℂ p μStrip →ₗ[ℝ] Longitudinal where
  toFun := scalarStripModeClass k
  map_add' x y := by
    apply AEEqFun.ext
    filter_upwards [scalarStripModeClass_ae k (x + y), scalarStripModeClass_ae k x,
      scalarStripModeClass_ae k y,
      AEEqFun.coeFn_add (scalarStripModeClass k x) (scalarStripModeClass k y),
      scalarStripModeSlice_congr_ae (Lp.coeFn_add x y) k,
      ae_integrable_scalarStripSlice (show 1 ≤ p from Fact.out) (Lp.memLp x),
      ae_integrable_scalarStripSlice (show 1 ≤ p from Fact.out) (Lp.memLp y)]
      with s hs hx hy ha hSlice hxi hyi
    rw [hs, ha, Pi.add_apply, hx, hy, hSlice]
    change (∫ t, scalarStripModeProbe k (fun z ↦ x z + y z) (s, t) ∂ν) =
      (∫ t, scalarStripModeProbe k x (s, t) ∂ν) + ∫ t, scalarStripModeProbe k y (s, t) ∂ν
    simp_rw [modeProbe_eq, map_add]
    exact integral_add (integrable_modeSlice_probe hxi k) (integrable_modeSlice_probe hyi k)
  map_smul' a x := by
    apply AEEqFun.ext
    filter_upwards [scalarStripModeClass_ae k (a • x), scalarStripModeClass_ae k x,
      AEEqFun.coeFn_smul a (scalarStripModeClass k x),
      scalarStripModeSlice_congr_ae (Lp.coeFn_smul a x) k] with s hs hx ha hSlice
    rw [hs, RingHom.id_apply, ha, Pi.smul_apply, hx, hSlice]
    change (∫ t, scalarStripModeProbe k (fun z ↦ a • x z) (s, t) ∂ν) =
      a • ∫ t, scalarStripModeProbe k x (s, t) ∂ν
    simp_rw [modeProbe_eq, map_smul]
    exact integral_smul _ _

theorem scalarStripModeReadout_ae (k : ℤ) (x : Lp ℂ p μStrip) :
    scalarStripModeReadout k x =ᵐ[volume] scalarStripModeSlice k x :=
  scalarStripModeClass_ae k x

theorem scalarStripModeReadout_separates (x y : Lp ℂ p μStrip)
    (h : ∀ k : ℤ, scalarStripModeReadout k x = scalarStripModeReadout k y) : x = y := by
  apply sub_eq_zero.mp
  apply Lp.ext
  refine (ae_eq_zero_of_scalarStripModeSlice_eq_zero (show 1 ≤ p from Fact.out) (Lp.memLp (x - y))
    (fun k ↦ ?_)).trans (Lp.coeFn_zero ℂ p μStrip).symm
  have hk : scalarStripModeReadout k (x - y) = 0 := by rw [map_sub, h k, sub_self]
  have he := (scalarStripModeReadout_ae k (x - y)).symm.trans
    (show (scalarStripModeReadout k (x - y) : ℝ → ℝ) =ᵐ[volume] 0 from
      hk ▸ AEEqFun.coeFn_zero)
  exact he

/-- When the checked coefficients have finite support and each surviving
coefficient has an actual single-mode representative, those representatives form
a basis of the given space. -/
theorem finrank_eq_card_of_scalarStripModes {U : Type*} [AddCommGroup U] [Module ℝ U]
    {I : Set ℤ} [Fintype I] (R : U →ₗ[ℝ] Lp ℂ p μStrip) (hR : Injective R)
    (e : I → U) (profile : I → Longitudinal) (hProfile : ∀ k, profile k ≠ 0)
    (hMode : ∀ (j : I) (k : ℤ), scalarStripModeReadout k (R (e j)) =
      if k = j.val then profile j else 0)
    (hInside : ∀ (x : U) (k : I), ∃ a : ℝ, scalarStripModeReadout k.val (R x) = a • profile k)
    (hOutside : ∀ (x : U) (k : ℤ), k ∉ I → scalarStripModeReadout k (R x) = 0) :
    Module.finrank ℝ U = Fintype.card I := by
  classical
  let A : (I → ℝ) →ₗ[ℝ] U :=
    { toFun := fun x ↦ ∑ k, x k • e k
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Finset.smul_sum, smul_smul] }
  have hA (x : I → ℝ) (k : I) : scalarStripModeReadout k.val (R (A x)) = x k • profile k := by
    change scalarStripModeReadout k.val (R (∑ j, x j • e j)) = _
    simp only [map_sum, map_smul, hMode]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hn : k.val ≠ j.val := fun h ↦ hj (Subtype.ext h.symm)
      rw [ite_eq_right hn, smul_zero]
    · simp
  have hInj : Injective A := by
    intro x y h
    ext k
    have hxy := congrArg (fun u ↦ scalarStripModeReadout k.val (R u)) h
    rw [hA, hA] at hxy
    have hf : (x k - y k) • profile k = 0 := by
      rw [sub_smul, hxy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_right (hProfile k))
  have hSurj : Surjective A := by
    intro x
    choose a ha using hInside x
    refine ⟨a, hR (scalarStripModeReadout_separates _ _ ?_)⟩
    intro k
    by_cases hk : k ∈ I
    · let j : I := ⟨k, hk⟩
      exact (hA a j).trans (ha j).symm
    · rw [hOutside x k hk, hOutside (A a) k hk]
  exact ((LinearEquiv.ofBijective A ⟨hInj, hSurj⟩).symm.finrank_eq).trans
    (Module.finrank_fintype_fun_eq_card ℝ)

end JainFirst.Native.StripAnalysis

