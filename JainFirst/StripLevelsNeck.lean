module

public import JainFirst.StripCompactnessNeck
public import JainFirst.StripEndscEnergy
import all JainFirst.StripEndEnergy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# Finite-neck Stokes and vanishing area with within derivatives

The end-energy argument extends to a finite closed rectangle. It needs smoothness only
within that rectangle, including its corners. Thus a common chart on the whole neck
suffices; an ambient extension across the boundary planes is unnecessary. The resulting
area estimate is independent of neck length.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1

/-- Symplectic area density computed within the actual finite neck rectangle. -/
def neckAreaWithin (σ : SymplecticForm V) (u : ℝ × ℝ → V) (a b : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  σ (fderivWithin ℝ u (Icc a b ×ˢ T) z (1, 0))
    (fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1))

omit [FiniteDimensional ℝ V] in
private theorem neckSlice_deriv_eq_within {u : ℝ × ℝ → V} {a b s : ℝ}
    (hs : s ∈ Icc a b) (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ u (s, r)) t =
      fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1) := by
  have hline : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd := (hu.differentiableOn one_ne_zero (s, t)
    ⟨hs, Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
  have hd' := hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ hr ↦ ⟨hs, hr⟩)
  exact (hd'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

/-- Stokes on a finite neck requires only `C²` regularity within the closed rectangle.
The two horizontal sides lie in fixed isotropic planes; no extension is assumed. -/
theorem integral_neckAreaWithin_eq_sliceAction_sub
    {σ : SymplecticForm V} {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} {a b : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀)
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    (∫ z in Icc a b ×ˢ T, neckAreaWithin σ u a b z) =
      stripSliceAction σ (fun t ↦ u (b, t)) - stripSliceAction σ (fun t ↦ u (a, t)) := by
  let Ω := Icc a b ×ˢ T
  let D := fderivWithin ℝ u Ω
  let B := σ.toBilinForm.toContinuousBilinearMap
  let f := fun z ↦ B (u z) (D z (0, 1))
  let g := fun z ↦ -B (u z) (D z (1, 0))
  have hsub : Icc (a, (0 : ℝ)) (b, 1) ⊆ Ω := by rw [← Icc_prod_Icc]
  have huniq := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one
  have hd := hu.fderivWithin huniq (m := 1) (by norm_num)
  have hf : ContDiffOn ℝ 1 f Ω :=
    (contDiffOn_const.clm_apply (hu.of_le (by norm_num))).clm_apply
      (hd.clm_apply contDiffOn_const)
  have hg : ContDiffOn ℝ 1 g Ω :=
    ((contDiffOn_const.clm_apply (hu.of_le (by norm_num))).clm_apply
      (hd.clm_apply contDiffOn_const)).neg
  let f' := fderivWithin ℝ f Ω
  let g' := fderivWithin ℝ g Ω
  have hDD : Ω ⊆ closure (interior Ω) := by
    dsimp only [Ω]
    rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo hab.ne, closure_Ioo zero_ne_one]
  have hcurl (z : ℝ × ℝ) (hz : z ∈ Ω) :
      f' z (1, 0) + g' z (0, 1) = 2 * σ (D z (1, 0)) (D z (0, 1)) := by
    have hu' := (hu.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
    have hD' := (hd.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
    have h₁ := ((hasFDerivWithinAt_const B z Ω).clm_apply hu').clm_apply
      (hD'.clm_apply (hasFDerivWithinAt_const (0, 1) z Ω))
    have h₂ := (((hasFDerivWithinAt_const B z Ω).clm_apply hu').clm_apply
      (hD'.clm_apply (hasFDerivWithinAt_const (1, 0) z Ω))).neg
    have hm := (hu z hz).isSymmSndFDerivWithinAt (by simp)
      huniq (hDD hz) hz (1, 0) (0, 1)
    have hb (v w : V) : B v w = σ v w := by simp [B]
    rw [show f' z = _ from h₁.fderivWithin (huniq z hz),
      show g' z = _ from h₂.fderivWithin (huniq z hz)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, zero_apply,
      ContinuousLinearMap.flip_apply, map_zero, zero_add, add_zero]
    rw [hm]
    simp only [hb]
    dsimp only [D, Ω]
    let v := fderivWithin ℝ u (Icc a b ×ˢ T) z (1, 0)
    let w := fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1)
    have hskew : σ.toBilinForm w v = -σ.toBilinForm v w := (σ.neg_eq v w).symm
    rw [hskew]
    ring
  have hI : IntegrableOn (fun z ↦ f' z (1, 0) + g' z (0, 1))
      (Icc (a, (0 : ℝ)) (b, 1)) := by
    have hcont : ContinuousOn (fun z ↦ 2 * σ (D z (1, 0)) (D z (0, 1))) Ω :=
      continuousOn_const.mul
        ((continuousOn_const (c := B)).clm_apply (hd.continuousOn.clm_apply continuousOn_const)
          |>.clm_apply (hd.continuousOn.clm_apply continuousOn_const))
    exact ((hcont.mono hsub).integrableOn_compact isCompact_Icc).congr_fun
      (fun z hz ↦ (hcurl z (hsub hz)).symm) measurableSet_Icc
  have hnhds (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1) : Ω ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) (Icc_mem_nhds hz.2.1 hz.2.2)
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le _ _ f' g' (a, 0) (b, 1)
    ⟨hab.le, zero_le_one⟩ (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (fun z hz ↦ by
      change HasFDerivAt f (fderivWithin ℝ f Ω z) z
      rw [fderivWithin_of_mem_nhds (hnhds z hz)]
      exact ((hf.contDiffAt (hnhds z hz)).differentiableAt one_ne_zero).hasFDerivAt)
    (fun z hz ↦ by
      change HasFDerivAt g (fderivWithin ℝ g Ω z) z
      rw [fderivWithin_of_mem_nhds (hnhds z hz)]
      exact ((hg.contDiffAt (hnhds z hz)).differentiableAt one_ne_zero).hasFDerivAt) hI
  have hside {t : ℝ} (ht : t ∈ T) {L : Submodule ℝ V} (hL : σ.IsIsotropic L)
      (hline : ∀ s ∈ Icc a b, u (s, t) ∈ L) : (∫ s in a..b, g (s, t)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hd₀ := (hu.differentiableOn (by norm_num) (s, t)
      ⟨Ioo_subset_Icc_self hs, ht⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r : ℝ ↦ (r, t)) (Icc a b) Ω := fun _ hr ↦ ⟨hr, ht⟩
    have hdr := (hd₀.comp_hasDerivWithinAt s hp.hasDerivWithinAt hmaps).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    have hnear : ∀ᶠ r in 𝓝 s, r ∈ Icc a b := Icc_mem_nhds hs.1 hs.2
    have hmem : ∀ᶠ r in 𝓝 s, u (r, t) - u (s, t) ∈ L :=
      hnear.mono fun r hr ↦
        L.sub_mem (hline r hr) (hline s (Ioo_subset_Icc_self hs))
    have htan := hdr.hasFDerivAt.apply_mem_of_eventually_sub_mem
      L.isClosed_of_finiteDimensional hmem (1 : ℝ)
    change -σ (u (s, t)) (D (s, t) (1, 0)) = 0
    rw [SymplecticForm.isIsotropic_iff.mp hL _ (hline s (Ioo_subset_Icc_self hs)) _
      (by simpa [D, Ω] using htan), neg_zero]
  have hslice (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in (0 : ℝ)..1, f (s, t)) = 2 * stripSliceAction σ (fun t ↦ u (s, t)) := by
    rw [stripSliceAction, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [neckSlice_deriv_eq_within hs (hu.of_le (by norm_num)) ht]
      rfl
  rw [setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ hcurl z (hsub hz)),
    integral_const_mul, ← Icc_prod_Icc, hside (right_mem_Icc.mpr zero_le_one) hL₁ hu₁,
    hside (left_mem_Icc.mpr zero_le_one) hL₀ hu₀, hslice b (right_mem_Icc.mpr hab.le),
    hslice a (left_mem_Icc.mpr hab.le)] at h
  change (∫ z in Icc a b ×ˢ T, σ (D z (1, 0)) (D z (0, 1))) = _
  linarith only [h]

/-- The radial slice action is controlled by the value and the actual within-rectangle
time derivative. Only its equality with the ordinary derivative in the open time band
is used; values of the ordinary derivative at the two endpoints are irrelevant. -/
theorem abs_sliceAction_le_within {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {a b s q : ℝ} (hs : s ∈ Icc a b) (hq : 0 ≤ q)
    (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T))
    (hbound : ∀ t ∈ T, ‖u (s, t)‖ +
      ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ q) :
    |stripSliceAction σ (fun t ↦ u (s, t))| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * q ^ 2 / 2 := by
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖σ (u (s, t)) (deriv (fun r ↦ u (s, r)) t)‖ ≤ ‖B‖ * q * q := by
    rw [neckSlice_deriv_eq_within hs hu ht]
    change ‖B _ _‖ ≤ _
    refine (B.le_opNorm₂ _ _).trans ?_
    have hb := hbound t (Ioo_subset_Icc_self ht)
    gcongr
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hInt := norm_setIntegral_le_of_norm_le_const_ae
    (μ := (volume : Measure ℝ)) (f := fun t ↦ σ (u (s, t)) (deriv (fun r ↦ u (s, r)) t))
    (C := ‖B‖ * q * q) (by simp : volume (Ioo (0 : ℝ) 1) < ⊤)
    (ae_restrict_of_forall_mem measurableSet_Ioo hnorm)
  simp only [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, mul_one,
    Real.norm_eq_abs] at hInt
  rw [stripSliceAction, integral_Icc_eq_integral_Ioo, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  dsimp only [B] at hInt
  nlinarith

/-- The finite-neck area bound holds for maps smooth only within the neck. -/
theorem abs_neckAreaWithin_le {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b q : ℝ} (hab : a < b) (hq : 0 ≤ q)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀)
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁)
    (hbound : ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T, ‖u (s, t)‖ +
      ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ q) :
    |∫ z in Icc a b ×ˢ T, neckAreaWithin σ u a b z| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * q ^ 2 := by
  rw [integral_neckAreaWithin_eq_sliceAction_sub hab hu hL₀ hL₁ hu₀ hu₁]
  have hleft := abs_sliceAction_le_within (σ := σ) (left_mem_Icc.mpr hab.le) hq
    (hu.of_le (by norm_num)) (hbound a (by simp))
  have hright := abs_sliceAction_le_within (σ := σ) (right_mem_Icc.mpr hab.le) hq
    (hu.of_le (by norm_num)) (hbound b (by simp))
  exact (abs_sub _ _).trans (by linarith)

/-- Uniformly small within-rectangle endpoint jets imply vanishing neck area, with
no factor depending on length and no extension across the Lagrangian boundary. -/
theorem tendsto_neckAreaWithin_zero {σ : SymplecticForm V} {u : ℕ → ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b q : ℕ → ℝ} (hqlim : Tendsto q atTop (𝓝 0))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hneck : ∀ᶠ n in atTop, a n < b n ∧ 0 ≤ q n ∧
      ContDiffOn ℝ 2 (u n) (Icc (a n) (b n) ×ˢ T) ∧
      (∀ s ∈ Icc (a n) (b n), u n (s, 0) ∈ L₀) ∧
      (∀ s ∈ Icc (a n) (b n), u n (s, 1) ∈ L₁) ∧
      ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ T, ‖u n (s, t)‖ +
        ‖fderivWithin ℝ (u n) (Icc (a n) (b n) ×ˢ T) (s, t) (0, 1)‖ ≤ q n) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      neckAreaWithin σ (u n) (a n) (b n) z) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ‖σ.toBilinForm.toContinuousBilinearMap‖ * q n ^ 2)
      atTop (𝓝 0) := by simpa using (hqlim.pow 2).const_mul ‖σ.toBilinForm.toContinuousBilinearMap‖
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hneck] with n hn
  simpa only [Real.norm_eq_abs] using abs_neckAreaWithin_le hn.1 hn.2.1 hn.2.2.1
    hL₀ hL₁ hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2

end JainFirst.StripCompactness
