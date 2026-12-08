module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.TangentCompactDominance
import all Mathlib.Geometry.Manifold.MFDeriv.Defs
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorField.Regularity
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! A wide far slice persists along a positive horizontal interval when the
horizontal derivative is uniformly bounded. An integrable nonnegative
transverse energy then excludes wide slices at either end. The analytic
interface is explicit and uses no compactified-strip hypothesis. -/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The mass of a fixed-radius real window goes to zero at either end for
an integrable nonnegative density. -/
theorem real_window_energy_tendsto_zero {g : ℝ → ℝ} (hg : Integrable g)
    (hpos : ∀ s, 0 ≤ g s) (r : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ a in Icc (s-r) (s+r), g a) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ ↦ ∫ a in Icc (s-r) (s+r), g a) atBot (𝓝 0) := by
  have hn (s : ℝ) : 0 ≤ ∫ a in Icc (s-r) (s+r), g a :=
    setIntegral_nonneg measurableSet_Icc (fun a _ ↦ hpos a)
  have hTop : Tendsto (fun s : ℝ ↦ s-r) atTop atTop := by
    refine tendsto_atTop.mpr fun a ↦ ?_
    filter_upwards [eventually_ge_atTop (a+r)] with s hs
    linarith
  have hBot : Tendsto (fun s : ℝ ↦ s+r) atBot atBot := by
    refine tendsto_atBot.mpr fun a ↦ ?_
    filter_upwards [eventually_le_atBot (a-r)] with s hs
    linarith
  constructor
  · exact squeeze_zero hn (fun s ↦ setIntegral_mono_set hg.integrableOn
      (Eventually.of_forall fun a ↦ hpos a) (Eventually.of_forall Icc_subset_Ici_self))
      (tendsto_integral_Ici_zero (f := g) hTop)
  · exact squeeze_zero hn (fun s ↦ setIntegral_mono_set hg.integrableOn
      (Eventually.of_forall fun a ↦ hpos a) (Eventually.of_forall Icc_subset_Iic_self))
      (tendsto_integral_Iic_zero (f := g) hBot)

/-- A finite transverse energy and a uniformly bounded horizontal speed
force all far slices to shrink. The two native analytic inputs are kept
visible: the horizontal local Lipschitz bound and the slice-energy
coercivity inequality. Neither end is assumed to exist. -/
theorem tail_slice_width_of_slice_energy_radius_ae
    {M : Type} [PseudoMetricSpace M] {u : ℝ × ℝ → M}
    {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ s, 0 ≤ g s)
    {C B R₀ : ℝ} (hC : 0 < C) (hB : 0 ≤ B) {ρ : ℝ} (hρ : 0 < ρ)
    (hHorizontal : ∀ s a : ℝ, R₀ ≤ |s| → |a-s| ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (a,t)) (u (s,t)) ≤ B * |a-s|)
    (hSlice : ∀ᵐ s : ℝ ∂volume, R₀ ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) ^ 2 ≤ C * g s) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε := by
  intro ε hε
  let r := min ρ (ε / (4 * (B+1)))
  have hr : 0 < r := lt_min hρ (div_pos hε (by positivity))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrε : r * (4 * (B+1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let q := ε ^ 2 / (4*C)
  have hq : 0 < q := div_pos (sq_pos_of_pos hε) (by positivity)
  have hqr : 0 < (2*r)*q := mul_pos (by positivity) hq
  have hSmall (s : ℝ) (hs : R₀+ρ ≤ |s|)
      (hMass : (∫ a in Icc (s-r) (s+r), g a) < (2*r)*q) :
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (s,t)) (u (s,0)) < ε := by
    intro t ht
    by_contra! hwide
    have hLower (a : ℝ) (ha : a ∈ Icc (s-r) (s+r))
        (hSliceA : R₀ ≤ |a| → ∀ t ∈ Icc (0 : ℝ) 1,
          dist (u (a,t)) (u (a,0)) ^ 2 ≤ C * g a) : q ≤ g a := by
      have hdist : |a-s| ≤ r := abs_le.2 ⟨by linarith [ha.1],by linarith [ha.2]⟩
      have hdist1 : |a-s| ≤ ρ := hdist.trans hrρ
      have hs₀ : R₀ ≤ |s| := by linarith
      have ha₀ : R₀ ≤ |a| := by
        have htri : |s| ≤ |a| + |a-s| := by
          calc |s| = |a-(a-s)| := by congr 1; ring
            _ ≤ |a|+|a-s| := abs_sub _ _
        linarith
      have hp := hHorizontal s a hs₀ hdist1 t ht
      have h0 := hHorizontal s a hs₀ hdist1 0 (left_mem_Icc.mpr zero_le_one)
      have hd : ε ≤ 2*B*r + dist (u (a,t)) (u (a,0)) := by
        have hh := dist_triangle (u (s,t)) (u (a,t)) (u (s,0))
        have hh' := dist_triangle (u (a,t)) (u (a,0)) (u (s,0))
        rw [dist_comm (u (s,t)) (u (a,t))] at hh
        have hBr := mul_le_mul_of_nonneg_left hdist hB
        linarith
      have hhalf : ε / 2 ≤ dist (u (a,t)) (u (a,0)) := by nlinarith
      have he := hSliceA ha₀ t ht
      have hnon := dist_nonneg (x := u (a,t)) (y := u (a,0))
      dsimp only [q]
      apply (div_le_iff₀ (by positivity : 0 < 4*C)).2
      nlinarith
    have hdom : (fun _ : ℝ ↦ q) ≤ᵐ[volume.restrict (Icc (s-r) (s+r))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hSlice] with a ha hsa
      exact hLower a ha hsa
    have hInt : (∫ a in Icc (s-r) (s+r), q) ≤ ∫ a in Icc (s-r) (s+r), g a :=
      integral_mono_ae (integrableOn_const (by simp)) hg.integrableOn hdom
    have hEq : (∫ a in Icc (s-r) (s+r), q) = (2*r)*q := by
      rw [setIntegral_const]
      simp only [Real.volume_real_Icc, smul_eq_mul]
      rw [show s+r-(s-r) = 2*r by ring,max_eq_left (by positivity : 0 ≤ 2*r)]
    rw [hEq] at hInt
    exact (not_le_of_gt hMass) hInt
  obtain ⟨hp,hm⟩ := real_window_energy_tendsto_zero hg hpos r
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds hqr))
  obtain ⟨D,hD⟩ := eventually_atBot.1 (hm.eventually (gt_mem_nhds hqr))
  refine ⟨max (R₀+ρ) (max A (-D)),fun s hs ↦ hSmall s (le_trans (le_max_left _ _) hs) ?_⟩
  have hR : max A (-D) ≤ |s| := (le_max_right _ _).trans hs
  by_cases hs0 : 0 ≤ s
  · exact hA s (by rw [abs_of_nonneg hs0] at hR; exact (le_max_left _ _).trans hR)
  · exact hD s (by
      rw [abs_of_neg (lt_of_not_ge hs0)] at hR
      have := (le_max_right A (-D)).trans hR
      linarith)

/-- Pointwise slice-energy specialization of the almost-everywhere
tail persistence argument. -/
theorem tail_slice_width_of_slice_energy_radius
    {M : Type} [PseudoMetricSpace M] {u : ℝ × ℝ → M}
    {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ s, 0 ≤ g s)
    {C B R₀ : ℝ} (hC : 0 < C) (hB : 0 ≤ B) {ρ : ℝ} (hρ : 0 < ρ)
    (hHorizontal : ∀ s a : ℝ, R₀ ≤ |s| → |a-s| ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (a,t)) (u (s,t)) ≤ B * |a-s|)
    (hSlice : ∀ s : ℝ, R₀ ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) ^ 2 ≤ C * g s) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε :=
  tail_slice_width_of_slice_energy_radius_ae hg hpos hC hB hρ hHorizontal
    (Eventually.of_forall hSlice)

/-- Unit-radius specialization of the tail persistence argument. -/
theorem tail_slice_width_of_slice_energy
    {M : Type} [PseudoMetricSpace M] {u : ℝ × ℝ → M}
    {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ s, 0 ≤ g s)
    {C B R₀ : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hHorizontal : ∀ s a : ℝ, R₀ ≤ |s| → |a-s| ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (a,t)) (u (s,t)) ≤ B * |a-s|)
    (hSlice : ∀ s : ℝ, R₀ ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) ^ 2 ≤ C * g s) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε :=
  tail_slice_width_of_slice_energy_radius hg hpos hC hB zero_lt_one hHorizontal hSlice


/-- A bound for the actual within derivative far in either tail supplies
the horizontal persistence estimate, with only a unit safety margin. -/
theorem horizontal_tail_lipschitz_of_within_derivative
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × ℝ → Y}
    (hf : ContDiffOn ℝ 1 f Floer.closedStrip)
    {B R₀ : ℝ} (_hB : 0 ≤ B)
    (hDer : ∀ z ∈ Floer.closedStrip, R₀ ≤ |z.1| →
      ‖fderivWithin ℝ f Floer.closedStrip z‖ ≤ B) :
    ∀ s a : ℝ, R₀+1 ≤ |s| → |a-s| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (f (a,t)) (f (s,t)) ≤ B * |a-s| := by
  intro s a hs ha t ht
  let T := uIcc s a ×ˢ ({t} : Set ℝ)
  have hTS : T ⊆ Floer.closedStrip := by
    intro q hq
    have hqt : q.2 = t := hq.2
    change q.2 ∈ Icc (0 : ℝ) 1
    rw [hqt]
    exact ht
  have hT : Convex ℝ T := (convex_uIcc s a).prod (convex_singleton t)
  have hbound (q : ℝ × ℝ) (hq : q ∈ T) : ‖fderivWithin ℝ f Floer.closedStrip q‖ ≤ B := by
    apply hDer q (hTS hq)
    have hdist : |q.1-s| ≤ |a-s| := by
      simpa only [Real.dist_eq,abs_sub_comm] using Real.dist_left_le_of_mem_uIcc hq.1
    have htri : |s| ≤ |q.1|+|q.1-s| := by
      calc |s| = |q.1-(q.1-s)| := by congr 1; ring
        _ ≤ |q.1|+|q.1-s| := abs_sub _ _
    linarith
  have hD (q : ℝ × ℝ) (hq : q ∈ T) :
      HasFDerivWithinAt f (fderivWithin ℝ f Floer.closedStrip q) T q :=
    ((hf.differentiableOn_one q (hTS hq)).hasFDerivWithinAt).mono hTS
  have hsT : (s,t) ∈ T := ⟨left_mem_uIcc,rfl⟩
  have haT : (a,t) ∈ T := ⟨right_mem_uIcc,rfl⟩
  have h := hT.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hbound hsT haT
  rw [dist_eq_norm]
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    Real.norm_eq_abs,max_eq_left (abs_nonneg (a-s))] using h

/-- A smooth finite-energy strip needs no end points in order to have
shrinking slices. Compact target coercivity is isolated in hSlice;
the required horizontal persistence follows from the original within
derivative bound itself. -/
theorem tail_slice_width_of_derivative_and_slice_energy
    {M Y : Type} [PseudoMetricSpace M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℝ × ℝ → M} {e : M → Y} (he : Isometry e)
    (hf : ContDiffOn ℝ 1 (e ∘ u) Floer.closedStrip)
    {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ s, 0 ≤ g s)
    {C B R₀ : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hDer : ∀ z ∈ Floer.closedStrip, R₀ ≤ |z.1| →
      ‖fderivWithin ℝ (e ∘ u) Floer.closedStrip z‖ ≤ B)
    (hSlice : ∀ s : ℝ, R₀ ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) ^ 2 ≤ C * g s) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε := by
  have hH := horizontal_tail_lipschitz_of_within_derivative hf hB hDer
  apply tail_slice_width_of_slice_energy hg hpos hC hB (R₀ := R₀+1)
  · intro s a hs ha t ht
    simpa only [Function.comp_apply,he.dist_eq] using hH s a hs ha t ht
  · intro s hs
    exact hSlice s (by linarith)

/-- Fubini reads the exact two-dimensional strip density as an integrable
transverse slice energy on the unchanged real longitudinal line. -/
theorem transverse_slice_energy_integrable {density : ℝ × ℝ → ℝ}
    (hEnergy : IntegrableOn density Floer.closedStrip) :
    Integrable (fun s : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, density (s,t)) := by
  have hS : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [Floer.closedStrip]
  change Integrable density (volume.restrict Floer.closedStrip) at hEnergy
  rw [hS,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at hEnergy
  exact hEnergy.integral_prod_left

/-- Pointwise nonnegativity on the physical strip remains nonnegativity
of the native transverse slice integral. -/
theorem transverse_slice_energy_nonneg {density : ℝ × ℝ → ℝ}
    (hpos : ∀ z ∈ Floer.closedStrip, 0 ≤ density z) (s : ℝ) :
    0 ≤ ∫ t in Icc (0 : ℝ) 1, density (s,t) := by
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  exact hpos (s,t) ht

/-- The native vertical energy coercivity controls the full transverse
slice width through the one-dimensional fundamental theorem of calculus
and Cauchy--Schwarz, including its endpoint values. -/
theorem slice_width_le_transverse_density
    {M Y : Type} [PseudoMetricSpace M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℝ × ℝ → M} {e : M → Y} (he : Isometry e)
    (hf : ContDiffOn ℝ 1 (e ∘ u) Floer.closedStrip)
    {density : ℝ × ℝ → ℝ} {C s : ℝ}
    (hInt : IntegrableOn (fun t ↦ density (s,t)) (Icc (0 : ℝ) 1))
    (hVert : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (e ∘ u) Floer.closedStrip (s,t) (0,1)‖ ^ 2 ≤ C*density (s,t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (u (s,t)) (u (s,0)) ^ 2 ≤
      C * ∫ r in Icc (0 : ℝ) 1, density (s,r) := by
  let f := e ∘ u
  let p : ℝ → Y := fun t ↦ f (s,t)
  have hP : ContDiffOn ℝ 1 p (Icc (0 : ℝ) 1) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht ↦ ht)
  have hdCont := hP.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have heq : derivWithin p (Icc (0 : ℝ) 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv p := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  have hdi : IntegrableOn (fun r ↦ ‖deriv p r‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hdCont.norm.pow 2).integrableOn_Icc.congr (by
      filter_upwards [heq] with r hr
      exact congrArg (fun x : Y ↦ ‖x‖ ^ 2) hr)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv p t = fderivWithin ℝ f Floer.closedStrip (s,t) (0,1) := by
    have hN : Floer.closedStrip ∈ 𝓝 (s,t) :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
        (fun _ hz ↦ Ioo_subset_Icc_self hz)
    have hdf := (hf.contDiffAt hN).differentiableAt one_ne_zero
    have hsource : HasDerivAt (fun r : ℝ ↦ (s,r)) (0,1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have h := (hdf.hasFDerivAt.comp_hasDerivAt t hsource).deriv
    rw [fderivWithin_of_mem_nhds hN]
    exact h
  have hdom : (fun r ↦ ‖deriv p r‖ ^ 2) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun r ↦ C * density (s,r)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    rw [hd r hr]
    exact hVert r hr
  have hLe := integral_mono_ae hdi (hInt.const_mul C) hdom
  rw [integral_const_mul] at hLe
  intro t ht
  have h := TauCeti.norm_sub_sq_le_integral_norm_deriv_sq hP zero_le_one ht
  have hEq : ‖p t - p 0‖ = dist (u (s,t)) (u (s,0)) := by
    rw [← dist_eq_norm, ← he.dist_eq]
    rfl
  rw [hEq,sub_zero,one_mul] at h
  exact h.trans hLe

/-- All analytic inputs to tail width can be given in the original density:
finite energy, horizontal persistence, and native vertical derivative
coercivity. The transverse energy and slice inequalities are derived. -/
theorem tail_slice_width_of_vertical_density
    {M Y : Type} [PseudoMetricSpace M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℝ × ℝ → M} {e : M → Y} (he : Isometry e)
    (hf : ContDiffOn ℝ 1 (e ∘ u) Floer.closedStrip)
    {density : ℝ × ℝ → ℝ}
    (hEnergy : IntegrableOn density Floer.closedStrip)
    (hpos : ∀ z ∈ Floer.closedStrip, 0 ≤ density z)
    (hSliceInt : ∀ s, IntegrableOn (fun t ↦ density (s,t)) (Icc (0 : ℝ) 1))
    {C B R₀ ρ : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hHorizontal : ∀ s a : ℝ, R₀ ≤ |s| → |a-s| ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (a,t)) (u (s,t)) ≤ B * |a-s|)
    (hVert : ∀ s : ℝ, R₀ ≤ |s| → ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (e ∘ u) Floer.closedStrip (s,t) (0,1)‖ ^ 2 ≤ C*density (s,t)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε := by
  exact tail_slice_width_of_slice_energy_radius (transverse_slice_energy_integrable hEnergy)
    (transverse_slice_energy_nonneg hpos) hC hB hρ hHorizontal
    (fun s hs ↦ slice_width_le_transverse_density he hf (hSliceInt s) (hVert s hs))

/-- Fubini only guarantees integrable transverse sections almost everywhere.
That is enough: a persistent wide slice forces positive energy on an entire
horizontal interval, and its exceptional longitudinal null set is harmless. -/
theorem tail_slice_width_of_vertical_density_ae
    {M Y : Type} [PseudoMetricSpace M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℝ × ℝ → M} {e : M → Y} (he : Isometry e)
    (hf : ContDiffOn ℝ 1 (e ∘ u) Floer.closedStrip)
    {density : ℝ × ℝ → ℝ}
    (hEnergy : IntegrableOn density Floer.closedStrip)
    (hpos : ∀ z ∈ Floer.closedStrip, 0 ≤ density z)
    (hSliceInt : ∀ᵐ s : ℝ ∂volume, IntegrableOn (fun t ↦ density (s,t)) (Icc (0 : ℝ) 1))
    {C B R₀ ρ : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hHorizontal : ∀ s a : ℝ, R₀ ≤ |s| → |a-s| ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u (a,t)) (u (s,t)) ≤ B * |a-s|)
    (hVert : ∀ s : ℝ, R₀ ≤ |s| → ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (e ∘ u) Floer.closedStrip (s,t) (0,1)‖ ^ 2 ≤ C*density (s,t)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s,t)) (u (s,0)) < ε := by
  apply tail_slice_width_of_slice_energy_radius_ae (transverse_slice_energy_integrable hEnergy)
    (transverse_slice_energy_nonneg hpos) hC hB hρ hHorizontal
  filter_upwards [hSliceInt] with s hI hs
  exact slice_width_le_transverse_density he hf hI (hVert s hs)

section NativeCoercivity

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "PI" => (ModelWithCorners.prod 𝓘(ℝ) I)
local notation "TBP" => TangentBundle PI (ℝ × M)

/-- One constant compares the actual embedded vertical energy with the
native tame quadratic form for every transverse time and every point of
the retained compact target, without a global target frame. -/
theorem exists_compact_family_vertical_tame_bound (P : Floer.StripData form)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ,Y) ∞ i) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ v : TangentSpace I x,
      ‖mvfderiv I i x (P.complexStructure.tangentEndomorphism (t,x) v)‖ ^ 2 ≤
        C * form.eval₂ x v (P.complexStructure.tangentEndomorphism (t,x) v) := by
  let V : TBP → TangentBundle I M := fun p ↦
    ⟨p.proj.2,(Manifold.tangentSpaceProdEquiv p.proj p.2).2⟩
  let JV : TBP → TangentBundle I M := fun p ↦
    ⟨p.proj.2,P.complexStructure.tangentEndomorphism p.proj
      (Manifold.tangentSpaceProdEquiv p.proj p.2).2⟩
  have hV : ContMDiff (PI).tangent I.tangent ∞ V := by
    have h := (contMDiff_snd : ContMDiff PI I ∞ (Prod.snd : ℝ × M → M)).contMDiff_tangentMap (m := ∞) (by simp)
    apply h.congr
    intro p
    rw [tangentMap_prodSnd]
    rfl
  have hJV : ContMDiff (PI).tangent I.tangent ∞ JV :=
    ((P.complexStructure.contMDiff_tangentEndomorphism).comp
      (contMDiff_proj (TangentSpace PI))).clm_bundle_apply hV
  let timeSpeed (p : TBP) := mvfderiv PI (Prod.fst : ℝ × M → ℝ) p.proj p.2
  have hTime : ContMDiff (PI).tangent 𝓘(ℝ) ∞ timeSpeed :=
    (contMDiff_fst : ContMDiff PI 𝓘(ℝ) ∞ (Prod.fst : ℝ × M → ℝ)).contMDiff_mvfderiv_apply (by simp)
  let f : TBP → ℝ := fun p ↦ timeSpeed p ^ 2 +
    form.eval₂ p.proj.2 (Manifold.tangentSpaceProdEquiv p.proj p.2).2
      (P.complexStructure.tangentEndomorphism p.proj (Manifold.tangentSpaceProdEquiv p.proj p.2).2)
  let g : TBP → ℝ := fun p ↦
    ‖mvfderiv I i p.proj.2
      (P.complexStructure.tangentEndomorphism p.proj (Manifold.tangentSpaceProdEquiv p.proj p.2).2)‖ ^ 2
  have hf : Continuous f :=
    (hTime.continuous.pow 2).add ((SmoothForm.contMDiff_apply form hV hJV).continuous)
  have hg : Continuous g := by
    have h := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hJV
    exact h.continuous.norm.pow 2
  have hF : ContinuationCentralSmallEnergy.TangentQuadraticHomogeneous f := by
    intro x v a
    dsimp only [f,timeSpeed]
    rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
    simp only [map_smul,Prod.smul_snd,smul_eq_mul,LinearMap.smul_apply]
    ring
  have hG : ContinuationCentralSmallEnergy.TangentQuadraticHomogeneous g := by
    intro x v a
    dsimp only [g]
    simp only [map_smul,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hpos : ∀ (x : ℝ × M) (v : TangentSpace PI x), v ≠ 0 → 0 < f ⟨x,v⟩ := by
    intro x v hv
    let w := Manifold.tangentSpaceProdEquiv x v
    change 0 < timeSpeed ⟨x,v⟩ ^ 2 +
      form.eval₂ x.2 w.2 (P.complexStructure.tangentEndomorphism x w.2)
    by_cases h : w.2 = 0
    · have h₀ : timeSpeed ⟨x,v⟩ ≠ 0 := by
        intro hz
        have htime : timeSpeed ⟨x,v⟩ = NormedSpace.fromTangentSpace x.1 w.1 := by
          simp only [timeSpeed,mvfderiv,mfderiv_fst,ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe,w,Manifold.tangentSpaceProdEquiv_apply]
          rfl
        have hw₁ : w.1 = 0 := (NormedSpace.fromTangentSpace x.1).injective (by simpa only [map_zero] using htime.symm.trans hz)
        apply hv
        apply (Manifold.tangentSpaceProdEquiv x).injective
        exact (Prod.ext hw₁ h).trans (map_zero _).symm
      rw [h,map_zero]
      simp only [SmoothBundleForm.eval₂_zero_left,add_zero]
      exact sq_pos_of_ne_zero h₀
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (P.tame _ _ _ h)
  obtain ⟨C,hC,hbound⟩ := ContinuationCentralSmallEnergy.exists_uniform_tangent_quadratic_domination
    hf hg hF hG hpos (isCompact_Icc.prod hK)
  refine ⟨C,hC,fun t ht x hx v ↦ ?_⟩
  let w : TangentSpace PI (t,x) := (Manifold.tangentSpaceProdEquiv (t,x)).symm (0,v)
  have h := hbound (t,x) ⟨ht,hx⟩ w
  have hTime0 : timeSpeed ⟨(t,x),w⟩ = 0 := by
    have hfst : mfderiv PI 𝓘(ℝ) (Prod.fst : ℝ × M → ℝ) (t,x) w = 0 := by
      rw [mfderiv_fst]
      simp only [w,Manifold.tangentSpaceProdEquiv]
      rfl
    change NormedSpace.fromTangentSpace t
      (mfderiv PI 𝓘(ℝ) (Prod.fst : ℝ × M → ℝ) (t,x) w) = 0
    rw [hfst,map_zero]
  simpa only [g,f,hTime0,zero_pow (by decide : 2 ≠ 0),zero_add,w,
    ContinuousLinearEquiv.apply_symm_apply] using h


/-- The actual smooth zero-H autonomous limit has native vertical derivative
coercivity on every interior point, with one constant for its retained
compact target. No strip compactification or chosen global frame is used. -/
theorem exists_compact_zeroH_vertical_density_bound (P : Floer.StripData form)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ,Y) ∞ i) {K : Set M} (hK : IsCompact K)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0) :
    ∃ C > 0, ∀ v : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ v Floer.closedStrip →
      MapsTo v Floer.closedStrip K →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ,ℝ × ℝ) I v z (0,1) =
          P.complexStructure.tangentEndomorphism (z.2,v z)
            (mfderiv 𝓘(ℝ,ℝ × ℝ) I v z (1,0))) →
      ∀ z ∈ Floer.openStrip,
        ‖fderivWithin ℝ (i ∘ v) Floer.closedStrip z (0,1)‖ ^ 2 ≤
          C * continuationLimitDensity (Floer.ContinuationData.ofStripData P) v z := by
  obtain ⟨C,hC,hbound⟩ := exists_compact_family_vertical_tame_bound P hi hK
  refine ⟨C,hC,fun v hv hvK hCR z hz ↦ ?_⟩
  have hN : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hvm : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) I v z :=
    (hv.contMDiffAt hN).mdifferentiableAt (by simp)
  have hchain : fderivWithin ℝ (i ∘ v) Floer.closedStrip z (0,1) =
      mvfderiv I i (v z) (mfderiv 𝓘(ℝ,ℝ × ℝ) I v z (0,1)) := by
    rw [fderivWithin_of_mem_nhds hN, ← mvfderiv_eq_fderiv_apply,
      mvfderiv_comp_apply z (hi.mdifferentiableAt (by simp)) hvm]
  have hHK : (fun x ↦ (Floer.ContinuationData.ofStripData P).hamiltonian (z,x)) =
      (fun _ ↦ (0 : ℝ)) := by
    funext x
    exact hH z.2 x
  have hdensity : continuationLimitDensity (Floer.ContinuationData.ofStripData P) v z =
      form.eval₂ (v z) (mfderiv 𝓘(ℝ,ℝ × ℝ) I v z (1,0))
        (P.complexStructure.tangentEndomorphism (z.2,v z)
          (mfderiv 𝓘(ℝ,ℝ × ℝ) I v z (1,0))) := by
    rw [continuationLimitDensity_eq_native,hHK,
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero,hCR z hz]
  rw [hchain,hCR z hz,hdensity]
  exact hbound z.2 (Ioo_subset_Icc_self hz) (v z)
    (hvK (Ioo_subset_Icc_self hz)) _

end NativeCoercivity

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.real_window_energy_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.real_window_energy_tendsto_zero

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.horizontal_tail_lipschitz_of_within_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.horizontal_tail_lipschitz_of_within_derivative

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_derivative_and_slice_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_derivative_and_slice_energy

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.transverse_slice_energy_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.transverse_slice_energy_integrable

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.transverse_slice_energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.transverse_slice_energy_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy_radius

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.slice_width_le_transverse_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.slice_width_le_transverse_density

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_vertical_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_vertical_density

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy_radius_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_slice_energy_radius_ae

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_vertical_density_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tail_slice_width_of_vertical_density_ae

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_family_vertical_tame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_family_vertical_tame_bound

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_zeroH_vertical_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_zeroH_vertical_density_bound
