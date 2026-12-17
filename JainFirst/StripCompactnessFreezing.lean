module

public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling
import Mathlib.Analysis.Complex.RealDeriv
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Freezing time-dependent coefficients at a strip bubble

Under a shrinking source rescaling the time coordinate tends to its attaching
time. Joint smoothness gives convergence of every source and target derivative
of the rescaled coefficients. At a boundary, equality of the boundary slice
with the fixed disc structure suffices; an open collar condition is unnecessary.

These are coefficient convergence results. They do not assert extraction of a
solution or convergence of derivatives of the solutions.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StripCompactness

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smoothness gives convergence in every source and target derivative after
freezing the strip time. Smoothness is needed only on an open coordinate window. -/
theorem tendstoContDiffAt_time_rescaling
    {A : ℝ × V → F} {U : Set (ℝ × V)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {t ε : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (hε : Tendsto ε atTop (𝓝 0))
    (k : ℕ) (p : ℂ × V) (hp : (t₀, p.2) ∈ U) :
    TendstoContDiffAt ℝ k (fun n (q : ℂ × V) ↦ A (t n + ε n * q.1.im, q.2))
      (fun q : ℂ × V ↦ A (t₀, q.2)) atTop p := by
  let g : (ℂ × V) × (ℝ × ℝ) → ℝ × V :=
    fun q ↦ (q.2.1 + q.2.2 * q.1.1.im, q.1.2)
  have hg : ContDiff ℝ ∞ g := by
    have him : ContDiff ℝ ∞ (fun q : (ℂ × V) × (ℝ × ℝ) ↦ q.1.1.im) :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    exact ((contDiff_fst.comp contDiff_snd).add
      ((contDiff_snd.comp contDiff_snd).mul him)).prodMk
        (contDiff_snd.comp contDiff_fst)
  let W := g ⁻¹' U
  have hW : IsOpen W := hU.preimage hg.continuous
  have hF : ContDiffOn ℝ ∞ (A ∘ g) W :=
    hA.comp hg.contDiffOn (mapsTo_preimage _ _)
  have hpW : (p, (t₀, 0)) ∈ W := by simpa [W, g] using hp
  have hparam : Tendsto (fun q : ℕ × (ℂ × V) ↦ (q.2, (t q.1, ε q.1)))
      (atTop ×ˢ 𝓝 p) (𝓝 (p, (t₀, 0))) :=
    tendsto_snd.prodMk_nhds ((ht.prodMk_nhds hε).comp tendsto_fst)
  refine tendstoContDiffAt_iff.2 fun j hj ↦ ?_
  have hcont := (hF.continuousOn_iteratedFDeriv_partial hW
    (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousAt (hW.mem_nhds hpW)
  simpa only [Function.comp_def, g, zero_mul, add_zero] using hcont.tendsto.comp hparam

/-- The rescaled Hamiltonian term tends to zero in every source and target
derivative. No vanishing condition on a boundary collar is used. -/
theorem tendstoContDiffAt_rescaled_perturbation
    {A : ℝ × V → F} {U : Set (ℝ × V)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {t ε : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (hε : Tendsto ε atTop (𝓝 0))
    (k : ℕ) (p : ℂ × V) (hp : (t₀, p.2) ∈ U) :
    TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) ↦ ε n • A (t n + ε n * q.1.im, q.2))
      (fun _ : ℂ × V ↦ (0 : F)) atTop p := by
  let g : (ℂ × V) × (ℝ × ℝ) → ℝ × V :=
    fun q ↦ (q.2.1 + q.2.2 * q.1.1.im, q.1.2)
  have hg : ContDiff ℝ ∞ g := by
    have him : ContDiff ℝ ∞ (fun q : (ℂ × V) × (ℝ × ℝ) ↦ q.1.1.im) :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    exact ((contDiff_fst.comp contDiff_snd).add
      ((contDiff_snd.comp contDiff_snd).mul him)).prodMk
        (contDiff_snd.comp contDiff_fst)
  let W := g ⁻¹' U
  have hW : IsOpen W := hU.preimage hg.continuous
  have hF : ContDiffOn ℝ ∞ (fun q ↦ q.2.2 • A (g q)) W :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.smul
      (hA.comp hg.contDiffOn (mapsTo_preimage _ _))
  have hpW : (p, (t₀, 0)) ∈ W := by simpa [W, g] using hp
  have hparam : Tendsto (fun q : ℕ × (ℂ × V) ↦ (q.2, (t q.1, ε q.1)))
      (atTop ×ˢ 𝓝 p) (𝓝 (p, (t₀, 0))) :=
    tendsto_snd.prodMk_nhds ((ht.prodMk_nhds hε).comp tendsto_fst)
  refine tendstoContDiffAt_iff.2 fun j _ ↦ ?_
  have hcont := (hF.continuousOn_iteratedFDeriv_partial hW
    (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousAt (hW.mem_nhds hpW)
  simpa only [Function.comp_def, g, zero_mul, add_zero, zero_smul] using
    hcont.tendsto.comp hparam

/-- A C¹ limit of rescaled equations solves the unperturbed equation at the
attaching time. This applies with within derivatives on a plane or half-plane.
The convergence of solutions is explicit; it is not inferred from value convergence. -/
theorem cauchyRiemann_of_rescaled_equations
    {J : ℝ × V → V →L[ℝ] V} {X : ℝ × V → V}
    {u : ℕ → ℂ → V} {v : ℂ → V} {S : Set ℂ} {z : ℂ}
    {t ε : ℕ → ℝ} {b : ℝ}
    (ht : Tendsto t atTop (𝓝 b)) (hε : Tendsto ε atTop (𝓝 0))
    (hJ : ContinuousAt J (b, v z)) (hX : ContinuousAt X (b, v z))
    (hval : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hder : Tendsto (fun n ↦ fderivWithin ℝ (u n) S z) atTop
      (𝓝 (fderivWithin ℝ v S z)))
    (heq : ∀ᶠ n in atTop, fderivWithin ℝ (u n) S z I =
      J (t n, u n z) (fderivWithin ℝ (u n) S z 1) + ε n • X (t n, u n z)) :
    fderivWithin ℝ v S z I = J (b, v z) (fderivWithin ℝ v S z 1) := by
  have hpoint := ht.prodMk_nhds hval
  have hleft := ((ContinuousLinearMap.apply ℝ V I).continuous.tendsto _).comp hder
  have hone := ((ContinuousLinearMap.apply ℝ V (1 : ℂ)).continuous.tendsto _).comp hder
  have happ : Continuous (fun p : (V →L[ℝ] V) × V ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hright := ((happ.tendsto _).comp
    ((hJ.tendsto.comp hpoint).prodMk_nhds hone)).add
      (hε.smul (hX.tendsto.comp hpoint))
  apply tendsto_nhds_unique hleft
  simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.apply_apply] using
    hright.congr' (heq.mono fun _ hn ↦ hn.symm)

/-- Freezing at a prescribed boundary slice gives the fixed bubble coefficients in
every derivative. The equality is assumed only on that slice of the coordinate window. -/
theorem tendstoContDiffAt_boundary_rescaling
    {A : ℝ × V → F} {A₀ : V → F} {U : Set (ℝ × V)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) {b : ℝ}
    (hboundary : ∀ x, (b, x) ∈ U → A (b, x) = A₀ x)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (k : ℕ) (p : ℂ × V) (hp : (b, p.2) ∈ U) :
    TendstoContDiffAt ℝ k (fun n (q : ℂ × V) ↦ A (b + ε n * q.1.im, q.2))
      (fun q : ℂ × V ↦ A₀ q.2) atTop p := by
  have h := tendstoContDiffAt_time_rescaling hU hA tendsto_const_nhds hε k p hp
  apply h.congr_of_eventuallyEq (EventuallyEq.rfl)
  have hnear : {q : ℂ × V | (b, q.2) ∈ U} ∈ 𝓝 p :=
    (hU.preimage (continuous_const.prodMk continuous_snd)).mem_nhds hp
  filter_upwards [hnear] with q hq using hboundary q.2 hq

/-- Lower boundary rescalings retain exactly the prescribed boundary structure.
No equality of the coefficients on an open boundary collar is assumed. -/
theorem tendstoContDiffAt_lower_boundary_coefficients
    {A : ℝ × V → F} {A₀ : V → F} {U : Set (ℝ × V)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hboundary : ∀ x, (0, x) ∈ U → A (0, x) = A₀ x)
    {s ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (k : ℕ) (p : ℂ × V) (hp : (0, p.2) ∈ U) :
    TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) ↦ A ((lowerRescale (s n) (ε n) q.1).im, q.2))
      (fun q : ℂ × V ↦ A₀ q.2) atTop p := by
  simpa only [lowerRescale, add_im, ofReal_im, zero_add, real_smul, mul_im,
    ofReal_re, zero_mul, add_zero] using
    tendstoContDiffAt_boundary_rescaling hU hA hboundary hε k p hp

/-- Upper boundary rescalings also retain the prescribed boundary structure; the
holomorphic rotation changes the sign of the shrinking time scale. -/
theorem tendstoContDiffAt_upper_boundary_coefficients
    {A : ℝ × V → F} {A₀ : V → F} {U : Set (ℝ × V)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hboundary : ∀ x, (1, x) ∈ U → A (1, x) = A₀ x)
    {s ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (k : ℕ) (p : ℂ × V) (hp : (1, p.2) ∈ U) :
    TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) ↦ A ((upperRescale (s n) (ε n) q.1).im, q.2))
      (fun q : ℂ × V ↦ A₀ q.2) atTop p := by
  have hε' : Tendsto (fun n ↦ -ε n) atTop (𝓝 0) := by simpa using hε.neg
  simpa only [upperRescale, sub_im, add_im, ofReal_im, I_im, zero_add,
    real_smul, mul_im, ofReal_re, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg] using
    tendstoContDiffAt_boundary_rescaling hU hA hboundary hε' k p hp

end JainFirst.StripCompactness
