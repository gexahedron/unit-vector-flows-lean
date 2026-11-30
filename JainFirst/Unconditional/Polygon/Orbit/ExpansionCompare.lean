module

public import JainFirst.Unconditional.Polygon.Orbit.CentreContinuity
import all JainFirst.DiscBoundaryExpansionBoundary

/-!
# Reduction of `ExpansionTransportCloseAt` to two analytic statements

`expandPoint d z = z · exp (i (rotationAngle d - Σⱼ arg (1 - z / ζⱼ(d)) / (n + 1)))`. For `‖z‖ ≤ 1`
it is `1`-Lipschitz in `z` up to the change of the phase, so (`norm_expandPoint_sub_le`)
`‖expandPoint d' z' - expandPoint d z‖ ≤ ‖z' - z‖ + |rot d' - rot d| + Σⱼ |argⱼ' - argⱼ| / (n + 1)`.

`expansionTransportCloseAt_of_components`: `ExpansionTransportCloseAt hn d₀ p₀` follows from
* `TransportUniformAt`: `Φₚ := discTransport p₀ ∘ discTransportInverse p` is uniformly close to the
  identity on the surface of the domain at `p` as `p → p₀`, and
* `TransportArgUniformAt`: for every puncture `j`, `arg (1 - Φₚ w / ζⱼ(p₀))` is uniformly close to
  `arg (1 - w / ζⱼ(p))` on that surface as `p → p₀`
(the rotation angle is continuous in `p`). Both remaining statements are about the normalized
source alone; near puncture `j`, `Φₚ` is, in output half-plane coordinates, an affine map with
positive real scale (`MovingAffineEnds.planeTransport_eq_affine_of_cutoff_one`), hence a boundary
preserving Möbius map sending `ζⱼ(p)` to `ζⱼ(p₀)` (whose difference quotient at the puncture has
argument `arg (ζⱼ(p₀)/ζⱼ(p))`), and away from the punctures it is jointly smooth in `(p, w)`
(`harmonicNormalizedSource_inverse_contDiffAt`).
-/

public noncomputable section

open Complex Filter Function Set Topology
open scoped BigOperators

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.DiscBoundaryExpansion

/-- **Lipschitz comparison of explicit expansions** on the closed disc. -/
theorem norm_expandPoint_sub_le {n : ℕ} (d d' : PolygonDomain n) {z z' : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖expandPoint d' z' - expandPoint d z‖ ≤ ‖z' - z‖ + |rotationAngle d' - rotationAngle d| +
      (∑ i, |(1 - z' / d'.puncture i).arg - (1 - z / d.puncture i).arg|) / (n + 1 : ℝ) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  set θ' : ℝ := rotationAngle d' - (∑ i, (1 - z' / d'.puncture i).arg) / (n + 1 : ℝ) with hθ'
  set θ : ℝ := rotationAngle d - (∑ i, (1 - z / d.puncture i).arg) / (n + 1 : ℝ) with hθ
  have hE' : expandPoint d' z' = z' * Complex.exp ((θ' : ℂ) * I) := rfl
  have hE : expandPoint d z = z * Complex.exp ((θ : ℂ) * I) := rfl
  have hsplit : Complex.exp ((θ' : ℂ) * I) - Complex.exp ((θ : ℂ) * I) =
      Complex.exp ((θ : ℂ) * I) * (Complex.exp (I * ((θ' - θ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hphase : ‖Complex.exp ((θ' : ℂ) * I) - Complex.exp ((θ : ℂ) * I)‖ ≤ |θ' - θ| := by
    rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))
  have hdiff : |θ' - θ| ≤ |rotationAngle d' - rotationAngle d| +
      (∑ i, |(1 - z' / d'.puncture i).arg - (1 - z / d.puncture i).arg|) / (n + 1 : ℝ) := by
    have : θ' - θ = (rotationAngle d' - rotationAngle d) -
        (∑ i, ((1 - z' / d'.puncture i).arg - (1 - z / d.puncture i).arg)) / (n + 1 : ℝ) := by
      rw [hθ', hθ, Finset.sum_sub_distrib]
      ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
  rw [hE', hE]
  calc ‖z' * Complex.exp ((θ' : ℂ) * I) - z * Complex.exp ((θ : ℂ) * I)‖
      = ‖(z' - z) * Complex.exp ((θ' : ℂ) * I) +
          z * (Complex.exp ((θ' : ℂ) * I) - Complex.exp ((θ : ℂ) * I))‖ := by ring_nf
    _ ≤ ‖z' - z‖ + |θ' - θ| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        · rw [norm_mul]
          exact (mul_le_mul hz hphase (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ ≤ _ := by linarith

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "Src" => harmonicNormalizedSource hn d₀

/-- **Uniform closeness of the transition to the identity** (first remaining statement of
package 2): `discTransport p₀ ∘ discTransportInverse p` is uniformly close to the identity on the
surface at `p`, as `p → p₀`. -/
@[expose] def TransportUniformAt (p₀ : Fin (n - 2) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ p in 𝓝 p₀, ∀ w ∈ ((Src).domain p).surface,
    ‖(Src).discTransport p₀ ((Src).discTransportInverse p w) - w‖ < η

/-- **Uniform closeness of the puncture arguments** (second remaining statement of package 2). -/
@[expose] def TransportArgUniformAt (p₀ : Fin (n - 2) → ℝ) : Prop :=
  ∀ i : Fin (n + 1), ∀ η : ℝ, 0 < η → ∀ᶠ p in 𝓝 p₀, ∀ w ∈ ((Src).domain p).surface,
    |(1 - (Src).discTransport p₀ ((Src).discTransportInverse p w) /
        ((Src).domain p₀).puncture i).arg - (1 - w / ((Src).domain p).puncture i).arg| < η

/-- The rotation angle of the normalized source is continuous in the parameter. -/
theorem continuous_rotationAngle_source :
    Continuous (fun p ↦ rotationAngle ((Src).domain p)) := by
  have hA : Continuous (fun p ↦ ((Src).domain p).angle) :=
    (harmonicNormalizedSource_angle_contDiff hn d₀).continuous
  have hi (i : Fin (n + 1)) : Continuous (fun p ↦ ((Src).domain p).angle i) :=
    (continuous_apply i).comp hA
  unfold rotationAngle epsilon
  fun_prop

/-- **Reduction of package 2**: the two uniform statements give `ExpansionTransportCloseAt`. -/
theorem expansionTransportCloseAt_of_components (p₀ : Fin (n - 2) → ℝ)
    (hΦ : TransportUniformAt hn d₀ p₀) (hArg : TransportArgUniformAt hn d₀ p₀) :
    ExpansionTransportCloseAt hn d₀ p₀ := by
  intro η hη
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hη3 : 0 < η / 3 := by positivity
  have hrot : ∀ᶠ p in 𝓝 p₀,
      |rotationAngle ((Src).domain p₀) - rotationAngle ((Src).domain p)| < η / 3 := by
    have h := (continuous_rotationAngle_source hn d₀).continuousAt (x := p₀)
    have := Metric.tendsto_nhds.mp h (η / 3) hη3
    filter_upwards [this] with p hp
    rw [Real.dist_eq, abs_sub_comm] at hp
    exact hp
  have hargs : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin (n + 1), ∀ w ∈ ((Src).domain p).surface,
      |(1 - (Src).discTransport p₀ ((Src).discTransportInverse p w) /
          ((Src).domain p₀).puncture i).arg - (1 - w / ((Src).domain p).puncture i).arg| < η / 3 :=
    Filter.eventually_all.mpr fun i ↦ hArg i (η / 3) hη3
  filter_upwards [hΦ (η / 3) hη3, hrot, hargs] with p hp hr ha w hw
  have hz : ‖w‖ ≤ 1 := by
    have h := hw.1
    simpa [closedDisc] using h
  refine (norm_expandPoint_sub_le _ _ hz).trans_lt ?_
  have hsum : (∑ i, |(1 - (Src).discTransport p₀ ((Src).discTransportInverse p w) /
      ((Src).domain p₀).puncture i).arg - (1 - w / ((Src).domain p).puncture i).arg|) / (n + 1 : ℝ) <
        η / 3 := by
    rw [div_lt_iff₀ hN]
    calc _ < ∑ _i : Fin (n + 1), η / 3 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ha i w hw
      _ = η / 3 * (n + 1) := by simp [Finset.sum_const, mul_comm]
  linarith [hp w hw, hr]

end JainFirst.Unconditional.Polygon.Orbit
