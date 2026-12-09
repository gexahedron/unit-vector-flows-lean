module

public import JainFirst.Unconditional.Polygon.Orbit.ExpansionCompare
public import JainFirst.NativeInterface.V2.HarmonicSourceAmbient
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicSourceAmbient
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportSurface
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.V2.AffineCollarCutoffs
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.Floer.AffineAnchoredEndCharts

/-!
# Uniform convergence of the normalized source transitions (package 1 of gate2-cover)

For the normalized source `Src := harmonicNormalizedSource hn d₀` and every admissible parameter
`p₀`, the two remaining statements of `Orbit/ExpansionCompare.lean` hold:

* `transportUniformAt`: `TransportUniformAt hn d₀ p₀`;
* `transportArgUniformAt`: `TransportArgUniformAt hn d₀ p₀`;

hence `selected_hE`, of exactly the type of the `hE` argument of
`Orbit.selected_directCountPremises`.

Method. Substitute `w = τ_p z` (`τ_p := (Src).discTransport p`, a bijection of the reference
surface onto the surface at `p` for admissible `p`). Both statements then compare `τ_{p₀} z` with
`τ_p z` for `z` on the fixed reference surface. The raw formula of `τ` is jointly continuous at
every point `(p, z)` with `z` in the closed disc away from the output mark `ζ₀` (including the
input marks, where it takes the value of the moving mark). Near `ζ₀` the transport is, on the
selected output cap, the boundary preserving Möbius map `outputExtension` (explicit, continuous on
the whole closed disc). The closed disc is covered by finitely many compact pieces on each of
which a continuous formula is available, and uniform convergence follows from joint continuity on
compact sets (`eventually_forall_dist_lt_of_continuousAt`). For the arguments, `1 - τ_p z/ζᵢ(p)`
is factored as `Φ(p, z) · h(z)` with `Φ` jointly continuous and nonvanishing at `p₀` (on the cap
of `ζᵢ` the explicit Möbius difference quotient, `outputQuotient` or `inputQuotient`), and the
argument difference is the argument of `Φ(p₀, z)/Φ(p, z)` (both factors have positive real part).
-/

public noncomputable section

open Complex Filter Function Metric Set Topology TauCeti

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! ### Generic uniform convergence on compact sets -/

/-- Joint continuity at `{x₀} × K`, `K` compact, gives uniform convergence on `K`. -/
theorem eventually_forall_dist_lt_of_continuousAt {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PseudoMetricSpace Z] {K : Set Y} (hK : IsCompact K) {F : X × Y → Z}
    {x₀ : X} (hF : ∀ y ∈ K, ContinuousAt F (x₀, y)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, dist (F (x, y)) (F (x₀, y)) < η := by
  refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
  have h1 : ∀ᶠ z in 𝓝 (x₀, y), F z ∈ ball (F (x₀, y)) (η / 2) :=
    (hF y hy).eventually_mem (ball_mem_nhds _ (half_pos hη))
  have hc : ContinuousAt (fun z : X × Y ↦ F (x₀, z.2)) (x₀, y) :=
    ContinuousAt.comp (g := F) (f := fun z : X × Y ↦ (x₀, z.2)) (hF y hy)
      (continuous_const.prodMk continuous_snd).continuousAt
  have h2 : ∀ᶠ z in 𝓝 (x₀, y), F (x₀, z.2) ∈ ball (F (x₀, y)) (η / 2) :=
    hc.eventually_mem (ball_mem_nhds _ (half_pos hη))
  filter_upwards [h1, h2] with z hz1 hz2
  rw [mem_ball] at hz1 hz2
  calc dist (F (z.1, z.2)) (F (x₀, z.2)) ≤ dist (F z) (F (x₀, y)) + dist (F (x₀, z.2)) (F (x₀, y)) :=
        dist_triangle_right _ _ _
    _ < η := by linarith

/-- Arguments of quotients of a jointly continuous nonvanishing function, uniformly on a compact. -/
theorem eventually_forall_abs_arg_div_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {Φ : X × Y → ℂ} {x₀ : X}
    (hΦ : ∀ y ∈ K, ContinuousAt Φ (x₀, y)) (h0 : ∀ y ∈ K, Φ (x₀, y) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, |(Φ (x₀, y) / Φ (x, y)).arg| < η := by
  let R : X × Y → ℝ := fun z ↦ (Φ (x₀, z.2) / Φ z).arg
  have hR : ∀ y ∈ K, ContinuousAt R (x₀, y) := by
    intro y hy
    have hc : ContinuousAt (fun z : X × Y ↦ Φ (x₀, z.2)) (x₀, y) :=
      ContinuousAt.comp (g := Φ) (f := fun z : X × Y ↦ (x₀, z.2)) (hΦ y hy)
        (continuous_const.prodMk continuous_snd).continuousAt
    have hq : ContinuousAt (fun z : X × Y ↦ Φ (x₀, z.2) / Φ z) (x₀, y) :=
      hc.div (hΦ y hy) (h0 y hy)
    have harg : ContinuousAt arg (Φ (x₀, y) / Φ (x₀, y)) := by
      rw [div_self (h0 y hy)]
      exact continuousAt_arg one_mem_slitPlane
    exact ContinuousAt.comp (g := arg) harg hq
  have hmain := eventually_forall_dist_lt_of_continuousAt hK hR hη
  filter_upwards [hmain] with x hx y hy
  have hR0 : R (x₀, y) = 0 := by
    change (Φ (x₀, y) / Φ (x₀, y)).arg = 0
    rw [div_self (h0 y hy), arg_one]
  have h := hx y hy
  rw [hR0, Real.dist_eq, sub_zero] at h
  exact h

/-- For complex numbers with positive real part, the argument is additive on quotients. -/
theorem arg_sub_arg_eq_arg_div {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a.arg - b.arg = (a / b).arg := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hA := abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have hB := abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  obtain ⟨hA1, hA2⟩ := abs_lt.1 hA
  obtain ⟨hB1, hB2⟩ := abs_lt.1 hB
  have hpi := Real.pi_pos
  have hBpi : b.arg ≠ Real.pi := by
    intro h
    rw [h] at hB2
    linarith
  have hinv : b⁻¹.arg = -b.arg := by
    rw [arg_inv]
    split_ifs with h
    · exact absurd h hBpi
    · rfl
  have hmem : a.arg + b⁻¹.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [hinv]
    constructor <;> linarith
  rw [div_eq_mul_inv, arg_mul ha0 (inv_ne_zero hb0) hmem, hinv, sub_eq_add_neg]

/-- On the punctured closed disc, `1 - x/ζ` has positive real part for every puncture `ζ`. -/
theorem re_one_sub_div_puncture_pos {m : ℕ} (d : PolygonDomain m) (i : Fin (m + 1)) {x : ℂ}
    (hx : x ∈ d.surface) : 0 < (1 - x / d.puncture i).re := by
  have hζ : ‖d.puncture i‖ = 1 := by
    have h := d.puncture_mem_discBoundary i
    rwa [discBoundary, mem_sphere_zero_iff_norm] at h
  have hζ0 : d.puncture i ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact zero_ne_one hζ
  have hy : ‖x / d.puncture i‖ ≤ 1 := by
    rw [norm_div, hζ, div_one]
    simpa [closedDisc] using hx.1
  have hy1 : x / d.puncture i ≠ 1 := by
    intro h
    exact hx.2 ⟨i, ((div_eq_one_iff_eq hζ0).1 h).symm⟩
  set y := x / d.puncture i
  rw [sub_re, one_re, sub_pos]
  by_contra hle'
  have hle := not_lt.1 hle'
  have hn : normSq y ≤ 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg y]
  rw [normSq_apply] at hn
  have him2 : y.im * y.im ≤ 0 := by nlinarith
  have him : y.im = 0 := mul_self_eq_zero.1 (le_antisymm him2 (mul_self_nonneg _))
  have hre : y.re = 1 := by nlinarith
  exact hy1 (Complex.ext hre him)

theorem ne_of_le_norm_sub {z w : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖z - w‖) : z ≠ w := by
  rintro rfl
  rw [sub_self, norm_zero] at h
  linarith

theorem one_sub_div_ne_zero {a b : ℂ} (hb : b ≠ 0) (hab : a ≠ b) : 1 - a / b ≠ 0 := by
  intro h
  exact hab ((div_eq_one_iff_eq hb).1 (sub_eq_zero.1 h).symm)


/-- Factorized form of the argument estimate on one compact piece. -/
theorem eventually_arg_ratio_of_factor {X : Type*} [TopologicalSpace X] {S K : Set ℂ}
    (hK : IsCompact K) (g : X → ℂ → ℂ) (Φ : X × ℂ → ℂ) (h : ℂ → ℂ) {x₀ : X}
    (hc : ∀ z ∈ K, ContinuousAt Φ (x₀, z)) (hne : ∀ z ∈ K, Φ (x₀, z) ≠ 0)
    (hid : ∀ x, ∀ z ∈ K, z ∈ S → g x z = Φ (x, z) * h z) (hh : ∀ z ∈ K, z ∈ S → h z ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ z ∈ K, z ∈ S → |(g x₀ z / g x z).arg| < η := by
  filter_upwards [eventually_forall_abs_arg_div_lt hK hc hne hη] with x hx z hz hS
  rw [hid x₀ z hz hS, hid x z hz hS, mul_div_mul_right _ _ (hh z hz hS)]
  exact hx z hz

theorem ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) : a ≠ 0 := fun h ↦ by simp [h] at ha

/-! ### Möbius algebra of the output cap -/

/-- Numerator of `cayley (a + s · inverseCayley u)`. -/
def mobNum (a s : ℝ) (u : ℂ) : ℂ :=
  ((a : ℂ) + ((s : ℂ) - 1) * I) + u * (-(a : ℂ) + ((s : ℂ) + 1) * I)

/-- Denominator of `cayley (a + s · inverseCayley u)`. -/
def mobDen (a s : ℝ) (u : ℂ) : ℂ :=
  ((a : ℂ) + ((s : ℂ) + 1) * I) + u * (-(a : ℂ) + ((s : ℂ) - 1) * I)

theorem continuous_mobNum : Continuous (fun x : ℝ × ℝ × ℂ ↦ mobNum x.1 x.2.1 x.2.2) := by
  unfold mobNum
  fun_prop

theorem continuous_mobDen : Continuous (fun x : ℝ × ℝ × ℂ ↦ mobDen x.1 x.2.1 x.2.2) := by
  unfold mobDen
  fun_prop

theorem mobDen_ne_zero (a s : ℝ) (hs : 0 < s) {u : ℂ} (hu : ‖u‖ ≤ 1) : mobDen a s u ≠ 0 := by
  intro h
  have h' : ((a : ℂ) + ((s : ℂ) + 1) * I) = -(u * (-(a : ℂ) + ((s : ℂ) - 1) * I)) := by
    unfold mobDen at h
    linear_combination h
  have hn := congrArg normSq h'
  rw [normSq_neg, normSq_mul] at hn
  have e1 : normSq ((a : ℂ) + ((s : ℂ) + 1) * I) = a ^ 2 + (s + 1) ^ 2 := by
    rw [show ((s : ℂ) + 1) = ((s + 1 : ℝ) : ℂ) by push_cast; ring, normSq_add_mul_I]
  have e2 : normSq (-(a : ℂ) + ((s : ℂ) - 1) * I) = a ^ 2 + (s - 1) ^ 2 := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; ring,
      show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring, normSq_add_mul_I]
    ring
  have hu2 : normSq u ≤ 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  rw [e1, e2] at hn
  have hle := mul_le_mul_of_nonneg_right hu2 (by positivity : (0 : ℝ) ≤ a ^ 2 + (s - 1) ^ 2)
  nlinarith

private theorem cayley_affine_inverseCayley (a s : ℝ) {u : ℂ} (hu1 : u ≠ 1) :
    cayley ((a : ℂ) + (s : ℂ) * inverseCayley u) = mobNum a s u / mobDen a s u := by
  have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  unfold cayley inverseCayley
  have e1 : (a : ℂ) + (s : ℂ) * (I * (1 + u) / (1 - u)) - I = mobNum a s u / (1 - u) := by
    unfold mobNum
    field_simp
    ring
  have e2 : (a : ℂ) + (s : ℂ) * (I * (1 + u) / (1 - u)) + I = mobDen a s u / (1 - u) := by
    unfold mobDen
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

/-- The general Cayley quotient identity behind the input caps. -/
private theorem one_sub_cayley_div_cayley (W x y s : ℂ) (hW : W + I ≠ 0)
    (hx' : x - I ≠ 0) (hy' : y - I ≠ 0) (hA : y + s * (W - x) + I ≠ 0) :
    1 - cayley (y + s * (W - x)) / cayley y =
      s * (W + I) * (x - I) / ((y + s * (W - x) + I) * (y - I)) * (1 - cayley W / cayley x) := by
  unfold cayley
  field_simp
  ring

private theorem fromOutputHalfPlane_eq {m : ℕ} (d : PolygonDomain m) (w : ℂ) :
    fromOutputHalfPlane d w = d.puncture 0 * cayley w := by
  rw [fromOutputHalfPlane, DomainTree.outputFrame_invFun_eq]

theorem fromOutputHalfPlane_finiteCoordinate {m : ℕ} (d : PolygonDomain m) (j : Fin m) :
    fromOutputHalfPlane d (finiteCoordinate d j) = d.puncture j.succ := by
  rw [fromOutputHalfPlane]
  have h := outputFrame_input d j
  change (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d j)) = _
  rw [← h, (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary _))]

theorem puncture_norm {m : ℕ} (d : PolygonDomain m) (i : Fin (m + 1)) : ‖d.puncture i‖ = 1 := by
  have h := d.puncture_mem_discBoundary i
  rwa [discBoundary, mem_sphere_zero_iff_norm] at h

theorem puncture_ne_zero {m : ℕ} (d : PolygonDomain m) (i : Fin (m + 1)) : d.puncture i ≠ 0 := by
  intro h
  have := puncture_norm d i
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem outputFrame_ne_one {m : ℕ} (d : PolygonDomain m) {z : ℂ} (hz : z ∈ closedDisc)
    (hz0 : z ≠ d.puncture 0) : (outputFrame d).toFun z ≠ 1 := by
  intro h
  apply hz0
  have h' := congrArg (outputFrame d).invFun (h.trans (outputFrame_output d).symm)
  rwa [(outputFrame d).inverse.1 hz,
    (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))] at h'

theorem outputHalfPlaneCoordinate_im_nonneg_of_ne {m : ℕ} (d : PolygonDomain m) {z : ℂ}
    (hz : z ∈ closedDisc) (hz0 : z ≠ d.puncture 0) : 0 ≤ (outputHalfPlaneCoordinate d z).im :=
  inverseCayley_im_nonneg ((outputFrame d).mapsTo_closed hz) (outputFrame_ne_one d hz hz0)

theorem continuousAt_outputHalfPlaneCoordinate_of_ne {m : ℕ} (d : PolygonDomain m) {z : ℂ}
    (hz : z ∈ closedDisc) (hz0 : z ≠ d.puncture 0) :
    ContinuousAt (outputHalfPlaneCoordinate d) z := by
  have hF : Continuous (outputFrame d).toFun := by
    have : (outputFrame d).toFun = fun w ↦ (d.puncture 0)⁻¹ * w := by
      funext w
      exact DomainTree.outputFrame_toFun_eq d w
    rw [this]
    fun_prop
  exact ContinuousAt.comp (g := inverseCayley)
    (contDiffAt_inverseCayley (outputFrame_ne_one d hz hz0)).continuousAt hF.continuousAt

/-! ### The normalized source -/

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n - 2) → ℝ)

/-- Real intercept of the output affine map of the transport. -/
def outA (p : B) : ℝ :=
  ((Src).radii p).center 0 - (Src).collarScale p 0 * (Src).referenceRadii.center 0

/-- Scale of the output affine map of the transport. -/
def outS (p : B) : ℝ := (Src).collarScale p 0

/-- The explicit Möbius formula of the transport on the output cap (continuous on the closed disc). -/
def outputExtension (q : B × ℂ) : ℂ :=
  ((Src).domain q.1).puncture 0 *
    (mobNum (outA hn d₀ q.1) (outS hn d₀ q.1) (q.2 / d₀.val.puncture 0) /
      mobDen (outA hn d₀ q.1) (outS hn d₀ q.1) (q.2 / d₀.val.puncture 0))

/-- Radius of the output cap neighbourhood of the reference output mark. -/
def outputRadius : ℝ :=
  1 / ((Src).referenceRadii.output + ‖((Src).referenceRadii.center 0 : ℂ)‖ + 1)

theorem outputRadius_pos : 0 < outputRadius hn d₀ := by
  have hO : 0 < (Src).referenceRadii.output := (Src).referenceRadii.radius_pos 0
  unfold outputRadius
  positivity

theorem continuous_puncture_source (i : Fin (n + 1)) :
    Continuous (fun p : B ↦ ((Src).domain p).puncture i) := by
  have hA : Continuous (fun p : B ↦ ((Src).domain p).angle i) :=
    (continuous_apply i).comp (harmonicNormalizedSource_angle_contDiff hn d₀).continuous
  change Continuous (fun p : B ↦ Complex.exp ((((Src).domain p).angle i : ℂ) * I))
  fun_prop

theorem continuous_outA : Continuous (outA hn d₀) := by
  unfold outA
  exact (harmonicNormalizedSource_center_contDiff hn d₀ 0).continuous.sub
    (((Src).collarScale_contDiff (harmonicNormalizedSource_radius_contDiff hn d₀) 0).continuous.mul
      continuous_const)

theorem continuous_outS : Continuous (outS hn d₀) :=
  ((Src).collarScale_contDiff (harmonicNormalizedSource_radius_contDiff hn d₀) 0).continuous

theorem outS_pos (p : B) : 0 < outS hn d₀ p := (Src).collarScale_pos p 0

theorem continuous_outputMob_args :
    Continuous (fun q : B × ℂ ↦ (outA hn d₀ q.1, outS hn d₀ q.1, q.2 / d₀.val.puncture 0)) :=
  ((continuous_outA hn d₀).comp continuous_fst).prodMk
    (((continuous_outS hn d₀).comp continuous_fst).prodMk (continuous_snd.div_const _))

theorem mobDen_source_ne_zero (q : B × ℂ) (hz : ‖q.2‖ ≤ 1) :
    mobDen (outA hn d₀ q.1) (outS hn d₀ q.1) (q.2 / d₀.val.puncture 0) ≠ 0 :=
  mobDen_ne_zero _ _ (outS_pos hn d₀ q.1)
    (by rw [norm_div, puncture_norm, div_one]; exact hz)

theorem continuousAt_outputExtension (p : B) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (outputExtension hn d₀) (p, z) := by
  have hN := (continuous_mobNum.comp (continuous_outputMob_args hn d₀)).continuousAt (x := (p, z))
  have hD := (continuous_mobDen.comp (continuous_outputMob_args hn d₀)).continuousAt (x := (p, z))
  have hζ := ((continuous_puncture_source hn d₀ 0).comp continuous_fst).continuousAt (x := (p, z))
  exact hζ.mul (hN.div hD (mobDen_source_ne_zero hn d₀ (p, z) hz))

theorem outputExtension_mark (p : B) :
    outputExtension hn d₀ (p, d₀.val.puncture 0) = ((Src).domain p).puncture 0 := by
  have hN : mobNum (outA hn d₀ p) (outS hn d₀ p) 1 = mobDen (outA hn d₀ p) (outS hn d₀ p) 1 := by
    unfold mobNum mobDen
    ring
  have hD : mobDen (outA hn d₀ p) (outS hn d₀ p) 1 ≠ 0 :=
    mobDen_ne_zero _ _ (outS_pos hn d₀ p) (by simp)
  simp only [outputExtension, div_self (puncture_ne_zero d₀.val 0), hN, div_self hD, mul_one]

/-- On the output cap neighbourhood, the half-plane coordinate lies in the selected output cap. -/
theorem output_cap_bound {z : ℂ} (hz0 : z ≠ d₀.val.puncture 0)
    (hr : ‖z - d₀.val.puncture 0‖ ≤ outputRadius hn d₀) :
    (Src).referenceRadii.output ≤
      ‖outputHalfPlaneCoordinate d₀.val z - ((Src).referenceRadii.center 0 : ℂ)‖ := by
  set ζ := d₀.val.puncture 0 with hζdef
  have hζ : ‖ζ‖ = 1 := puncture_norm d₀.val 0
  have hζ0 : ζ ≠ 0 := puncture_ne_zero d₀.val 0
  set O := (Src).referenceRadii.output
  set c : ℂ := ((Src).referenceRadii.center 0 : ℂ)
  have hO : 0 < O := (Src).referenceRadii.radius_pos 0
  set u := ζ⁻¹ * z with hu
  have hW : outputHalfPlaneCoordinate d₀.val z = I * (1 + u) / (1 - u) := by
    rw [outputHalfPlaneCoordinate, DomainTree.outputFrame_toFun_eq]
    rfl
  have ht : ‖1 - u‖ = ‖z - ζ‖ := by
    have e : 1 - u = ζ⁻¹ * (ζ - z) := by
      rw [hu, mul_sub, inv_mul_cancel₀ hζ0]
    rw [e, norm_mul, norm_inv, hζ, inv_one, one_mul, norm_sub_rev]
  have htpos : 0 < ‖1 - u‖ := by
    rw [ht]
    exact norm_pos_iff.2 (sub_ne_zero.2 hz0)
  have hden : 0 < O + ‖c‖ + 1 := by positivity
  have hr' : ‖1 - u‖ * (O + ‖c‖ + 1) ≤ 1 := by
    rw [ht]
    have h := hr
    unfold outputRadius at h
    rwa [le_div_iff₀ hden] at h
  have ht1 : ‖1 - u‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have h1u : 1 ≤ ‖1 + u‖ := by
    have e : (1 : ℂ) + u = 2 - (1 - u) := by ring
    have h := norm_sub_norm_le (2 : ℂ) (1 - u)
    rw [e]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hWn : O + ‖c‖ + 1 ≤ ‖I * (1 + u) / (1 - u)‖ := by
    rw [norm_div, norm_mul, norm_I, one_mul, le_div_iff₀ htpos]
    nlinarith
  rw [hW]
  have h := norm_sub_norm_le (I * (1 + u) / (1 - u)) c
  linarith

/-- On the output cap the transport is the explicit Möbius formula (for every parameter). -/
theorem discTransport_eq_outputExtension (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface)
    (hr : ‖z - d₀.val.puncture 0‖ ≤ outputRadius hn d₀) :
    (Src).discTransport p z = outputExtension hn d₀ (p, z) := by
  have hz0 : z ≠ d₀.val.puncture 0 := fun h ↦ hz.2 ⟨0, h.symm⟩
  have hcap := output_cap_bound hn d₀ hz0 hr
  set W := outputHalfPlaneCoordinate d₀.val z with hWdef
  have hcut : (Src).referenceRadii.collarCutoff 0 W = 1 := by
    change (Src).referenceRadii.outputCutoff W = 1
    exact (Src).referenceRadii.outputCutoff_one hcap
  have hT := (Src).planeTransport_eq_affine_of_cutoff_one p W 0 hcut
  have hu1 := outputFrame_ne_one d₀.val hz.1 hz0
  have hframe : (outputFrame d₀.val).toFun z = z / d₀.val.puncture 0 := by
    rw [DomainTree.outputFrame_toFun_eq, div_eq_inv_mul]
  have hTa : (Src).planeTransport p W =
      (outA hn d₀ p : ℂ) + (outS hn d₀ p : ℂ) * inverseCayley ((outputFrame d₀.val).toFun z) := by
    rw [hT]
    simp only [outA, outS, real_smul, ofReal_sub, ofReal_mul]
    rw [hWdef, outputHalfPlaneCoordinate]
    ring
  change fromOutputHalfPlane ((Src).domain p) ((Src).planeTransport p W) = _
  rw [fromOutputHalfPlane_eq, hTa, cayley_affine_inverseCayley _ _ hu1,
    hframe]
  rfl

/-- The raw transport formula is jointly continuous away from the reference output mark. -/
theorem continuousAt_discTransport_of_ne (p : B) {z : ℂ} (hz : z ∈ closedDisc)
    (hz0 : z ≠ d₀.val.puncture 0) :
    ContinuousAt (fun q : B × ℂ ↦ (Src).discTransport q.1 q.2) (p, z) := by
  apply (harmonicSourceTransport_contDiffAt_of_guard hn d₀ _).continuousAt
  have hW := outputHalfPlaneCoordinate_im_nonneg_of_ne d₀.val hz hz0
  exact ⟨outputFrame_ne_one d₀.val hz hz0, add_I_ne_zero_of_im_nonneg hW,
    add_I_ne_zero_of_im_nonneg (((Src).planeTransport_im_nonneg_iff p _).2 hW)⟩

/-- At an input mark the raw formula takes the value of the moving mark. -/
theorem discTransport_input_mark (p : B) (j : Fin n) :
    (Src).discTransport p (d₀.val.puncture j.succ) = ((Src).domain p).puncture j.succ := by
  change fromOutputHalfPlane ((Src).domain p)
    ((Src).planeTransport p (outputHalfPlaneCoordinate d₀.val (d₀.val.puncture j.succ))) = _
  rw [AffineEndRadii.framed_finite_mark]
  have h := (Src).planeTransport_mark p j
  change (Src).planeTransport p (finiteCoordinate d₀.val j) = _ at h
  rw [h, fromOutputHalfPlane_finiteCoordinate]

theorem ofReal_sub_I_ne_zero (x : ℝ) : (x : ℂ) - I ≠ 0 := by
  intro h
  have := congrArg im h
  simp at this

theorem affine_im_nonneg (x y s : ℝ) (hs : 0 ≤ s) {W : ℂ} (hW : 0 ≤ W.im) :
    0 ≤ ((y : ℂ) + (s : ℂ) * (W - x)).im := by
  simp only [add_im, ofReal_im, mul_im, ofReal_re, sub_im, zero_mul, add_zero, zero_add, sub_zero]
  exact mul_nonneg hs hW

/-- No input mark lies in the output cap neighbourhood. -/
theorem outputRadius_lt_input_mark (k : Fin n) :
    outputRadius hn d₀ < ‖d₀.val.puncture k.succ - d₀.val.puncture 0‖ := by
  by_contra h'
  have h := not_lt.1 h'
  have hne : d₀.val.puncture k.succ ≠ d₀.val.puncture 0 := fun e ↦
    Fin.succ_ne_zero k (V4.polygonDomain_puncture_injective _ e)
  have hb := output_cap_bound hn d₀ hne h
  rw [AffineEndRadii.framed_finite_mark] at hb
  have hw : ‖((finiteCoordinate d₀.val k : ℝ) : ℂ) -
      (affineOutputAnchor d₀.val ((by decide : 1 ≤ 2).trans hn) : ℂ)‖ +
        2 * (Src).referenceRadii.input k < (Src).referenceRadii.output :=
    (Src).referenceRadii.output_wide k
  have hi := (Src).referenceRadii.input_pos k
  have hc : ((Src).referenceRadii.center 0 : ℂ) =
      (affineOutputAnchor d₀.val ((by decide : 1 ≤ 2).trans hn) : ℂ) := rfl
  rw [hc] at hb
  linarith

theorem mem_surface_of_output_near {z : ℂ} (hz : z ∈ closedDisc) (hz0 : z ≠ d₀.val.puncture 0)
    (hr : ‖z - d₀.val.puncture 0‖ ≤ outputRadius hn d₀) : z ∈ d₀.val.surface := by
  refine ⟨hz, ?_⟩
  rintro ⟨k, rfl⟩
  cases k using Fin.cases with
  | zero => exact hz0 rfl
  | succ k => exact absurd hr (not_le.2 (outputRadius_lt_input_mark hn d₀ k))

/-- `1 - τ_p z / ζᵢ(p)` does not vanish on the closed disc away from the reference marks `ζ₀`, `ζᵢ`
(at admissible `p`). -/
theorem one_sub_discTransport_div_ne_zero {p : B} (hp : p ∈ (Src).transportParameters)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ closedDisc) (hz0 : z ≠ d₀.val.puncture 0)
    (hzi : z ≠ d₀.val.puncture i) :
    1 - (Src).discTransport p z / ((Src).domain p).puncture i ≠ 0 := by
  by_cases hs : z ∈ d₀.val.surface
  · exact ne_zero_of_re_pos (re_one_sub_div_puncture_pos _ i ((Src).discTransport_mapsTo hp hs))
  · have hmem : z ∈ range d₀.val.puncture := by
      by_contra h
      exact hs ⟨hz, h⟩
    obtain ⟨k, rfl⟩ := hmem
    cases k using Fin.cases with
    | zero => exact absurd rfl hz0
    | succ k =>
      rw [discTransport_input_mark]
      refine one_sub_div_ne_zero (puncture_ne_zero _ i) ?_
      intro h
      exact hzi (congrArg _ (V4.polygonDomain_puncture_injective _ h))

theorem continuousAt_one_sub_discTransport_div (i : Fin (n + 1)) (p : B) {z : ℂ}
    (hz : z ∈ closedDisc) (hz0 : z ≠ d₀.val.puncture 0) :
    ContinuousAt (fun q : B × ℂ ↦ 1 - (Src).discTransport q.1 q.2 / ((Src).domain q.1).puncture i)
      (p, z) :=
  continuousAt_const.sub ((continuousAt_discTransport_of_ne hn d₀ p hz hz0).div
    ((continuous_puncture_source hn d₀ i).comp continuous_fst).continuousAt (puncture_ne_zero _ i))

/-! ### The output cap quotient (index `0`) -/

/-- The Möbius difference quotient of the transport at the output mark. -/
def outputQuotient (q : B × ℂ) : ℂ :=
  2 * I / mobDen (outA hn d₀ q.1) (outS hn d₀ q.1) (q.2 / d₀.val.puncture 0)

theorem one_sub_discTransport_div_output (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface)
    (hr : ‖z - d₀.val.puncture 0‖ ≤ outputRadius hn d₀) :
    1 - (Src).discTransport p z / ((Src).domain p).puncture 0 =
      outputQuotient hn d₀ (p, z) * (1 - z / d₀.val.puncture 0) := by
  rw [discTransport_eq_outputExtension hn d₀ p hz hr]
  have hD := mobDen_source_ne_zero hn d₀ (p, z) (by simpa [closedDisc] using hz.1)
  simp only [outputExtension, outputQuotient] at hD ⊢
  rw [mul_div_cancel_left₀ _ (puncture_ne_zero _ 0)]
  set a := outA hn d₀ p
  set s := outS hn d₀ p
  set u := z / d₀.val.puncture 0
  have key : mobDen a s u - mobNum a s u = 2 * I * (1 - u) := by
    unfold mobNum mobDen
    ring
  rw [one_sub_div hD, key]
  ring

theorem continuousAt_outputQuotient (p : B) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (outputQuotient hn d₀) (p, z) :=
  continuousAt_const.div
    ((continuous_mobDen.comp (continuous_outputMob_args hn d₀)).continuousAt (x := (p, z)))
    (mobDen_source_ne_zero hn d₀ (p, z) hz)

theorem outputQuotient_ne_zero (p : B) {z : ℂ} (hz : ‖z‖ ≤ 1) : outputQuotient hn d₀ (p, z) ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (mobDen_source_ne_zero hn d₀ (p, z) hz)

/-! ### The input cap quotients -/

/-- The Möbius difference quotient of the transport at input mark `j`. -/
def inputQuotient (j : Fin n) (q : B × ℂ) : ℂ :=
  ((Src).collarScale q.1 j.succ : ℂ) * (outputHalfPlaneCoordinate d₀.val q.2 + I) *
      ((finiteCoordinate d₀.val j : ℂ) - I) /
    (((finiteCoordinate ((Src).domain q.1) j : ℂ) +
        ((Src).collarScale q.1 j.succ : ℂ) *
          (outputHalfPlaneCoordinate d₀.val q.2 - finiteCoordinate d₀.val j) + I) *
      ((finiteCoordinate ((Src).domain q.1) j : ℂ) - I))

theorem one_sub_discTransport_div_input (p : B) (j : Fin n) {z : ℂ} (hz : z ∈ d₀.val.surface)
    (hcap : ‖outputHalfPlaneCoordinate d₀.val z - finiteCoordinate d₀.val j‖ ≤
      (Src).referenceRadii.input j) :
    1 - (Src).discTransport p z / ((Src).domain p).puncture j.succ =
      inputQuotient hn d₀ j (p, z) * (1 - z / d₀.val.puncture j.succ) := by
  set W := outputHalfPlaneCoordinate d₀.val z with hWdef
  have hWim : 0 ≤ W.im := outputHalfPlaneCoordinate_im_nonneg d₀.val hz
  have hcut : (Src).referenceRadii.collarCutoff j.succ W = 1 :=
    (Src).referenceRadii.collarCutoff_one_on_inputCap j hcap
  have hT := (Src).planeTransport_eq_affine_of_cutoff_one p W j.succ hcut
  set x : ℝ := finiteCoordinate d₀.val j with hx
  set y : ℝ := finiteCoordinate ((Src).domain p) j with hy
  set s : ℝ := (Src).collarScale p j.succ with hs
  have hs0 : 0 ≤ s := ((Src).collarScale_pos p j.succ).le
  have hTa : (Src).planeTransport p W = (y : ℂ) + (s : ℂ) * (W - x) := by
    rw [hT, real_smul]
    rfl
  have hζp := puncture_ne_zero ((Src).domain p) 0
  have hζr := puncture_ne_zero d₀.val 0
  have hFz : (Src).discTransport p z = ((Src).domain p).puncture 0 * cayley ((y : ℂ) + (s : ℂ) * (W - x)) := by
    change fromOutputHalfPlane ((Src).domain p) ((Src).planeTransport p W) = _
    rw [fromOutputHalfPlane_eq, hTa]
  have hζi : ((Src).domain p).puncture j.succ = ((Src).domain p).puncture 0 * cayley (y : ℂ) := by
    rw [← fromOutputHalfPlane_finiteCoordinate, fromOutputHalfPlane_eq]
  have hzW : z = d₀.val.puncture 0 * cayley W := by
    rw [← fromOutputHalfPlane_eq, hWdef, fromOutputHalfPlane_left d₀.val hz]
  have hζir : d₀.val.puncture j.succ = d₀.val.puncture 0 * cayley (x : ℂ) := by
    rw [← fromOutputHalfPlane_finiteCoordinate, fromOutputHalfPlane_eq]
  have hq1 : (Src).discTransport p z / ((Src).domain p).puncture j.succ =
      cayley ((y : ℂ) + (s : ℂ) * (W - x)) / cayley (y : ℂ) := by
    rw [hFz, hζi, mul_div_mul_left _ _ hζp]
  have hq2 : z / d₀.val.puncture j.succ = cayley W / cayley (x : ℂ) := by
    rw [hζir]
    calc z / (d₀.val.puncture 0 * cayley (x : ℂ)) =
        (d₀.val.puncture 0 * cayley W) / (d₀.val.puncture 0 * cayley (x : ℂ)) := by rw [← hzW]
      _ = cayley W / cayley (x : ℂ) := mul_div_mul_left _ _ hζr
  rw [hq1, hq2, one_sub_cayley_div_cayley W x y s (add_I_ne_zero_of_im_nonneg hWim)
    (ofReal_sub_I_ne_zero x) (ofReal_sub_I_ne_zero y)
    (add_I_ne_zero_of_im_nonneg (affine_im_nonneg x y s hs0 hWim))]
  rfl

theorem continuousAt_inputQuotient (j : Fin n) (p : B) {z : ℂ} (hz : z ∈ closedDisc)
    (hz0 : z ≠ d₀.val.puncture 0) : ContinuousAt (inputQuotient hn d₀ j) (p, z) := by
  have hW : ContinuousAt (fun q : B × ℂ ↦ outputHalfPlaneCoordinate d₀.val q.2) (p, z) :=
    ContinuousAt.comp (g := outputHalfPlaneCoordinate d₀.val)
      (continuousAt_outputHalfPlaneCoordinate_of_ne d₀.val hz hz0) continuous_snd.continuousAt
  have hs : Continuous (fun q : B × ℂ ↦ ((Src).collarScale q.1 j.succ : ℂ)) :=
    continuous_ofReal.comp
      ((((Src).collarScale_contDiff (harmonicNormalizedSource_radius_contDiff hn d₀)
        j.succ).continuous).comp continuous_fst)
  have hy : Continuous (fun q : B × ℂ ↦ (finiteCoordinate ((Src).domain q.1) j : ℂ)) :=
    continuous_ofReal.comp ((continuous_apply j).comp
      ((contDiff_finiteCoordinates (harmonicNormalizedSource_angle_contDiff hn d₀)).continuous.comp
        continuous_fst))
  have hWim := outputHalfPlaneCoordinate_im_nonneg_of_ne d₀.val hz hz0
  have hden : (((finiteCoordinate ((Src).domain p) j : ℂ) +
        ((Src).collarScale p j.succ : ℂ) *
          (outputHalfPlaneCoordinate d₀.val z - finiteCoordinate d₀.val j) + I) *
      ((finiteCoordinate ((Src).domain p) j : ℂ) - I)) ≠ 0 :=
    mul_ne_zero (add_I_ne_zero_of_im_nonneg (affine_im_nonneg _ _ _
      ((Src).collarScale_pos p j.succ).le hWim)) (ofReal_sub_I_ne_zero _)
  exact ((hs.continuousAt.mul (hW.add continuousAt_const)).mul continuousAt_const).div
    (((hy.continuousAt.add (hs.continuousAt.mul (hW.sub continuousAt_const))).add
      continuousAt_const).mul (hy.continuousAt.sub continuousAt_const)) hden

theorem inputQuotient_ne_zero (j : Fin n) (p : B) {z : ℂ} (hz : z ∈ closedDisc)
    (hz0 : z ≠ d₀.val.puncture 0) : inputQuotient hn d₀ j (p, z) ≠ 0 := by
  have hWim := outputHalfPlaneCoordinate_im_nonneg_of_ne d₀.val hz hz0
  have hs := (Src).collarScale_pos p j.succ
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hs.ne')
    (add_I_ne_zero_of_im_nonneg hWim)) (ofReal_sub_I_ne_zero _))
    (mul_ne_zero (add_I_ne_zero_of_im_nonneg (affine_im_nonneg _ _ _ hs.le hWim))
      (ofReal_sub_I_ne_zero _))

/-- A neighbourhood of input mark `j` inside its selected cap, avoiding the output mark. -/
theorem exists_input_radius (j : Fin n) : ∃ ρ > 0, ∀ z, ‖z - d₀.val.puncture j.succ‖ ≤ ρ →
    z ≠ d₀.val.puncture 0 ∧
      ‖outputHalfPlaneCoordinate d₀.val z - finiteCoordinate d₀.val j‖ ≤
        (Src).referenceRadii.input j := by
  have hne : d₀.val.puncture j.succ ≠ d₀.val.puncture 0 := fun h ↦
    Fin.succ_ne_zero j (V4.polygonDomain_puncture_injective _ h)
  have hc := continuousAt_outputHalfPlaneCoordinate_of_ne d₀.val
    (sphere_subset_closedBall (d₀.val.puncture_mem_discBoundary j.succ)) hne
  have hval : outputHalfPlaneCoordinate d₀.val (d₀.val.puncture j.succ) =
      finiteCoordinate d₀.val j := AffineEndRadii.framed_finite_mark j
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc _ ((Src).referenceRadii.input_pos j)
  have hd : 0 < ‖d₀.val.puncture j.succ - d₀.val.puncture 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine ⟨min (δ / 2) (‖d₀.val.puncture j.succ - d₀.val.puncture 0‖ / 2), by positivity,
    fun z hz ↦ ⟨?_, ?_⟩⟩
  · intro h
    rw [h] at hz
    have h2 := hz.trans (min_le_right _ _)
    rw [norm_sub_rev] at h2
    linarith
  · have h1 := hz.trans (min_le_left _ _)
    have h := hδc (show dist z (d₀.val.puncture j.succ) < δ by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm, hval] at h
    exact h.le

/-! ### The two uniform statements -/

/-- **`TransportUniformAt` at every admissible parameter.** -/
theorem transportUniformAt {p₀ : B} (hp₀ : p₀ ∈ (Src).transportParameters) :
    TransportUniformAt hn d₀ p₀ := by
  intro η hη
  have hr := outputRadius_pos hn d₀
  have hK₀ : IsCompact (closedDisc ∩ closedBall (d₀.val.puncture 0) (outputRadius hn d₀)) :=
    (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hK₁ : IsCompact (closedDisc ∩ {z | outputRadius hn d₀ ≤ ‖z - d₀.val.puncture 0‖}) :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have h₀ := eventually_forall_dist_lt_of_continuousAt hK₀ (x₀ := p₀)
    (F := outputExtension hn d₀)
    (fun z hz ↦ continuousAt_outputExtension hn d₀ p₀ (by simpa [closedDisc] using hz.1)) hη
  have h₁ := eventually_forall_dist_lt_of_continuousAt hK₁ (x₀ := p₀)
    (F := fun q : B × ℂ ↦ (Src).discTransport q.1 q.2)
    (fun z hz ↦ continuousAt_discTransport_of_ne hn d₀ p₀ hz.1 (ne_of_le_norm_sub hr hz.2)) hη
  filter_upwards [h₀, h₁, (harmonicNormalizedSource_isOpen hn d₀).mem_nhds hp₀] with
    p hp0 hp1 hp w hw
  obtain ⟨z, hz, rfl⟩ := ((Src).discTransport_bijOn hp).surjOn hw
  rw [(Src).discTransportInverse_left hp hz, ← dist_eq_norm, dist_comm]
  by_cases hzr : ‖z - d₀.val.puncture 0‖ ≤ outputRadius hn d₀
  · rw [discTransport_eq_outputExtension hn d₀ p₀ hz hzr,
      discTransport_eq_outputExtension hn d₀ p hz hzr]
    exact hp0 z ⟨hz.1, mem_closedBall.2 (by rwa [dist_eq_norm])⟩
  · exact hp1 z ⟨hz.1, (not_le.1 hzr).le⟩

/-- The arguments of the transported puncture factors, uniformly on the reference surface. -/
theorem eventually_arg_quotient {p₀ : B} (hp₀ : p₀ ∈ (Src).transportParameters)
    (i : Fin (n + 1)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ d₀.val.surface,
      |((1 - (Src).discTransport p₀ z / ((Src).domain p₀).puncture i) /
        (1 - (Src).discTransport p z / ((Src).domain p).puncture i)).arg| < η := by
  have hr := outputRadius_pos hn d₀
  set r := outputRadius hn d₀ with hrdef
  set ζ := d₀.val.puncture 0 with hζdef
  set g : B → ℂ → ℂ := fun p z ↦ 1 - (Src).discTransport p z / ((Src).domain p).puncture i
    with hgdef
  have hK₀ : IsCompact (closedDisc ∩ closedBall ζ r) :=
    (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hne0 : ∀ z ∈ closedDisc ∩ {z | r ≤ ‖z - ζ‖}, z ≠ ζ := fun z hz ↦
    ne_of_le_norm_sub hr hz.2
  have hball : ∀ z ∈ closedDisc ∩ closedBall ζ r, ‖z - ζ‖ ≤ r := fun z hz ↦ by
    have := hz.2
    rwa [mem_closedBall, dist_eq_norm] at this
  cases i using Fin.cases with
  | zero =>
    have hK₁ : IsCompact (closedDisc ∩ {z | r ≤ ‖z - ζ‖}) :=
      (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have e₀ := eventually_arg_ratio_of_factor (S := d₀.val.surface) hK₀ g (outputQuotient hn d₀)
      (fun z ↦ 1 - z / ζ) (x₀ := p₀)
      (fun z hz ↦ continuousAt_outputQuotient hn d₀ p₀ (by simpa [closedDisc] using hz.1))
      (fun z hz ↦ outputQuotient_ne_zero hn d₀ p₀ (by simpa [closedDisc] using hz.1))
      (fun p z hz hS ↦ one_sub_discTransport_div_output hn d₀ p hS (hball z hz))
      (fun z _ hS ↦ one_sub_div_ne_zero (puncture_ne_zero _ 0) (fun h ↦ hS.2 ⟨0, h.symm⟩)) hη
    have e₁ := eventually_arg_ratio_of_factor (S := d₀.val.surface) hK₁ g
      (fun q ↦ g q.1 q.2) (fun _ ↦ 1) (x₀ := p₀)
      (fun z hz ↦ continuousAt_one_sub_discTransport_div hn d₀ 0 p₀ hz.1 (hne0 z hz))
      (fun z hz ↦ one_sub_discTransport_div_ne_zero hn d₀ hp₀ 0 hz.1 (hne0 z hz) (hne0 z hz))
      (fun p z _ _ ↦ (mul_one _).symm) (fun _ _ _ ↦ one_ne_zero) hη
    filter_upwards [e₀, e₁] with p h₀ h₁ z hz
    by_cases hzr : ‖z - ζ‖ ≤ r
    · exact h₀ z ⟨hz.1, mem_closedBall.2 (by rwa [dist_eq_norm])⟩ hz
    · exact h₁ z ⟨hz.1, (not_le.1 hzr).le⟩ hz
  | succ j =>
    obtain ⟨ρ, hρ, hρp⟩ := exists_input_radius hn d₀ j
    set ζi := d₀.val.puncture j.succ with hζidef
    have hKi : IsCompact (closedDisc ∩ closedBall ζi ρ) :=
      (isCompact_closedBall _ _).inter_right isClosed_closedBall
    have hKr : IsCompact (closedDisc ∩ {z | r ≤ ‖z - ζ‖} ∩ {z | ρ ≤ ‖z - ζi‖}) :=
      ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hiball : ∀ z ∈ closedDisc ∩ closedBall ζi ρ, ‖z - ζi‖ ≤ ρ := fun z hz ↦ by
      have := hz.2
      rwa [mem_closedBall, dist_eq_norm] at this
    have hζne : ((Src).domain p₀).puncture 0 ≠ ((Src).domain p₀).puncture j.succ := fun h ↦
      Fin.succ_ne_zero j (V4.polygonDomain_puncture_injective _ h).symm
    have e₀ := eventually_arg_ratio_of_factor (S := d₀.val.surface) hK₀ g
      (fun q ↦ 1 - outputExtension hn d₀ q / ((Src).domain q.1).puncture j.succ) (fun _ ↦ 1)
      (x₀ := p₀)
      (fun z hz ↦ continuousAt_const.sub ((continuousAt_outputExtension hn d₀ p₀
        (by simpa [closedDisc] using hz.1)).div
        ((continuous_puncture_source hn d₀ j.succ).comp continuous_fst).continuousAt
        (puncture_ne_zero _ _)))
      (by
        intro z hz
        by_cases hz0 : z = ζ
        · rw [hz0, hζdef, outputExtension_mark]
          exact one_sub_div_ne_zero (puncture_ne_zero _ _) hζne
        · have hS := mem_surface_of_output_near hn d₀ hz.1 hz0 (hball z hz)
          change 1 - outputExtension hn d₀ (p₀, z) / _ ≠ 0
          rw [← discTransport_eq_outputExtension hn d₀ p₀ hS (hball z hz)]
          exact one_sub_discTransport_div_ne_zero hn d₀ hp₀ j.succ hz.1 hz0
            (fun h ↦ hS.2 ⟨j.succ, h.symm⟩))
      (fun p z hz hS ↦ by
        rw [mul_one]
        change 1 - (Src).discTransport p z / _ = 1 - outputExtension hn d₀ (p, z) / _
        rw [discTransport_eq_outputExtension hn d₀ p hS (hball z hz)])
      (fun _ _ _ ↦ one_ne_zero) hη
    have ei := eventually_arg_ratio_of_factor (S := d₀.val.surface) hKi g (inputQuotient hn d₀ j)
      (fun z ↦ 1 - z / ζi) (x₀ := p₀)
      (fun z hz ↦ continuousAt_inputQuotient hn d₀ j p₀ hz.1 (hρp z (hiball z hz)).1)
      (fun z hz ↦ inputQuotient_ne_zero hn d₀ j p₀ hz.1 (hρp z (hiball z hz)).1)
      (fun p z hz hS ↦ one_sub_discTransport_div_input hn d₀ p j hS (hρp z (hiball z hz)).2)
      (fun z _ hS ↦ one_sub_div_ne_zero (puncture_ne_zero _ _) (fun h ↦ hS.2 ⟨j.succ, h.symm⟩))
      hη
    have er := eventually_arg_ratio_of_factor (S := d₀.val.surface) hKr g
      (fun q ↦ g q.1 q.2) (fun _ ↦ 1) (x₀ := p₀)
      (fun z hz ↦ continuousAt_one_sub_discTransport_div hn d₀ j.succ p₀ hz.1.1 (hne0 z hz.1))
      (fun z hz ↦ one_sub_discTransport_div_ne_zero hn d₀ hp₀ j.succ hz.1.1 (hne0 z hz.1)
        (ne_of_le_norm_sub hρ hz.2))
      (fun p z _ _ ↦ (mul_one _).symm) (fun _ _ _ ↦ one_ne_zero) hη
    filter_upwards [e₀, ei, er] with p h₀ hi hr' z hz
    by_cases hzr : ‖z - ζ‖ ≤ r
    · exact h₀ z ⟨hz.1, mem_closedBall.2 (by rwa [dist_eq_norm])⟩ hz
    · by_cases hzi : ‖z - ζi‖ ≤ ρ
      · exact hi z ⟨hz.1, mem_closedBall.2 (by rwa [dist_eq_norm])⟩ hz
      · exact hr' z ⟨⟨hz.1, (not_le.1 hzr).le⟩, (not_le.1 hzi).le⟩ hz

/-- **`TransportArgUniformAt` at every admissible parameter.** -/
theorem transportArgUniformAt {p₀ : B} (hp₀ : p₀ ∈ (Src).transportParameters) :
    TransportArgUniformAt hn d₀ p₀ := by
  intro i η hη
  filter_upwards [eventually_arg_quotient hn d₀ hp₀ i hη,
    (harmonicNormalizedSource_isOpen hn d₀).mem_nhds hp₀] with p hk hp w hw
  obtain ⟨z, hz, rfl⟩ := ((Src).discTransport_bijOn hp).surjOn hw
  rw [(Src).discTransportInverse_left hp hz,
    arg_sub_arg_eq_arg_div (re_one_sub_div_puncture_pos _ i ((Src).discTransport_mapsTo hp₀ hz))
      (re_one_sub_div_puncture_pos _ i ((Src).discTransport_mapsTo hp hz))]
  exact hk z hz

/-- **The expanded-disc comparison at every admissible parameter.** -/
theorem expansionTransportCloseAt_source {p₀ : B} (hp₀ : p₀ ∈ (Src).transportParameters) :
    ExpansionTransportCloseAt hn d₀ p₀ :=
  expansionTransportCloseAt_of_components hn d₀ p₀ (transportUniformAt hn d₀ hp₀)
    (transportArgUniformAt hn d₀ hp₀)

end JainFirst.Unconditional.Polygon.Orbit

/-- **`hE` of `Orbit.selected_directCountPremises`, unconditionally**: the expanded-disc comparison
of the normalized source at every arity, reference domain and admissible parameter. -/
theorem JainFirst.Unconditional.Polygon.Orbit.selected_hE :
    ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : JainFirst.NativeInterface.V2.NormalizedDomain n)
      (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (JainFirst.NativeInterface.V2.harmonicNormalizedSource hn d₀).transportParameters →
        JainFirst.Unconditional.Polygon.Orbit.ExpansionTransportCloseAt hn d₀ p₀ :=
  fun _ hn d₀ _ hp ↦
    JainFirst.Unconditional.Polygon.Orbit.expansionTransportCloseAt_source hn d₀ hp
