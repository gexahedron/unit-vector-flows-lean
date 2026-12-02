module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.ChangeOfVariables
public import JainFirst.Unconditional.Polygon.Caps.CapSobolev

/-!
# Exact transport between two cap Sobolev data (package A, A1 + A2 for caps)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 ("two copies" of
the half-plane `H`): the cap of an end is the half-plane with a strip-like end, and two caps read in
half-plane coordinates related by a real affine map `A u = c + (r/r') (u − c')` are the same cap.

* `CapChart d`: a holomorphic coordinate of the closed punctured disc onto the closed upper half-plane
  (open disc onto the open half-plane, boundary onto the real line), with smooth inverse.
* `capHostMap W U c c' l = W⁻¹ ∘ A ∘ U`, `capFactor`: the frame factor
  `(r/r') · capDisplacement c' κ' u / capDisplacement c κ (A u)`, equal to `1` off a compact half-disc,
  hence bounded above and below (`exists_capFactor_bounds`).
* `capWeightExponent_capAffine`: the weight exponent is exactly preserved.
* `capPullback`: the conformal pullback of `capSobolevData W dz c r L δ` to `capSobolevData U dz' c' r' L δ`
  (whenever `dz · W' = −π`, `dz' · U' = −π` and the boundary planes correspond), and
  `capPullback_isInversePair`; hence **`capSobolevData_capOperator_isFredholm_iff`** and
  **`capSobolevData_capOperator_index_eq`**: the two literal cap operators have the same Fredholm
  status and the same index.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.Unconditional.Polygon.Caps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n m : ℕ}

/-- **A half-plane chart of a punctured closed disc**: `toFun` maps the surface bijectively onto the
closed upper half-plane, the open disc onto the open half-plane and the boundary points onto the real
line, holomorphically on the open disc, with a smooth holomorphic inverse. -/
structure CapChart (d : Domain n) where
  toFun : ℂ → ℂ
  invFun : ℂ → ℂ
  deriv : ℂ → ℂ
  invDeriv : ℂ → ℂ
  measurable : Measurable toFun
  inv_measurable : Measurable invFun
  im_nonneg : ∀ z ∈ d.surface, 0 ≤ (toFun z).im
  inv_mem : ∀ w : ℂ, 0 ≤ w.im → invFun w ∈ d.surface
  left_inv : ∀ z ∈ d.surface, invFun (toFun z) = z
  right_inv : ∀ w : ℂ, 0 ≤ w.im → toFun (invFun w) = w
  im_pos : ∀ z ∈ openDisc, 0 < (toFun z).im
  inv_mem_openDisc : ∀ w : ℂ, 0 < w.im → invFun w ∈ openDisc
  im_eq_zero : ∀ z ∈ d.surface, z ∈ discBoundary → (toFun z).im = 0
  inv_mem_boundary : ∀ w : ℂ, w.im = 0 → invFun w ∈ discBoundary
  contDiffAt : ∀ z ∈ d.surface, ContDiffAt ℝ ∞ toFun z
  inv_contDiffAt : ∀ w : ℂ, 0 ≤ w.im → ContDiffAt ℝ ∞ invFun w
  hasDerivAt : ∀ z ∈ openDisc, HasDerivAt toFun (deriv z) z
  inv_hasDerivAt : ∀ w : ℂ, 0 < w.im → HasDerivAt invFun (invDeriv w) w

namespace CapChart

variable {d : Domain n} (W : CapChart d)

/-- The derivatives of a chart and of its inverse are reciprocal. -/
theorem deriv_mul_invDeriv {w : ℂ} (hw : 0 < w.im) : W.deriv (W.invFun w) * W.invDeriv w = 1 := by
  have h1 : HasDerivAt (W.toFun ∘ W.invFun) (W.deriv (W.invFun w) * W.invDeriv w) w :=
    (W.hasDerivAt _ (W.inv_mem_openDisc w hw)).comp w (W.inv_hasDerivAt w hw)
  have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const continuous_im
  have h2 : HasDerivAt (W.toFun ∘ W.invFun) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact W.right_inv u hu.le
  exact h1.unique h2

end CapChart

section Affine

/-- The real affine map of half-plane coordinates `u ↦ c + l (u − c')`. -/
@[expose] def capAffine (c c' l : ℝ) (u : ℂ) : ℂ := (c : ℂ) + (l : ℂ) * (u - c')

theorem capAffine_im (c c' l : ℝ) (u : ℂ) : (capAffine c c' l u).im = l * u.im := by
  simp [capAffine]

theorem capAffine_re (c c' l : ℝ) (u : ℂ) : (capAffine c c' l u).re = c + l * (u.re - c') := by
  simp [capAffine]

theorem capAffine_inv (c c' : ℝ) {l : ℝ} (hl : l ≠ 0) (u : ℂ) :
    capAffine c' c l⁻¹ (capAffine c c' l u) = u := by
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  simp only [capAffine, ofReal_inv]
  field_simp
  ring

theorem hasDerivAt_capAffine (c c' l : ℝ) (u : ℂ) : HasDerivAt (capAffine c c' l) (l : ℂ) u := by
  have h := ((hasDerivAt_id u).sub_const (c' : ℂ)).const_mul (l : ℂ)
  simp only [id_eq, mul_one] at h
  exact h.const_add (c : ℂ)

theorem contDiff_capAffine (c c' l : ℝ) : ContDiff ℝ ∞ (capAffine c c' l) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem measurable_capAffine (c c' l : ℝ) : Measurable (capAffine c c' l) :=
  (contDiff_capAffine c c' l).continuous.measurable

theorem capRadius_scale {r r' : ℝ} (hr' : 0 < r') (L : ℝ) :
    capRadius r L = (r / r') * capRadius r' L := by
  unfold capRadius
  field_simp

/-- **The weight exponent is exactly preserved** by the affine change of half-plane coordinate. -/
theorem capWeightExponent_capAffine (c c' : ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (L : ℝ)
    (u : ℂ) : capWeightExponent c r L (capAffine c c' (r / r') u) = capWeightExponent c' r' L u := by
  have hl : (r / r' : ℝ) ≠ 0 := (div_pos hr hr').ne'
  have hl' : ((r / r' : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  have hiff : capAffine c c' (r / r') u = c ↔ u = c' := by
    simp only [capAffine]
    constructor
    · intro h
      have h' : ((r / r' : ℝ) : ℂ) * (u - c') = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hl')
    · rintro rfl
      simp
  unfold capWeightExponent
  simp only [hiff]
  split_ifs with hu
  · rfl
  · congr 1
    unfold capDepth
    congr 3
    have hsub : capAffine c c' (r / r') u - c = ((r / r' : ℝ) : ℂ) * (u - c') := by
      simp only [capAffine]
      ring
    rw [hsub, map_mul, normSq_ofReal]
    field_simp

end Affine

section Factor

/-- **The frame factor** of two cap data related by `A = capAffine c c' (r/r')`. -/
@[expose] def capFactor (c c' r r' L : ℝ) (u : ℂ) : ℂ :=
  ((r / r' : ℝ) : ℂ) * capDisplacement c' (capRadius r' L) u /
    capDisplacement c (capRadius r L) (capAffine c c' (r / r') u)

variable {c c' r r' L : ℝ}

theorem capFactor_ne_zero (hr : 0 < r) (hr' : 0 < r') {u : ℂ} (hu : 0 ≤ u.im) :
    capFactor c c' r r' L u ≠ 0 := by
  have hl : 0 < r / r' := div_pos hr hr'
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hl.ne') (capDisplacement_ne_zero
    (capRadius_pos hr' L) hu)) (capDisplacement_ne_zero (capRadius_pos hr L) ?_)
  rw [capAffine_im]
  exact mul_nonneg hl.le hu

theorem continuousOn_capFactor (hr : 0 < r) (hr' : 0 < r') :
    ContinuousOn (capFactor c c' r r' L) {u : ℂ | 0 ≤ u.im} := by
  have hl : 0 < r / r' := div_pos hr hr'
  refine (continuous_const.mul (capDisplacement_contDiff c' _).continuous).continuousOn.div
    ((capDisplacement_contDiff c _).continuous.comp (contDiff_capAffine c c' _).continuous).continuousOn
    fun u hu ↦ capDisplacement_ne_zero (capRadius_pos hr L) ?_
  rw [capAffine_im]
  exact mul_nonneg hl.le hu

/-- Off the half-disc of radius `2κ'` around `c'` the frame factor is `1`. -/
theorem capFactor_eq_one (hr : 0 < r) (hr' : 0 < r') {u : ℂ}
    (hu : 2 * capRadius r' L < ‖u - c'‖) : capFactor c c' r r' L u = 1 := by
  have hl : 0 < r / r' := div_pos hr hr'
  have hκ' := capRadius_pos hr' L
  have hn : 4 * capRadius r' L ^ 2 ≤ normSq (u - c') := by
    rw [normSq_eq_norm_sq]
    nlinarith
  have h1 : capDisplacement c' (capRadius r' L) u = u - c' := capDisplacement_eq hκ' hn
  have hsub : capAffine c c' (r / r') u - c = ((r / r' : ℝ) : ℂ) * (u - c') := by
    simp only [capAffine]
    ring
  have h2 : capDisplacement c (capRadius r L) (capAffine c c' (r / r') u) =
      ((r / r' : ℝ) : ℂ) * (u - c') := by
    rw [capDisplacement_eq (capRadius_pos hr L), hsub]
    rw [hsub, map_mul, normSq_ofReal, capRadius_scale hr' L]
    nlinarith [hl, sq_nonneg (r / r')]
  have hne : u - (c' : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    linarith
  rw [capFactor, h1, h2]
  exact div_self (mul_ne_zero (ofReal_ne_zero.2 hl.ne') hne)

/-- **The frame factor is bounded above and below** on the closed upper half-plane. -/
theorem exists_capFactor_bounds (hr : 0 < r) (hr' : 0 < r') :
    ∃ B b : ℝ, 0 < b ∧ ∀ u : ℂ, 0 ≤ u.im →
      b ≤ ‖capFactor c c' r r' L u‖ ∧ ‖capFactor c c' r r' L u‖ ≤ B := by
  set K : Set ℂ := {u : ℂ | 0 ≤ u.im} ∩ closedBall (c' : ℂ) (2 * capRadius r' L) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_im)
  have hcont : ContinuousOn (capFactor c c' r r' L) K :=
    (continuousOn_capFactor hr hr').mono inter_subset_left
  have hKne : K.Nonempty := ⟨c', by simp [hK, (capRadius_pos hr' L).le]⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hKc.exists_isMinOn hKne (continuous_norm.comp_continuousOn hcont)
  obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn hcont
  have hb₀ : 0 < ‖capFactor c c' r r' L u₀‖ := norm_pos_iff.2 (capFactor_ne_zero hr hr' hu₀.1)
  refine ⟨max B₀ 1, min ‖capFactor c c' r r' L u₀‖ 1, lt_min hb₀ one_pos, fun u hu ↦ ?_⟩
  by_cases huK : u ∈ K
  · exact ⟨(min_le_left _ _).trans (hmin huK), (hB₀ u huK).trans (le_max_left _ _)⟩
  · have hfar : 2 * capRadius r' L < ‖u - c'‖ := by
      by_contra h
      exact huK ⟨hu, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h⟩
    rw [capFactor_eq_one hr hr' hfar, norm_one]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

end Factor

section Pullback

variable {d : Domain n} {d' : Domain m}

/-- **The host map** `W⁻¹ ∘ A ∘ U` from the source cap to the target cap. -/
@[expose] def capHostMap (W : CapChart d) (U : CapChart d') (c c' l : ℝ) (z : ℂ) : ℂ :=
  W.invFun (capAffine c c' l (U.toFun z))

/-- The complex derivative of the host map on the open disc. -/
@[expose] def capHostDeriv (W : CapChart d) (U : CapChart d') (c c' l : ℝ) (z : ℂ) : ℂ :=
  W.invDeriv (capAffine c c' l (U.toFun z)) * ((l : ℂ) * U.deriv z)

variable (W : CapChart d) (U : CapChart d') {c c' r r' L : ℝ}

theorem capHostMap_im_nonneg {l : ℝ} (hl : 0 ≤ l) {z : ℂ} (hz : z ∈ d'.surface) :
    0 ≤ (capAffine c c' l (U.toFun z)).im := by
  rw [capAffine_im]
  exact mul_nonneg hl (U.im_nonneg z hz)

theorem capHostMap_im_pos {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ openDisc) :
    0 < (capAffine c c' l (U.toFun z)).im := by
  rw [capAffine_im]
  exact mul_pos hl (U.im_pos z hz)

theorem capHostMap_mem {l : ℝ} (hl : 0 ≤ l) {z : ℂ} (hz : z ∈ d'.surface) :
    capHostMap W U c c' l z ∈ d.surface :=
  W.inv_mem _ (capHostMap_im_nonneg U hl hz)

theorem capHostMap_mem_openDisc {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ openDisc) :
    capHostMap W U c c' l z ∈ openDisc :=
  W.inv_mem_openDisc _ (capHostMap_im_pos U hl hz)

theorem toFun_capHostMap {l : ℝ} (hl : 0 ≤ l) {z : ℂ} (hz : z ∈ d'.surface) :
    W.toFun (capHostMap W U c c' l z) = capAffine c c' l (U.toFun z) :=
  W.right_inv _ (capHostMap_im_nonneg U hl hz)

theorem capHostMap_contDiffAt {l : ℝ} (hl : 0 ≤ l) {z : ℂ} (hz : z ∈ d'.surface) :
    ContDiffAt ℝ ∞ (capHostMap W U c c' l) z :=
  (W.inv_contDiffAt _ (capHostMap_im_nonneg U hl hz)).comp z
    ((contDiff_capAffine c c' l).contDiffAt.comp z (U.contDiffAt z hz))

theorem hasDerivAt_capHostMap {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ openDisc) :
    HasDerivAt (capHostMap W U c c' l) (capHostDeriv W U c c' l z) z :=
  (W.inv_hasDerivAt _ (capHostMap_im_pos U hl hz)).comp z
    ((hasDerivAt_capAffine c c' l _).comp z (U.hasDerivAt z hz))

theorem capHostMap_left {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ d'.surface) :
    capHostMap U W c' c l⁻¹ (capHostMap W U c c' l z) = z := by
  rw [capHostMap, toFun_capHostMap W U hl.le hz, capAffine_inv c c' hl.ne', U.left_inv z hz]

theorem capHostMap_side {l : ℝ} (hl : 0 ≤ l) {i : Fin (m + 1)} {z : ℂ} (hz : z ∈ d'.side i) :
    ∃ j, capHostMap W U c c' l z ∈ d.side j := by
  have hzs : z ∈ d'.surface := side_subset_surface' d' i hz
  have hb : z ∈ discBoundary := side_subset_discBoundary d' i hz
  have hre : (capAffine c c' l (U.toFun z)).im = 0 := by
    rw [capAffine_im, U.im_eq_zero z hzs hb, mul_zero]
  exact exists_side_of_mem d (capHostMap_mem W U hl hzs) (W.inv_mem_boundary _ hre)

/-- The upper bound of the frame factor. -/
@[expose] def capFactorUpper (c c' r r' L : ℝ) (hr : 0 < r) (hr' : 0 < r') : ℝ :=
  Classical.choose (exists_capFactor_bounds (c := c) (c' := c') (L := L) hr hr')

/-- The lower bound of the frame factor. -/
@[expose] def capFactorLower (c c' r r' L : ℝ) (hr : 0 < r) (hr' : 0 < r') : ℝ :=
  Classical.choose (Classical.choose_spec (exists_capFactor_bounds (c := c) (c' := c') (L := L) hr hr'))

theorem capFactorLower_pos (hr : 0 < r) (hr' : 0 < r') : 0 < capFactorLower c c' r r' L hr hr' :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_capFactor_bounds (c := c) (c' := c') (L := L) hr hr'))).1

theorem capFactor_bounds (hr : 0 < r) (hr' : 0 < r') {u : ℂ} (hu : 0 ≤ u.im) :
    capFactorLower c c' r r' L hr hr' ≤ ‖capFactor c c' r r' L u‖ ∧
      ‖capFactor c c' r r' L u‖ ≤ capFactorUpper c c' r r' L hr hr' :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_capFactor_bounds (c := c) (c' := c') (L := L) hr hr'))).2 u hu

variable {dz dz' : ℂ → ℂ} {δ : ℝ}

/-- **The frame identity** `g · first' = h · first ∘ ψ` for two cap data. -/
theorem capHost_first (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ)) {z : ℂ} (hz : z ∈ openDisc) :
    capHostDeriv W U c c' (r / r') z * (capSobolevData U.toFun dz' c' r' L δ d'.surface).first z =
      capFactor c c' r r' L (U.toFun z) *
        (capSobolevData W.toFun dz c r L δ d.surface).first (capHostMap W U c c' (r / r') z) := by
  have hl := div_pos hr hr'
  have hzs : z ∈ d'.surface := DiscBoundaryExpansion.openDisc_subset_surface d' hz
  have hpos : 0 < (capAffine c c' (r / r') (U.toFun z)).im := capHostMap_im_pos U hl hz
  have hψ : capHostMap W U c c' (r / r') z ∈ openDisc := capHostMap_mem_openDisc W U hl hz
  have hW : W.toFun (capHostMap W U c c' (r / r') z) = capAffine c c' (r / r') (U.toFun z) :=
    toFun_capHostMap W U hl.le hzs
  have hinv := W.deriv_mul_invDeriv hpos
  have e1 := hdz' z hz
  have e2 := hdz _ hψ
  set Wd := W.deriv (capHostMap W U c c' (r / r') z)
  set Wi := W.invDeriv (capAffine c c' (r / r') (U.toFun z))
  have hWd : Wd ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e2
    exact neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero) e2.symm
  have hUd : U.deriv z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e1
    exact neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero) e1.symm
  have hD : capDisplacement c (capRadius r L) (capAffine c c' (r / r') (U.toFun z)) ≠ 0 :=
    capDisplacement_ne_zero (capRadius_pos hr L) hpos.le
  have hinv' : Wd * Wi = 1 := hinv
  have key : Wi * ((r / r' : ℝ) : ℂ) * U.deriv z * dz' z =
      ((r / r' : ℝ) : ℂ) * dz (capHostMap W U c c' (r / r') z) := by
    apply mul_right_cancel₀ (mul_ne_zero hUd hWd)
    linear_combination (((r / r' : ℝ) : ℂ) * U.deriv z * dz' z * U.deriv z) * hinv' +
      (((r / r' : ℝ) : ℂ) * U.deriv z) * e1 - (((r / r' : ℝ) : ℂ) * U.deriv z) * e2
  rw [capSobolevData_first, capSobolevData_first, hW, capFactor, div_mul_eq_mul_div,
    eq_div_iff hD, capHostDeriv]
  linear_combination (capDisplacement c' (capRadius r' L) (U.toFun z) *
    capDisplacement c (capRadius r L) (capAffine c c' (r / r') (U.toFun z))) * key

/-- **The density comparison** `density' ≤ C |g|² density ∘ ψ` for two cap data. -/
theorem capHost_density (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ)) {z : ℂ} (hz : z ∈ openDisc) :
    (capSobolevData U.toFun dz' c' r' L δ d'.surface).density z ≤
      ENNReal.ofReal ((capFactorLower c c' r r' L hr hr')⁻¹ ^ 2) *
        (ENNReal.ofReal (‖capHostDeriv W U c c' (r / r') z‖ ^ 2) *
          (capSobolevData W.toFun dz c r L δ d.surface).density (capHostMap W U c c' (r / r') z)) := by
  have hl := div_pos hr hr'
  have hzs : z ∈ d'.surface := DiscBoundaryExpansion.openDisc_subset_surface d' hz
  have hψs : capHostMap W U c c' (r / r') z ∈ d.surface := capHostMap_mem W U hl.le hzs
  have hψ : capHostMap W U c c' (r / r') z ∈ openDisc := capHostMap_mem_openDisc W U hl hz
  rw [capSobolevData_density_of_mem hzs, capSobolevData_density_of_mem hψs]
  set f' := (capSobolevData U.toFun dz' c' r' L δ d'.surface).first z
  set fψ := (capSobolevData W.toFun dz c r L δ d.surface).first (capHostMap W U c c' (r / r') z)
  set g := capHostDeriv W U c c' (r / r') z
  set h := capFactor c c' r r' L (U.toFun z)
  set b := capFactorLower c c' r r' L hr hr'
  have hb : 0 < b := capFactorLower_pos hr hr'
  have hhb : b ≤ ‖h‖ := (capFactor_bounds hr hr' (U.im_nonneg z hzs)).1
  have hdz'ne : dz' z ≠ 0 := by
    intro h0
    have e1 := hdz' z hz
    rw [h0, zero_mul] at e1
    exact neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero) e1.symm
  have hdzne : dz (capHostMap W U c c' (r / r') z) ≠ 0 := by
    intro h0
    have e2 := hdz _ hψ
    rw [h0, zero_mul] at e2
    exact neg_ne_zero.2 (ofReal_ne_zero.2 Real.pi_ne_zero) e2.symm
  have hf' : 0 < normSq f' := normSq_pos.2 (capFirst_ne_zero hr' hdz'ne (U.im_nonneg z hzs))
  have hfψ : 0 < normSq fψ := normSq_pos.2 (capFirst_ne_zero hr hdzne (W.im_nonneg _ hψs))
  have heq : normSq g * normSq f' = normSq h * normSq fψ := by
    rw [← map_mul, ← map_mul]
    exact congrArg normSq (capHost_first W U hr hr' hdz hdz' hz)
  have hH : b ^ 2 ≤ normSq h := by
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hb.le hhb 2
  have hg : 0 < normSq g := by
    by_contra hg
    have hg0 : normSq g = 0 := le_antisymm (not_lt.1 hg) (normSq_nonneg _)
    rw [hg0, zero_mul] at heq
    have : 0 < normSq h * normSq fψ := mul_pos (lt_of_lt_of_le (by positivity) hH) hfψ
    linarith
  have hreal : (normSq f')⁻¹ ≤ b⁻¹ ^ 2 * (‖g‖ ^ 2 * (normSq fψ)⁻¹) := by
    rw [← normSq_eq_norm_sq]
    have hA : (normSq f')⁻¹ = normSq g / (normSq h * normSq fψ) := by
      rw [← heq]
      field_simp
    rw [hA]
    calc normSq g / (normSq h * normSq fψ) ≤ normSq g / (b ^ 2 * normSq fψ) :=
          div_le_div_of_nonneg_left hg.le (by positivity) (mul_le_mul_of_nonneg_right hH hfψ.le)
      _ = b⁻¹ ^ 2 * (normSq g * (normSq fψ)⁻¹) := by
          field_simp
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The conformal pullback between two cap data** related by the host map `W⁻¹ ∘ A ∘ U`. -/
@[expose] def capPullback (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (F' : Fin (m + 1) → ℂ → Submodule ℝ V)
    (hF : ∀ i j z, z ∈ d'.side i → capHostMap W U c c' (r / r') z ∈ d.side j →
      F j (capHostMap W U c c' (r / r') z) ≤ F' i z) :
    ConformalPullback (capSobolevData W.toFun dz c r L δ d.surface) d F
      (capSobolevData U.toFun dz' c' r' L δ d'.surface) d' F' where
  ψ := capHostMap W U c c' (r / r')
  φ := capHostMap U W c' c (r / r')⁻¹
  g := capHostDeriv W U c c' (r / r')
  h z := capFactor c c' r r' L (U.toFun z)
  C := ENNReal.ofReal ((capFactorLower c c' r r' L hr hr')⁻¹ ^ 2)
  B := capFactorUpper c c' r r' L hr hr'
  measurable := W.inv_measurable.comp ((measurable_capAffine c c' _).comp U.measurable)
  mapsTo_openDisc _ hz := capHostMap_mem_openDisc W U (div_pos hr hr') hz
  hasDerivAt _ hz := hasDerivAt_capHostMap W U (div_pos hr hr') hz
  first _ hz := capHost_first W U hr hr' hdz hdz' hz
  second' z _ := capSobolevData_second z
  second _ _ := capSobolevData_second _
  weight z hz := by
    have hzs : z ∈ d'.surface := DiscBoundaryExpansion.openDisc_subset_surface d' hz
    rw [capSobolevData_weight, capSobolevData_weight,
      toFun_capHostMap W U (div_pos hr hr').le hzs, capWeightExponent_capAffine c c' hr hr']
  density _ hz := capHost_density W U hr hr' hdz hdz' hz
  C_ne_top := ENNReal.ofReal_ne_top
  h_continuousOn := (continuousOn_capFactor hr hr').comp
    (fun z hz ↦ (U.hasDerivAt z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (U.im_pos z hz).le)
  h_bound z hz := (capFactor_bounds hr hr' (U.im_pos z hz).le).2
  smooth z hz := (capHostMap_contDiffAt W U (div_pos hr hr').le hz).contDiffWithinAt
  mapsTo _ hz := capHostMap_mem W U (div_pos hr hr').le hz
  inv_continuousOn z hz :=
    (capHostMap_contDiffAt U W (inv_pos.2 (div_pos hr hr')).le hz).continuousAt.continuousWithinAt
  inv_mapsTo _ hz := capHostMap_mem U W (inv_pos.2 (div_pos hr hr')).le hz
  leftInv _ hz := capHostMap_left W U (div_pos hr hr') hz
  side i z hz := by
    obtain ⟨j, hj⟩ := capHostMap_side W U (div_pos hr hr').le hz
    exact ⟨j, hj, hF i j z hz hj⟩

/-- The frame factors of the two directions are reciprocal. -/
theorem capFactor_mul_capFactor (hr : 0 < r) (hr' : 0 < r') {u : ℂ} (hu : 0 ≤ u.im) :
    capFactor c c' r r' L u * capFactor c' c r' r L (capAffine c c' (r / r') u) = 1 := by
  have hl := div_pos hr hr'
  have hinv : capAffine c' c (r' / r) (capAffine c c' (r / r') u) = u := by
    rw [← inv_div]
    exact capAffine_inv c c' hl.ne' u
  have hv : 0 ≤ (capAffine c c' (r / r') u).im := by
    rw [capAffine_im]
    exact mul_nonneg hl.le hu
  have h1 : capDisplacement c' (capRadius r' L) u ≠ 0 := capDisplacement_ne_zero (capRadius_pos hr' L) hu
  have h2 : capDisplacement c (capRadius r L) (capAffine c c' (r / r') u) ≠ 0 :=
    capDisplacement_ne_zero (capRadius_pos hr L) hv
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hr0' : (r' : ℂ) ≠ 0 := ofReal_ne_zero.2 hr'.ne'
  rw [capFactor, capFactor, hinv]
  push_cast
  field_simp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {F' : Fin (m + 1) → ℂ → Submodule ℝ V}

/-- **The two host maps are mutually inverse conformal pullbacks.** -/
theorem capPullback_isInversePair (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ))
    (hF : ∀ i j z, z ∈ d'.side i → capHostMap W U c c' (r / r') z ∈ d.side j →
      F j (capHostMap W U c c' (r / r') z) ≤ F' i z)
    (hF' : ∀ i j w, w ∈ d.side i → capHostMap U W c' c (r' / r) w ∈ d'.side j →
      F' j (capHostMap U W c' c (r' / r) w) ≤ F i w) :
    (capPullback (L := L) (δ := δ) W U hr hr' hdz hdz' F F' hF).IsInversePair
      (capPullback (L := L) (δ := δ) U W hr' hr hdz' hdz F' F hF') := by
  have hl := div_pos hr hr'
  have hl' := div_pos hr' hr
  unfold ConformalPullback.IsInversePair
  refine ⟨fun w hw ↦ ⟨?_, ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
  · change capHostMap W U c c' (r / r') (capHostMap U W c' c (r' / r) w) = w
    rw [← inv_div r' r]
    exact capHostMap_left U W hl' (DiscBoundaryExpansion.openDisc_subset_surface d hw)
  · change capFactor c' c r' r L (W.toFun w) *
      capFactor c c' r r' L (U.toFun (capHostMap U W c' c (r' / r) w)) = 1
    rw [toFun_capHostMap U W hl'.le (DiscBoundaryExpansion.openDisc_subset_surface d hw)]
    exact capFactor_mul_capFactor hr' hr (W.im_nonneg w (DiscBoundaryExpansion.openDisc_subset_surface d hw))
  · change capHostMap U W c' c (r' / r) (capHostMap W U c c' (r / r') z) = z
    rw [← inv_div r r']
    exact capHostMap_left W U hl (DiscBoundaryExpansion.openDisc_subset_surface d' hz)
  · change capFactor c c' r r' L (U.toFun z) *
      capFactor c' c r' r L (W.toFun (capHostMap W U c c' (r / r') z)) = 1
    rw [toFun_capHostMap W U hl.le (DiscBoundaryExpansion.openDisc_subset_surface d' hz)]
    exact capFactor_mul_capFactor hr hr' (U.im_nonneg z (DiscBoundaryExpansion.openDisc_subset_surface d' hz))

/-- **Two cap data related by a host map: the literal cap operators have the same Fredholm
status.** -/
theorem capSobolevData_capOperator_isFredholm_iff (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ))
    (hF : ∀ i j z, z ∈ d'.side i → capHostMap W U c c' (r / r') z ∈ d.side j →
      F j (capHostMap W U c c' (r / r') z) ≤ F' i z)
    (hF' : ∀ i j w, w ∈ d.side i → capHostMap U W c' c (r' / r) w ∈ d'.side j →
      F' j (capHostMap U W c' c (r' / r) w) ≤ F i w) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (capOperator (capSobolevData W.toFun dz c r L δ d.surface) d F J).IsFredholm ↔
      (capOperator (capSobolevData U.toFun dz' c' r' L δ d'.surface) d' F' J).IsFredholm :=
  ConformalPullback.capOperator_isFredholm_iff
    (capPullback_isInversePair W U hr hr' hdz hdz' hF hF') hJ

/-- **Two cap data related by a host map: the literal cap operators have the same index.** -/
theorem capSobolevData_capOperator_index_eq (hr : 0 < r) (hr' : 0 < r')
    (hdz : ∀ z ∈ openDisc, dz z * W.deriv z = -(Real.pi : ℂ))
    (hdz' : ∀ z ∈ openDisc, dz' z * U.deriv z = -(Real.pi : ℂ))
    (hF : ∀ i j z, z ∈ d'.side i → capHostMap W U c c' (r / r') z ∈ d.side j →
      F j (capHostMap W U c c' (r / r') z) ≤ F' i z)
    (hF' : ∀ i j w, w ∈ d.side i → capHostMap U W c' c (r' / r) w ∈ d'.side j →
      F' j (capHostMap U W c' c (r' / r) w) ≤ F i w) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (capOperator (capSobolevData W.toFun dz c r L δ d.surface) d F J).index =
      (capOperator (capSobolevData U.toFun dz' c' r' L δ d'.surface) d' F' J).index :=
  ConformalPullback.capOperator_index_eq
    (capPullback_isInversePair W U hr hr' hdz hdz' hF hF') hJ

end Pullback

end JainFirst.Unconditional.Polygon.Caps.Degree
