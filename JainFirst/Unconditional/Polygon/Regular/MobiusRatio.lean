module

public import JainFirst.Floer.StableNormalizerFamily
public import JainFirst.Unconditional.Polygon.Orbit.TransportUniform
import all JainFirst.Floer.StableNormalizerFamily
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGaugeFormula
import all JainFirst.NativeInterface.V2.TriangleGauge

/-!
# The stable normalizer as a Möbius map and its puncture quotients

Source: the explicit three-point normalization of a stable marked disc (an automorphism of the disc
is determined by three boundary points; in the Cayley half-plane coordinate it is a positive real
affine map), as used by Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9e–9f, for the
moduli of stable discs; McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §6.2 (the
quotient by the automorphism group).

For a stable polygon domain `d` (`2 ≤ n`), the inverse stable normalizer `h_d` (from the normalized
domain `e_d` to `d`) is the fractional linear map
`h_d y = ζ₀(d) · mobN (a d) (b d) y / mobD (a d) (b d) y` with `a d > 0` and `a`, `b` continuous in
the angles (`exists_invNormalizer_formula`). For a Möbius map the puncture quotient
`(1 - h y / h ζ) / (1 - y / ζ)` has the continuous extension `mobRatio a b ζ y =
-4 a ζ / (mobN a b ζ · mobD a b y)` (`mob_quotient_eq`), which lies in the slit plane on the closed
disc (`invNormalizerRatio_mem_slitPlane`); hence

* **`arg_invNormalizer_sub`**: on the surface of `e_d`,
  `arg (1 - h_d y / ζⱼ(d)) - arg (1 - y / ζⱼ(e_d)) = arg (invNormalizerRatio hn j d y)`;
* `continuousAt_invNormalizerRatio`: `invNormalizerRatio hn j` is jointly continuous on
  domains × closed disc; `continuous_invNormalizer`: so is `(d, y) ↦ h_d y`;
* `continuous_stableNormalizedDomain_angle`: the normalized angles depend continuously on `d`.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-! ### Möbius algebra -/

/-- The numerator of the Cayley affine map `y ↦ cayley (a · inverseCayley y + b)` (cleared). -/
@[expose] def mobN (a b : ℝ) (y : ℂ) : ℂ := (a : ℂ) * I * (1 + y) + ((b : ℂ) - I) * (1 - y)

/-- The denominator of the Cayley affine map (cleared). -/
@[expose] def mobD (a b : ℝ) (y : ℂ) : ℂ := (a : ℂ) * I * (1 + y) + ((b : ℂ) + I) * (1 - y)

/-- The continuous extension of the puncture quotient of the Möbius map. -/
@[expose] def mobRatio (a b : ℝ) (ζ y : ℂ) : ℂ := -4 * (a : ℂ) * ζ / (mobN a b ζ * mobD a b y)

theorem mob_cross (a b : ℝ) (ζ y : ℂ) :
    mobN a b ζ * mobD a b y - mobN a b y * mobD a b ζ = -4 * (a : ℂ) * (ζ - y) := by
  unfold mobN mobD
  linear_combination (4 * (a : ℂ) * (ζ - y)) * I_sq

theorem mobD_ne_zero {a : ℝ} (ha : 0 < a) (b : ℝ) {y : ℂ} (hy : y ∈ closedDisc) :
    mobD a b y ≠ 0 :=
  affineDenominator_ne_zero a b ha hy

/-- **The puncture quotient of a Möbius map.** -/
theorem mob_quotient_eq (P : ℂ) (hP : P ≠ 0) (a b : ℝ) {ζ y : ℂ} (hNζ : mobN a b ζ ≠ 0)
    (hDζ : mobD a b ζ ≠ 0) (hDy : mobD a b y ≠ 0) (hζ : ζ ≠ 0) (hyζ : y ≠ ζ) :
    (1 - P * (mobN a b y / mobD a b y) / (P * (mobN a b ζ / mobD a b ζ))) / (1 - y / ζ) =
      mobRatio a b ζ y := by
  have hsub : ζ - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyζ)
  have e1 : P * (mobN a b y / mobD a b y) / (P * (mobN a b ζ / mobD a b ζ)) =
      (mobN a b y * mobD a b ζ) / (mobD a b y * mobN a b ζ) := by
    field_simp
  have e2 : 1 - (mobN a b y * mobD a b ζ) / (mobD a b y * mobN a b ζ) =
      (mobN a b ζ * mobD a b y - mobN a b y * mobD a b ζ) / (mobN a b ζ * mobD a b y) := by
    field_simp
  have h1 : (1 : ℂ) - y / ζ = (ζ - y) / ζ := by field_simp
  rw [e1, e2, mob_cross, h1, mobRatio]
  field_simp

/-- On the closed disc, away from a boundary point `ζ`, `1 - w/ζ` has positive real part. -/
theorem re_one_sub_div_pos {w ζ : ℂ} (hw : ‖w‖ ≤ 1) (hζ : ‖ζ‖ = 1) (hne : w ≠ ζ) :
    0 < (1 - w / ζ).re := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact zero_ne_one hζ
  have hy : ‖w / ζ‖ ≤ 1 := by
    rw [norm_div, hζ, div_one]
    exact hw
  have hy1 : w / ζ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hζ0).1 h)
  set y := w / ζ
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

/-- A quotient of two complex numbers with positive real part lies in the slit plane. -/
theorem div_mem_slitPlane_of_re_pos {u w : ℂ} (hu : 0 < u.re) (hw : 0 < w.re) :
    u / w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  simp only [not_or, not_lt, ne_eq, not_not] at h
  obtain ⟨hre, him⟩ := h
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  set r := u / w with hr
  have hu' : u = r * w := by rw [hr]; field_simp
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hu', hr'] at hu
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hu
  nlinarith

/-! ### Continuity of the Cayley coordinates of the angles -/

variable {n : ℕ}

theorem continuousAt_boundaryCayleyCoordinate {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    ContinuousAt boundaryCayleyCoordinate θ := by
  unfold boundaryCayleyCoordinate
  exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).neg.continuousAt).div
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt (sin_half_pos hθ).ne'

/-- The angle differences to the output are in `(0, 2π)`. -/
theorem angle_sub_mem (d : PolygonDomain n) {i : Fin (n + 1)} (hi : i ≠ 0) :
    d.angle i - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (d.ordered (Fin.pos_iff_ne_zero.mpr hi)),
    (sub_le_self _ (d.angle_nonneg 0)).trans_lt (d.angle_lt i)⟩

theorem continuous_angle (i : Fin (n + 1)) : Continuous (fun d : PolygonDomain n ↦ d.angle i) :=
  (continuous_apply i).comp continuous_induced_dom

/-- The Cayley coordinate of an input angle relative to the output is continuous. -/
theorem continuous_cayleyCoordinate {i : Fin (n + 1)} (hi : i ≠ 0) :
    Continuous (fun d : PolygonDomain n ↦ boundaryCayleyCoordinate (d.angle i - d.angle 0)) := by
  rw [continuous_iff_continuousAt]
  intro d
  exact ContinuousAt.comp (g := boundaryCayleyCoordinate)
    (continuousAt_boundaryCayleyCoordinate (angle_sub_mem d hi))
    ((continuous_angle i).sub (continuous_angle 0)).continuousAt

theorem continuous_boundaryCayleyAngle : Continuous boundaryCayleyAngle :=
  contDiff_boundaryCayleyAngle.continuous

/-! ### The inverse normalizer -/

private theorem frameIndex_ne_zero (hn : 2 ≤ n) {i : Fin 3} (hi : i ≠ 0) : frameIndex hn i ≠ 0 :=
  (frameIndex_strictMono hn).injective.ne hi |>.trans_eq (by rfl)

private theorem continuous_frameCoordinate (hn : 2 ≤ n) {i : Fin 3} (hi : i ≠ 0) :
    Continuous (fun d : PolygonDomain n ↦ triangleCayleyCoordinate (frameTriangle hn d) i) := by
  have h := continuous_cayleyCoordinate (n := n) (frameIndex_ne_zero hn hi)
  have he : (fun d : PolygonDomain n ↦ triangleCayleyCoordinate (frameTriangle hn d) i) =
      fun d ↦ boundaryCayleyCoordinate (d.angle (frameIndex hn i) - d.angle 0) := by
    funext d
    rfl
  rw [he]
  exact h

/-- **The inverse stable normalizer is a Möbius map with continuous coefficients.** -/
theorem exists_invNormalizer_formula (hn : 2 ≤ n) :
    ∃ a b : PolygonDomain n → ℝ, Continuous a ∧ Continuous b ∧ (∀ d, 0 < a d) ∧
      ∀ d, ∀ y ∈ closedDisc, (stableNormalizer hn d).invFun y =
        d.puncture 0 * (mobN (a d) (b d) y / mobD (a d) (b d) y) := by
  refine ⟨fun d ↦ triangleGaugeScale normalizedTriangle (frameTriangle hn d),
    fun d ↦ triangleGaugeShift normalizedTriangle (frameTriangle hn d), ?_, ?_,
    fun d ↦ triangleGaugeScale_pos _ _, fun d y hy ↦ ?_⟩
  · unfold triangleGaugeScale
    exact ((continuous_frameCoordinate hn (by decide : (2 : Fin 3) ≠ 0)).sub
      (continuous_frameCoordinate hn (by decide : (1 : Fin 3) ≠ 0))).div_const _
  · unfold triangleGaugeShift triangleGaugeScale
    exact (continuous_frameCoordinate hn (by decide : (1 : Fin 3) ≠ 0)).sub
      ((((continuous_frameCoordinate hn (by decide : (2 : Fin 3) ≠ 0)).sub
        (continuous_frameCoordinate hn (by decide : (1 : Fin 3) ≠ 0))).div_const _).mul
          continuous_const)
  · change (triangleNormalizer (frameTriangle hn d)).invFun y = _
    rw [triangleNormalizer_inv_eqOn_reverseGauge (frameTriangle hn d) hy,
      ← triangleGaugeFormula_eq normalizedTriangle (frameTriangle hn d) hy]
    have hrot : rotated (normalizedTriangle.angle, (frameTriangle hn d).angle, y) = y := by
      change (phase (normalizedTriangle.angle 0))⁻¹ * y = y
      rw [normalizedTriangle_mem.1]
      simp [phase]
    unfold triangleGaugeFormula
    rw [hrot]
    rfl

/-- The scale of the inverse normalizer. -/
def invScale (hn : 2 ≤ n) : PolygonDomain n → ℝ := (exists_invNormalizer_formula hn).choose

/-- The shift of the inverse normalizer. -/
def invShift (hn : 2 ≤ n) : PolygonDomain n → ℝ :=
  (exists_invNormalizer_formula hn).choose_spec.choose

theorem continuous_invScale (hn : 2 ≤ n) : Continuous (invScale hn) :=
  (exists_invNormalizer_formula hn).choose_spec.choose_spec.1

theorem continuous_invShift (hn : 2 ≤ n) : Continuous (invShift hn) :=
  (exists_invNormalizer_formula hn).choose_spec.choose_spec.2.1

theorem invScale_pos (hn : 2 ≤ n) (d : PolygonDomain n) : 0 < invScale hn d :=
  (exists_invNormalizer_formula hn).choose_spec.choose_spec.2.2.1 d

theorem invNormalizer_eq (hn : 2 ≤ n) (d : PolygonDomain n) {y : ℂ} (hy : y ∈ closedDisc) :
    (stableNormalizer hn d).invFun y =
      d.puncture 0 * (mobN (invScale hn d) (invShift hn d) y /
        mobD (invScale hn d) (invShift hn d) y) :=
  (exists_invNormalizer_formula hn).choose_spec.choose_spec.2.2.2 d y hy

theorem puncture_ne_zero' (d : PolygonDomain n) (i : Fin (n + 1)) : d.puncture i ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_puncture' (d : PolygonDomain n) (i : Fin (n + 1)) : ‖d.puncture i‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary i)

/-- **Joint continuity of the inverse normalizer** on domains × closed disc. -/
theorem continuousAt_invNormalizer (hn : 2 ≤ n) (d : PolygonDomain n) {y : ℂ}
    (hy : y ∈ closedDisc) :
    ContinuousAt (fun q : PolygonDomain n × closedDisc ↦ (stableNormalizer hn q.1).invFun q.2)
      (d, ⟨y, hy⟩) := by
  have he : (fun q : PolygonDomain n × closedDisc ↦ (stableNormalizer hn q.1).invFun q.2) =
      fun q ↦ q.1.puncture 0 * (mobN (invScale hn q.1) (invShift hn q.1) q.2 /
        mobD (invScale hn q.1) (invShift hn q.1) q.2) :=
    funext fun q ↦ invNormalizer_eq hn q.1 q.2.property
  rw [he]
  have hP : Continuous (fun q : PolygonDomain n × closedDisc ↦ q.1.puncture 0) := by
    unfold PolygonDomain.puncture
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_angle 0).comp continuous_fst)).mul
        continuous_const)
  have ha := (continuous_invScale hn).comp (continuous_fst (X := PolygonDomain n) (Y := closedDisc))
  have hb := (continuous_invShift hn).comp (continuous_fst (X := PolygonDomain n) (Y := closedDisc))
  have hyc : Continuous (fun q : PolygonDomain n × closedDisc ↦ (q.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hN : Continuous (fun q : PolygonDomain n × closedDisc ↦
      mobN (invScale hn q.1) (invShift hn q.1) q.2) := by
    unfold mobN
    exact ((Complex.continuous_ofReal.comp ha).mul continuous_const).mul
      (continuous_const.add hyc) |>.add (((Complex.continuous_ofReal.comp hb).sub
        continuous_const).mul (continuous_const.sub hyc))
  have hD : Continuous (fun q : PolygonDomain n × closedDisc ↦
      mobD (invScale hn q.1) (invShift hn q.1) q.2) := by
    unfold mobD
    exact ((Complex.continuous_ofReal.comp ha).mul continuous_const).mul
      (continuous_const.add hyc) |>.add (((Complex.continuous_ofReal.comp hb).add
        continuous_const).mul (continuous_const.sub hyc))
  exact hP.continuousAt.mul (hN.continuousAt.div hD.continuousAt
    (mobD_ne_zero (invScale_pos hn d) _ hy))

/-! ### Continuity of the normalized domain -/

/-- **The normalized angles depend continuously on the domain.** -/
theorem continuous_stableNormalizedDomain_angle (hn : 2 ≤ n) (i : Fin (n + 1)) :
    Continuous (fun d : PolygonDomain n ↦ (stableNormalizedDomain hn d).val.angle i) := by
  by_cases hi : i = 0
  · subst i
    have h : (fun d : PolygonDomain n ↦ (stableNormalizedDomain hn d).val.angle 0) =
        fun _ ↦ 0 := by
      funext d
      change normalizedAngle hn d 0 = 0
      simp [normalizedAngle]
    rw [h]
    exact continuous_const
  · have h : (fun d : PolygonDomain n ↦ (stableNormalizedDomain hn d).val.angle i) =
        fun d ↦ boundaryCayleyAngle (normalizedCoordinate hn d i) := by
      funext d
      change normalizedAngle hn d i = _
      rw [normalizedAngle, ite_eq_right hi]
    rw [h]
    refine continuous_boundaryCayleyAngle.comp ?_
    unfold normalizedCoordinate triangleGaugeShift triangleGaugeScale
    have hs : Continuous (fun d : PolygonDomain n ↦ sourceCoordinate d i) := by
      unfold sourceCoordinate
      exact continuous_cayleyCoordinate hi
    have hc2 := continuous_frameCoordinate hn (n := n) (by decide : (2 : Fin 3) ≠ 0)
    have hc1 := continuous_frameCoordinate hn (n := n) (by decide : (1 : Fin 3) ≠ 0)
    have hden : ∀ d : PolygonDomain n, triangleCayleyCoordinate (frameTriangle hn d) 2 -
        triangleCayleyCoordinate (frameTriangle hn d) 1 ≠ 0 :=
      fun d ↦ sub_ne_zero.mpr (triangleCayleyCoordinate_lt (frameTriangle hn d)).ne'
    have hscale : Continuous (fun d : PolygonDomain n ↦
        (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
          (triangleCayleyCoordinate (frameTriangle hn d) 2 -
            triangleCayleyCoordinate (frameTriangle hn d) 1)) :=
      continuous_const.div (hc2.sub hc1) hden
    exact (hscale.mul hs).add (continuous_const.sub (hscale.mul hc1))

theorem continuous_stableNormalizedDomain_puncture (hn : 2 ≤ n) (i : Fin (n + 1)) :
    Continuous (fun d : PolygonDomain n ↦ (stableNormalizedDomain hn d).val.puncture i) := by
  unfold PolygonDomain.puncture
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_stableNormalizedDomain_angle hn i)).mul continuous_const)

/-! ### The puncture quotients of the inverse normalizer -/

/-- **The puncture quotient of the inverse normalizer** at the `j`-th puncture, extended
continuously to the whole closed disc. -/
def invNormalizerRatio (hn : 2 ≤ n) (j : Fin (n + 1)) (d : PolygonDomain n) (y : ℂ) : ℂ :=
  mobRatio (invScale hn d) (invShift hn d) ((stableNormalizedDomain hn d).val.puncture j) y

/-- The inverse normalizer sends the normalized punctures to the original ones. -/
theorem invNormalizer_puncture (hn : 2 ≤ n) (d : PolygonDomain n) (j : Fin (n + 1)) :
    (stableNormalizer hn d).invFun ((stableNormalizedDomain hn d).val.puncture j) = d.puncture j :=
  stableNormalizer_inv_puncture hn d j

theorem mobN_puncture_ne_zero (hn : 2 ≤ n) (d : PolygonDomain n) (j : Fin (n + 1)) :
    mobN (invScale hn d) (invShift hn d) ((stableNormalizedDomain hn d).val.puncture j) ≠ 0 := by
  intro h
  have h1 := invNormalizer_puncture hn d j
  rw [invNormalizer_eq hn d (sphere_subset_closedBall
    ((stableNormalizedDomain hn d).val.puncture_mem_discBoundary j)), h, zero_div, mul_zero] at h1
  exact puncture_ne_zero' d j h1.symm

/-- The quotient identity on the closed disc minus the puncture. -/
theorem invNormalizerRatio_eq (hn : 2 ≤ n) (d : PolygonDomain n) (j : Fin (n + 1)) {y : ℂ}
    (hy : y ∈ closedDisc) (hyζ : y ≠ (stableNormalizedDomain hn d).val.puncture j) :
    (1 - (stableNormalizer hn d).invFun y / d.puncture j) /
        (1 - y / (stableNormalizedDomain hn d).val.puncture j) =
      invNormalizerRatio hn j d y := by
  have hζ := sphere_subset_closedBall
    ((stableNormalizedDomain hn d).val.puncture_mem_discBoundary j)
  rw [← invNormalizer_puncture hn d j, invNormalizer_eq hn d hy, invNormalizer_eq hn d hζ]
  exact mob_quotient_eq _ (puncture_ne_zero' d 0) _ _ (mobN_puncture_ne_zero hn d j)
    (mobD_ne_zero (invScale_pos hn d) _ hζ) (mobD_ne_zero (invScale_pos hn d) _ hy)
    (puncture_ne_zero' _ j) hyζ

/-- `1 - h y / ζⱼ(d)` has positive real part off the puncture. -/
theorem re_one_sub_invNormalizer_pos (hn : 2 ≤ n) (d : PolygonDomain n) (j : Fin (n + 1))
    {y : ℂ} (hy : y ∈ closedDisc) (hyζ : y ≠ (stableNormalizedDomain hn d).val.puncture j) :
    0 < (1 - (stableNormalizer hn d).invFun y / d.puncture j).re := by
  have hζ := sphere_subset_closedBall
    ((stableNormalizedDomain hn d).val.puncture_mem_discBoundary j)
  refine re_one_sub_div_pos ?_ (norm_puncture' d j) ?_
  · have h2 : (stableNormalizer hn d).invFun y ∈ closedDisc :=
      (stableNormalizer hn d).symm.mapsTo_closed hy
    simpa [closedDisc] using h2
  · intro h
    rw [← invNormalizer_puncture hn d j] at h
    have h' := congrArg (stableNormalizer hn d).toFun h
    rw [(stableNormalizer hn d).inverse.2 hy, (stableNormalizer hn d).inverse.2 hζ] at h'
    exact hyζ h'

/-- **The arguments of the puncture factors along the inverse normalizer.** -/
theorem arg_invNormalizer_sub (hn : 2 ≤ n) (d : PolygonDomain n) (j : Fin (n + 1)) {y : ℂ}
    (hy : y ∈ closedDisc) (hyζ : y ≠ (stableNormalizedDomain hn d).val.puncture j) :
    (1 - (stableNormalizer hn d).invFun y / d.puncture j).arg -
        (1 - y / (stableNormalizedDomain hn d).val.puncture j).arg =
      (invNormalizerRatio hn j d y).arg := by
  rw [Orbit.arg_sub_arg_eq_arg_div (re_one_sub_invNormalizer_pos hn d j hy hyζ)
    (re_one_sub_div_pos (by simpa [closedDisc] using hy) (norm_puncture' _ j) hyζ),
    invNormalizerRatio_eq hn d j hy hyζ]

theorem continuousAt_invNormalizerRatio (hn : 2 ≤ n) (j : Fin (n + 1)) (d : PolygonDomain n)
    {y : ℂ} (hy : y ∈ closedDisc) :
    ContinuousAt (fun q : PolygonDomain n × closedDisc ↦ invNormalizerRatio hn j q.1 q.2)
      (d, ⟨y, hy⟩) := by
  unfold invNormalizerRatio mobRatio
  have ha := (continuous_invScale hn).comp (continuous_fst (X := PolygonDomain n) (Y := closedDisc))
  have hb := (continuous_invShift hn).comp (continuous_fst (X := PolygonDomain n) (Y := closedDisc))
  have hζ := (continuous_stableNormalizedDomain_puncture hn j).comp
    (continuous_fst (X := PolygonDomain n) (Y := closedDisc))
  have hyc : Continuous (fun q : PolygonDomain n × closedDisc ↦ (q.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hN : Continuous (fun q : PolygonDomain n × closedDisc ↦
      mobN (invScale hn q.1) (invShift hn q.1) ((stableNormalizedDomain hn q.1).val.puncture j)) := by
    unfold mobN
    exact ((Complex.continuous_ofReal.comp ha).mul continuous_const).mul
      (continuous_const.add hζ) |>.add (((Complex.continuous_ofReal.comp hb).sub
        continuous_const).mul (continuous_const.sub hζ))
  have hD : Continuous (fun q : PolygonDomain n × closedDisc ↦
      mobD (invScale hn q.1) (invShift hn q.1) q.2) := by
    unfold mobD
    exact ((Complex.continuous_ofReal.comp ha).mul continuous_const).mul
      (continuous_const.add hyc) |>.add (((Complex.continuous_ofReal.comp hb).add
        continuous_const).mul (continuous_const.sub hyc))
  have hnum : Continuous (fun q : PolygonDomain n × closedDisc ↦
      -4 * (invScale hn q.1 : ℂ) * (stableNormalizedDomain hn q.1).val.puncture j) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ha)).mul hζ
  exact hnum.continuousAt.div (hN.mul hD).continuousAt
    (mul_ne_zero (mobN_puncture_ne_zero hn d j) (mobD_ne_zero (invScale_pos hn d) _ hy))

/-- **The puncture quotient lies in the slit plane** on the whole closed disc (at the puncture
by the radial limit of quotients with positive real part). -/
theorem invNormalizerRatio_mem_slitPlane (hn : 2 ≤ n) (j : Fin (n + 1)) (d : PolygonDomain n)
    {y : ℂ} (hy : y ∈ closedDisc) : invNormalizerRatio hn j d y ∈ slitPlane := by
  set ζ := (stableNormalizedDomain hn d).val.puncture j with hζdef
  have hζ1 : ‖ζ‖ = 1 := norm_puncture' _ j
  have hζD : ζ ∈ closedDisc := by simp [closedDisc, hζ1]
  have hpos : ∀ w ∈ closedDisc, w ≠ ζ → 0 < (invNormalizerRatio hn j d w).re ∨
      invNormalizerRatio hn j d w ∈ slitPlane := by
    intro w hw hwζ
    right
    rw [← invNormalizerRatio_eq hn d j hw hwζ]
    exact div_mem_slitPlane_of_re_pos (re_one_sub_invNormalizer_pos hn d j hw hwζ)
      (re_one_sub_div_pos (by simpa [closedDisc] using hw) hζ1 hwζ)
  by_cases hyζ : y = ζ
  · subst hyζ
    -- radial limit
    have hne : invNormalizerRatio hn j d ζ ≠ 0 := by
      unfold invNormalizerRatio mobRatio
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.2 (invScale_pos hn d).ne')) (puncture_ne_zero' _ j))
        (mul_ne_zero (mobN_puncture_ne_zero hn d j) (mobD_ne_zero (invScale_pos hn d) _ hζD))
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ closedDisc := by
      intro t ht
      simp only [closedDisc, mem_closedBall_zero_iff, norm_mul, hζ1, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have hcont : Tendsto (fun t : ℝ ↦ invNormalizerRatio hn j d ((t : ℂ) * ζ)) (𝓝 1)
        (𝓝 (invNormalizerRatio hn j d ζ)) := by
      have hD : ContinuousAt (fun w ↦ invNormalizerRatio hn j d w) ζ := by
        unfold invNormalizerRatio mobRatio
        refine continuousAt_const.div (continuousAt_const.mul ?_)
          (mul_ne_zero (mobN_puncture_ne_zero hn d j) (mobD_ne_zero (invScale_pos hn d) _ hζD))
        unfold mobD
        fun_prop
      have hl : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝 1) (𝓝 ζ) := by
        have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * ζ) := by fun_prop
        have := hc.tendsto (1 : ℝ)
        simpa using this
      exact hD.tendsto.comp hl
    have hre : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (invNormalizerRatio hn j d ((t : ℂ) * ζ)).re := by
      intro t ht
      have hw := hseg t ⟨ht.1.le, ht.2.le⟩
      have hwζ : (t : ℂ) * ζ ≠ ζ := by
        intro h
        have : ((t : ℂ) - 1) * ζ = 0 := by rw [sub_mul, one_mul, h, sub_self]
        rcases mul_eq_zero.1 this with h' | h'
        · have : (t : ℂ) = 1 := sub_eq_zero.1 h'
          exact ht.2.ne (by exact_mod_cast this)
        · exact puncture_ne_zero' _ j h'
      rw [← invNormalizerRatio_eq hn d j hw hwζ]
      have hden : (1 : ℂ) - (t : ℂ) * ζ / ζ = ((1 - t : ℝ) : ℂ) := by
        rw [mul_div_assoc, div_self (puncture_ne_zero' _ j), mul_one]
        push_cast
        ring
      rw [hden, Complex.div_ofReal_re]
      exact div_pos (re_one_sub_invNormalizer_pos hn d j hw hwζ) (by linarith [ht.2])
    have hge : 0 ≤ (invNormalizerRatio hn j d ζ).re := by
      have ht : Tendsto (fun t : ℝ ↦ (invNormalizerRatio hn j d ((t : ℂ) * ζ)).re) (𝓝[<] 1)
          (𝓝 (invNormalizerRatio hn j d ζ).re) := by
        exact (Complex.continuous_re.tendsto _).comp (hcont.mono_left nhdsWithin_le_nhds)
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t htI
      exact (hre t htI).le
    rw [mem_slitPlane_iff]
    rcases hge.lt_or_eq with h | h
    · exact Or.inl h
    · right
      intro him
      exact hne (Complex.ext h.symm him)
  · rcases hpos y hy hyζ with h | h
    · exact mem_slitPlane_iff.2 (Or.inl h)
    · exact h

end JainFirst.Unconditional.Polygon.Regular
