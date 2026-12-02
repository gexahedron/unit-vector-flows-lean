module

public import JainFirst.Pairwise.EdgeShearMonotone
public import JainFirst.Pairwise.PlaneHandleSmoothing
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all JainFirst.Pairwise.PlaneHandleSmoothing

/-!
# Positive height for the actual outgoing smoothing

The coordinates below are the coordinates of the existing outgoing arc, not
an independently selected monotone curve. A single periodic shear gives a
strictly increasing height on its entire unwrapped parametrization. The
ambient cutoff lift and Hamiltonian identification remain separate.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

/-- The actual unwrapped longitude of the outgoing smoothing. -/
def sphereEndLongitude (R d : ℝ) : ℝ := arcLongitudeCoordinate R d

/-- The actual reduced height of the outgoing smoothing. -/
def sphereEndHeight (R d : ℝ) : ℝ := arcHeightCoordinate R d

theorem contDiff_sphereEndLongitude (R : ℝ) :
    ContDiff ℝ ∞ (sphereEndLongitude R) := contDiff_arcLongitudeCoordinate R

theorem contDiff_sphereEndHeight (R : ℝ) :
    ContDiff ℝ ∞ (sphereEndHeight R) := contDiff_arcHeightCoordinate R

theorem sphereEndLongitude_bounds {R : ℝ} (hR : 0 < R) (d : ℝ) :
    sphereEndLongitude R d ∈ Icc 0 Real.pi := arcLongitudeCoordinate_bounds hR d

theorem sphereEndHeight_monotone {R : ℝ} (hR : 0 < R) :
    Monotone (sphereEndHeight R) := arcHeightCoordinate_monotone hR

theorem sphereEndHeight_add_longitude (R d : ℝ) :
    sphereEndHeight R d + sphereEndLongitude R d = d := by
  dsimp [sphereEndHeight, sphereEndLongitude, arcHeightCoordinate]
  ring

theorem deriv_sphereEndHeight_add_longitude (R d : ℝ) :
    deriv (sphereEndHeight R) d + deriv (sphereEndLongitude R) d = 1 := by
  have hH := (((contDiff_sphereEndHeight R).differentiable (by simp)).differentiableAt (x := d)).hasDerivAt
  have hX := (((contDiff_sphereEndLongitude R).differentiable (by simp)).differentiableAt (x := d)).hasDerivAt
  have h := hH.add hX
  have he : (fun d ↦ sphereEndHeight R d + sphereEndLongitude R d) = id :=
    funext (sphereEndHeight_add_longitude R)
  change HasDerivAt (fun d ↦ sphereEndHeight R d + sphereEndLongitude R d) _ d at h
  rw [he] at h
  exact h.unique (hasDerivAt_id d)

/-- The longitude velocity is zero at either global endpoint of its range. -/
theorem deriv_sphereEndLongitude_eq_zero_at_endpoint {R d : ℝ} (hR : 0 < R)
    (hd : sphereEndLongitude R d = 0 ∨ sphereEndLongitude R d = Real.pi) :
    deriv (sphereEndLongitude R) d = 0 := by
  rcases hd with hd | hd
  · apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall fun e ↦ by
      rw [hd]
      exact (sphereEndLongitude_bounds hR e).1
  · apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall fun e ↦ by
      rw [hd]
      exact (sphereEndLongitude_bounds hR e).2

/-- Every zero of the original height velocity is strictly inside the
unwrapped longitude interval. -/
theorem sphereEndLongitude_mem_Ioo_of_height_velocity_zero {R d : ℝ} (hR : 0 < R)
    (hd : deriv (sphereEndHeight R) d = 0) :
    sphereEndLongitude R d ∈ Ioo 0 Real.pi := by
  have hsum := deriv_sphereEndHeight_add_longitude R d
  have hx : deriv (sphereEndLongitude R) d = 1 := by linarith
  have hbounds := sphereEndLongitude_bounds hR d
  constructor
  · refine lt_of_le_of_ne hbounds.1 ?_
    intro he
    have hz := deriv_sphereEndLongitude_eq_zero_at_endpoint hR (Or.inl he.symm)
    linarith
  · refine lt_of_le_of_ne hbounds.2 ?_
    intro he
    have hz := deriv_sphereEndLongitude_eq_zero_at_endpoint hR (Or.inr he)
    linarith

private theorem cos_longitude_lt_one_of_height_velocity_zero {R d : ℝ} (hR : 0 < R)
    (hd : deriv (sphereEndHeight R) d = 0) :
    Real.cos (2 * sphereEndLongitude R d) < 1 := by
  have hx := sphereEndLongitude_mem_Ioo_of_height_velocity_zero hR hd
  refine lt_of_le_of_ne (Real.cos_le_one _) ?_
  intro he
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos, hx.1] : -(2 * Real.pi) < 2 * sphereEndLongitude R d)
    (by linarith [hx.2] : 2 * sphereEndLongitude R d < 2 * Real.pi)).mp he
  linarith [hx.1]

/-- On every compact parameter set, one angular parameter and all sufficiently
small positive shear scales give positive height velocity on the actual arc. -/
theorem exists_sphereEndHeightShear_on_compact {R : ℝ} (hR : 0 < R)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ a : ℝ, 1 < a ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ d ∈ K, 0 < deriv (sphereEndHeight R) d +
        ε * (deriv (EdgeShear.shift a) (sphereEndLongitude R d) *
          deriv (sphereEndLongitude R) d) := by
  let Z : Set ℝ := K ∩ {d | deriv (sphereEndHeight R) d = 0}
  have hH : Continuous (deriv (sphereEndHeight R)) :=
    (contDiff_sphereEndHeight R).continuous_deriv (by simp)
  have hX : Continuous (deriv (sphereEndLongitude R)) :=
    (contDiff_sphereEndLongitude R).continuous_deriv (by simp)
  have hZ : IsCompact Z := hK.inter_right (isClosed_eq hH continuous_const)
  have hcos : Continuous (fun d ↦ Real.cos (2 * sphereEndLongitude R d)) :=
    Real.continuous_cos.comp (continuous_const.mul (contDiff_sphereEndLongitude R).continuous)
  obtain ⟨c, hc, hbound⟩ : ∃ c : ℝ, c < 1 ∧
      ∀ d ∈ Z, Real.cos (2 * sphereEndLongitude R d) ≤ c := by
    rcases Z.eq_empty_or_nonempty with hzero | hne
    · exact ⟨0, by norm_num, by simp [hzero]⟩
    · obtain ⟨d, hd, hmax⟩ := hZ.exists_isMaxOn hne hcos.continuousOn
      exact ⟨_, cos_longitude_lt_one_of_height_velocity_zero hR hd.2, hmax⟩
  obtain ⟨a, ha, hslope⟩ := EdgeShear.exists_positive_slope hc
  refine ⟨a, ha, ?_⟩
  apply EdgeShear.exists_small_positive_perturbation hK hH
  · exact ((EdgeShear.continuous_deriv_shift ha).comp
      (contDiff_sphereEndLongitude R).continuous).mul hX
  · exact fun d _ ↦ (sphereEndHeight_monotone hR).deriv_nonneg
  · intro d hd hzero
    have hx : deriv (sphereEndLongitude R) d = 1 := by
      linarith [deriv_sphereEndHeight_add_longitude R d]
    rw [hx, mul_one]
    exact hslope _ (hbound d ⟨hd, hzero⟩)

/-- The height after the prescribed periodic shear. -/
def sphereEndShearedHeight (R a ε d : ℝ) : ℝ :=
  sphereEndHeight R d + ε * EdgeShear.shift a (sphereEndLongitude R d)

/-- Smoothness is for the actual globally defined sheared height. -/
theorem contDiff_sphereEndShearedHeight {a : ℝ} (ha : 1 < a) (R ε : ℝ) :
    ContDiff ℝ ∞ (sphereEndShearedHeight R a ε) :=
  (contDiff_sphereEndHeight R).add (contDiff_const.mul
    ((EdgeShear.contDiff_shift ha).comp (contDiff_sphereEndLongitude R)))

theorem hasDerivAt_sphereEndShearedHeight {a : ℝ} (ha : 1 < a) (R ε d : ℝ) :
    HasDerivAt (sphereEndShearedHeight R a ε)
      (deriv (sphereEndHeight R) d + ε *
        (deriv (EdgeShear.shift a) (sphereEndLongitude R d) *
          deriv (sphereEndLongitude R) d)) d := by
  have hH := (((contDiff_sphereEndHeight R).differentiable (by simp)).differentiableAt (x := d)).hasDerivAt
  have hX := (((contDiff_sphereEndLongitude R).differentiable (by simp)).differentiableAt (x := d)).hasDerivAt
  have hshift := (EdgeShear.shift_hasDerivAt ha (sphereEndLongitude R d)).comp d hX
  rw [← (EdgeShear.shift_hasDerivAt ha (sphereEndLongitude R d)).deriv] at hshift
  exact hH.add (hshift.const_mul ε)

theorem sphereEndLongitude_lower {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d ≤ -1) : sphereEndLongitude R d = 0 := by
  have he := sphereEndHeight_add_longitude R d
  have hh : sphereEndHeight R d = d := arcHeightCoordinate_lower hR hsmall hd
  linarith

theorem sphereEndLongitude_upper {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : Real.pi + 1 ≤ d) : sphereEndLongitude R d = Real.pi := by
  have he := sphereEndHeight_add_longitude R d
  have hh : sphereEndHeight R d = d - Real.pi := arcHeightCoordinate_upper hR hsmall hd
  linarith

/-- One logarithmic Hamiltonian and all sufficiently small positive scales
make the height of the actual outgoing arc strictly increasing everywhere.
The original vertical tails, and hence both completed poles, are fixed. -/
theorem exists_sphereEndHeightShear {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ a : ℝ, 1 < a ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ d, 0 < deriv (sphereEndShearedHeight R a ε) d) ∧
      StrictMono (sphereEndShearedHeight R a ε) ∧
      (∀ d, d ≤ -1 → sphereEndShearedHeight R a ε d = d) ∧
      (∀ d, Real.pi + 1 ≤ d → sphereEndShearedHeight R a ε d = d - Real.pi) := by
  obtain ⟨a, ha, ε₀, hε₀, hpos⟩ :=
    exists_sphereEndHeightShear_on_compact hR (isCompact_Icc (a := (-1 : ℝ)) (b := Real.pi + 1))
  refine ⟨a, ha, ε₀, hε₀, fun ε hε hsmallε ↦ ?_⟩
  have hderiv : ∀ d, 0 < deriv (sphereEndShearedHeight R a ε) d := by
    intro d
    rw [(hasDerivAt_sphereEndShearedHeight ha R ε d).deriv]
    by_cases hd : d ∈ Icc (-1 : ℝ) (Real.pi + 1)
    · exact hpos ε hε hsmallε d hd
    · have htail : sphereEndLongitude R d = 0 ∨ sphereEndLongitude R d = Real.pi := by
        by_cases hlo : d < -1
        · exact Or.inl (sphereEndLongitude_lower hR hsmall hlo.le)
        · exact Or.inr (sphereEndLongitude_upper hR hsmall (by
            by_contra! hhi
            exact hd ⟨le_of_not_gt hlo, hhi.le⟩))
      have hx := deriv_sphereEndLongitude_eq_zero_at_endpoint hR htail
      have hh : deriv (sphereEndHeight R) d = 1 := by
        linarith [deriv_sphereEndHeight_add_longitude R d]
      simp only [hx, hh, mul_zero, add_zero, zero_lt_one]
  refine ⟨hderiv, strictMono_of_deriv_pos hderiv, ?_, ?_⟩
  · intro d hd
    have hx := sphereEndLongitude_lower hR hsmall hd
    have hh : sphereEndHeight R d = d := arcHeightCoordinate_lower hR hsmall hd
    simp only [sphereEndShearedHeight, hh, hx, (EdgeShear.normalization a).2, mul_zero, add_zero]
  · intro d hd
    have hx := sphereEndLongitude_upper hR hsmall hd
    have hh : sphereEndHeight R d = d - Real.pi := arcHeightCoordinate_upper hR hsmall hd
    have hs : EdgeShear.shift a Real.pi = 0 := by
      simpa only [zero_add] using ((EdgeShear.periodic a 0).2.trans (EdgeShear.normalization a).2)
    simp only [sphereEndShearedHeight, hh, hx, hs, mul_zero, add_zero]

/-- Positive height with the fixed tails gives a single point of the actual
unwrapped source above each nonpolar reduced height. This is the graph step
in straightening the outgoing arc. -/
theorem sphereEndShearedHeight_unique_parameter {R a ε : ℝ} (ha : 1 < a)
    (hmono : StrictMono (sphereEndShearedHeight R a ε))
    (hlower : ∀ d, d ≤ -1 → sphereEndShearedHeight R a ε d = d)
    (hupper : ∀ d, Real.pi + 1 ≤ d →
      sphereEndShearedHeight R a ε d = d - Real.pi)
    {H : ℝ} (hH : H ∈ Ioo (-2 : ℝ) 2) :
    ∃! d : smoothedSurgeryArcSource, sphereEndShearedHeight R a ε d = H := by
  have hleft : sphereEndShearedHeight R a ε (-2) = -2 := hlower _ (by norm_num)
  have hright : sphereEndShearedHeight R a ε (Real.pi + 2) = 2 := by
    rw [hupper _ (by linarith)]
    ring
  have hc : Continuous (sphereEndShearedHeight R a ε) :=
    continuous_iff_continuousAt.mpr fun d ↦
      (hasDerivAt_sphereEndShearedHeight ha R ε d).continuousAt
  have hmem : H ∈ Icc (sphereEndShearedHeight R a ε (-2))
      (sphereEndShearedHeight R a ε (Real.pi + 2)) := by
    rw [hleft, hright]
    exact ⟨hH.1.le, hH.2.le⟩
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc
    (show (-2 : ℝ) ≤ Real.pi + 2 by linarith [Real.pi_pos]) hc.continuousOn hmem
  have hsource : d ∈ Ioo (-2 : ℝ) (Real.pi + 2) := by
    constructor
    · refine lt_of_le_of_ne hd.1 ?_
      intro hed
      subst d
      rw [hleft] at he
      linarith [hH.1]
    · refine lt_of_le_of_ne hd.2 ?_
      intro hed
      subst d
      rw [hright] at he
      linarith [hH.2]
  refine ⟨⟨d, hsource⟩, he, ?_⟩
  intro e he'
  apply Subtype.ext
  exact hmono.injective (he'.trans he.symm)

end JainFirst.Pairwise.GraphTrace
