module

public import JainFirst.Unconditional.Polygon.Caps.CapFredholm
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Refinement data of a once-punctured cap (support for Seidel (8.15)–(8.18) on caps)

For a once-punctured domain `d : Domain 0` with a strip-like end `e` and an `EndInverse` `G` that
inverts the CLOSED end, `exists_capRefinementData` constructs the auxiliary data used by
`capOperator_isFredholm_of_data`:

* an added boundary puncture `ζ' = e(−10, 0)` deep in the end, and the two-punctured domain
  `twoPunctureDomain` with punctures `ζ₀`, `ζ'` (a refinement of `d`);
* a cutoff `η = 1 − f` (`f` a smooth bump at `ζ'`), equal to one off a small ball around `ζ'` and zero
  near `ζ'`, with its differential controlled against the norm frame;
* a compact body `Kb` (points of depth `≤ 5` in a compact core) containing every point of depth `< 3`
  and avoiding the ball around `ζ'`.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Real Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.Native.StripAnalysis

/-- Every point of the unit circle is `exp (θ I)` with `θ ∈ [0, 2π)`. -/
theorem exists_angle_of_mem_discBoundary {z : ℂ} (hz : z ∈ discBoundary) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ Complex.exp ((θ : ℂ) * Complex.I) = z := by
  have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨toIcoMod hp 0 (Complex.arg z), (toIcoMod_mem_Ico hp 0 _).1, ?_, ?_⟩
  · simpa using (toIcoMod_mem_Ico hp 0 (Complex.arg z)).2
  · have h := toIcoMod_add_toIcoDiv_zsmul hp 0 (Complex.arg z)
    have h2 : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hn, Complex.ofReal_one, one_mul] at this
    generalize toIcoMod hp 0 (Complex.arg z) = t at h ⊢
    generalize toIcoDiv hp 0 (Complex.arg z) = k at h
    rw [← h2, ← h, zsmul_eq_mul]
    push_cast
    rw [add_mul, Complex.exp_add]
    have hk : Complex.exp ((k : ℂ) * (2 * (π : ℂ)) * Complex.I) = 1 := by
      rw [mul_assoc]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hk, mul_one]

/-- The closed disc with the two boundary punctures `exp (θ₁ I)`, `exp (θ₂ I)`. -/
@[expose] def twoPunctureDomain (θ₁ θ₂ : ℝ) (h₁ : 0 ≤ θ₁) (h₂ : θ₂ < 2 * π) (h : θ₁ < θ₂) :
    PolygonDomain 1 where
  angle := ![θ₁, θ₂]
  angle_nonneg i := by
    fin_cases i
    · simpa using h₁
    · simpa using h₁.trans h.le
  angle_lt i := by
    fin_cases i
    · simpa using h.trans h₂
    · simpa using h₂
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simpa using h
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

theorem mem_twoPunctureDomain_surface {θ₁ θ₂ : ℝ} {h₁ : 0 ≤ θ₁} {h₂ : θ₂ < 2 * π}
    {h : θ₁ < θ₂} {z : ℂ} :
    z ∈ (twoPunctureDomain θ₁ θ₂ h₁ h₂ h).surface ↔
      z ∈ closedDisc ∧ z ≠ Complex.exp ((θ₁ : ℂ) * Complex.I) ∧
        z ≠ Complex.exp ((θ₂ : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨hz, fun he ↦ hp ⟨0, by simp [PolygonDomain.puncture, twoPunctureDomain, he]⟩,
      fun he ↦ hp ⟨1, by simp [PolygonDomain.puncture, twoPunctureDomain, he]⟩⟩
  · rintro ⟨hz, h1, h2⟩
    refine ⟨hz, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · exact h1 (by simpa [PolygonDomain.puncture, twoPunctureDomain] using hi.symm)
    · exact h2 (by simpa [PolygonDomain.puncture, twoPunctureDomain] using hi.symm)

/-- **A refinement of a once-punctured domain by one added boundary puncture.** -/
theorem exists_twoPunctureRefinement {d : Domain 0} {ζ : ℂ} (hζ : ζ ∈ discBoundary)
    (hζd : ζ ∈ d.surface) :
    ∃ d' : Domain 1, d'.surface ⊆ d.surface ∧
      (∀ z ∈ d.surface, z ∉ d'.surface → z = ζ) ∧ (∀ z ∈ d.surface, z ≠ ζ → z ∈ d'.surface) := by
  obtain ⟨θ, hθ0, hθ2, hθz⟩ := exists_angle_of_mem_discBoundary hζ
  have hne : θ ≠ d.angle 0 := by
    intro he
    apply hζd.2
    exact ⟨0, by rw [PolygonDomain.puncture, ← he, hθz]⟩
  have hsurf (z : ℂ) : z ∈ d.surface ↔ z ∈ closedDisc ∧ z ≠ d.puncture 0 := by
    constructor
    · rintro ⟨hz, hp⟩
      exact ⟨hz, fun he ↦ hp ⟨0, he.symm⟩⟩
    · rintro ⟨hz, hp⟩
      refine ⟨hz, ?_⟩
      rintro ⟨i, hi⟩
      rw [fin_one_eq_zero' i] at hi
      exact hp hi.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨twoPunctureDomain θ (d.angle 0) hθ0 (d.angle_lt 0) hlt, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_twoPunctureDomain_surface] at hz
      exact (hsurf z).2 ⟨hz.1, hz.2.2⟩
    · intro z hz hz'
      by_contra hzζ
      apply hz'
      rw [mem_twoPunctureDomain_surface]
      exact ⟨((hsurf z).1 hz).1, by rwa [hθz], ((hsurf z).1 hz).2⟩
    · intro z hz hzζ
      rw [mem_twoPunctureDomain_surface]
      exact ⟨((hsurf z).1 hz).1, by rwa [hθz], ((hsurf z).1 hz).2⟩
  · refine ⟨twoPunctureDomain (d.angle 0) θ (d.angle_nonneg 0) hθ2 hgt, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_twoPunctureDomain_surface] at hz
      exact (hsurf z).2 ⟨hz.1, hz.2.1⟩
    · intro z hz hz'
      by_contra hzζ
      apply hz'
      rw [mem_twoPunctureDomain_surface]
      exact ⟨((hsurf z).1 hz).1, ((hsurf z).1 hz).2, by rwa [hθz]⟩
    · intro z hz hzζ
      rw [mem_twoPunctureDomain_surface]
      exact ⟨((hsurf z).1 hz).1, ((hsurf z).1 hz).2, by rwa [hθz]⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The refinement data of a once-punctured cap**: an added puncture deep in the end, a cutoff
`η` and a compact body `Kb`, as used by `capOperator_isFredholm_of_data`. -/
theorem exists_capRefinementData {S : SobolevData} {d : Domain 0}
    (K : Perturbation (form := form) d) (G : EndInverse (K.endChart 0)) (hS : S.Valid d)
    (hGe : ∀ q ∈ endHalfStrip true, G.toFun ((K.endChart 0).toFun q) = q)
    (F : Fin 1 → ℂ → Submodule ℝ V) :
    ∃ (d' : Domain 1) (η : ℂ → ℝ) (Cη : ℝ) (O Kb : Set ℂ),
      DomainRefinement d d' F (refinedPlanes F) ∧ ContDiff ℝ ∞ η ∧
      (∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ Cη) ∧
      (∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η) ∧
      IsOpen O ∧ (∀ z ∈ O, η =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      (∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface) ∧
      IsCompact Kb ∧ Kb ⊆ d.surface ∧ Kb ⊆ O ∧
      ∀ z ∈ d.surface, signedStripTailLength true (G.toFun z) < 3 → z ∈ Kb := by
  classical
  have hout : decide ((0 : Fin (0 + 1)) = 0) = true := rfl
  let q' : ℝ × ℝ := (-10, 0)
  have hq' : q' ∈ endHalfStrip true := ⟨by norm_num [q'], by norm_num [q'], by norm_num [q']⟩
  have hq'0 : q' ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by rw [hout]; exact hq'
  set ζ := (K.endChart 0).toFun q' with hζdef
  have hζs : ζ ∈ d.surface := (K.endChart 0).mapsTo_surface hq'0
  have hζb : ζ ∈ discBoundary := (K.endChart 0).boundary q' hq'0 (Or.inl rfl)
  have hGζ : G.toFun ζ = q' := hGe q' hq'
  let g : ℂ → ℝ := fun z ↦ signedStripTailLength true (G.toFun z)
  have hgc : ContinuousOn g d.surface :=
    (contDiff_signedStripTailLength true).continuous.comp_continuousOn
      (fun z hz ↦ (G.smooth z hz).continuousAt.continuousWithinAt)
  have hgζ : g ζ = 10 := by
    simp only [g, hGζ, signedStripTailLength, q', ite_true]
    norm_num
  have hgcont : ContinuousAt g ζ :=
    (contDiff_signedStripTailLength true).continuous.continuousAt.comp (G.smooth ζ hζs).continuousAt
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hgcont.eventually (lt_mem_nhds (show (5 : ℝ) < g ζ by rw [hgζ]; norm_num)))
  have hζ0 : ζ ≠ d.puncture 0 := fun h ↦ hζs.2 ⟨0, h.symm⟩
  have hdist : 0 < dist ζ (d.puncture 0) := dist_pos.2 hζ0
  set r := min (r₀ / 2) (dist ζ (d.puncture 0) / 2) with hrdef
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hdist)
  have hrr₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hrp : r < dist ζ (d.puncture 0) := (min_le_right _ _).trans_lt (half_lt_self hdist)
  obtain ⟨d', hsub, hdout, hdin⟩ := exists_twoPunctureRefinement hζb hζs
  obtain ⟨K0, hK0, hK0d, hCover⟩ := V2.exists_compact_core_of_stripEnds d K.endChart 4 (by norm_num)
  let Kb := K0 ∩ g ⁻¹' Iic 5
  have hKb : IsCompact Kb := hK0.of_isClosed_subset
    ((hgc.mono hK0d).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Iic) inter_subset_left
  let f : ContDiffBump ζ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let η : ℂ → ℝ := fun z ↦ 1 - f z
  obtain ⟨Cf, hCf⟩ := ((f.contDiff (n := 1)).continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  let Cb := closedBall ζ (r / 2) ∩ closedDisc
  have hCbs : Cb ⊆ d.surface := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz2, ?_⟩
    rintro ⟨i, hi⟩
    rw [fin_one_eq_zero' i] at hi
    have h1 : dist z ζ ≤ r / 2 := hz1
    rw [← hi] at h1
    have := dist_comm ζ (d.puncture 0)
    linarith
  have hCbc : IsCompact Cb := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  obtain ⟨B1, hB1⟩ := hCbc.exists_bound_of_continuousOn (hS.1.continuousOn.mono hCbs)
  obtain ⟨B2, hB2⟩ := hCbc.exists_bound_of_continuousOn (hS.2.1.continuousOn.mono hCbs)
  have hηd (z : ℂ) : fderiv ℝ η z = -fderiv ℝ f z := by
    simp only [η]
    rw [fderiv_const_sub]
  have hfar (z : ℂ) (hz : r / 2 < dist z ζ) : f =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hz]
      with w hw
    exact f.zero_of_le_dist (le_of_lt hw)
  refine ⟨d', η, 1 + |Cf| * (|B1| + |B2|), (closedBall ζ r)ᶜ, Kb,
    refinedPlanes_refinement hsub, contDiff_const.sub f.contDiff, ?_, ?_,
    isClosed_closedBall.isOpen_compl, ?_, ?_, hKb, inter_subset_left.trans hK0d, ?_, ?_⟩
  · intro z hz
    have hη1 : |η z| ≤ 1 := by
      simp only [η]
      rw [abs_le]
      constructor <;> linarith [f.nonneg (x := z), f.le_one (x := z)]
    by_cases hzb : dist z ζ ≤ r / 2
    · have hzC : z ∈ Cb := ⟨hzb, ball_subset_closedBall hz⟩
      have h1 : ‖S.first z‖ ≤ |B1| := (hB1 z hzC).trans (le_abs_self _)
      have h2 : ‖S.second z‖ ≤ |B2| := (hB2 z hzC).trans (le_abs_self _)
      have h3 : ‖fderiv ℝ η z‖ ≤ |Cf| := by
        rw [hηd, norm_neg]; exact (hCf z).trans (le_abs_self _)
      have := mul_le_mul h3 (add_le_add h1 h2) (by positivity) (abs_nonneg _)
      linarith
    · have h0 : fderiv ℝ η z = 0 := by
        rw [hηd, (hfar z (lt_of_not_ge hzb)).fderiv_eq]
        simp
      rw [h0, norm_zero, zero_mul, add_zero]
      linarith [mul_nonneg (abs_nonneg Cf) (add_nonneg (abs_nonneg B1) (abs_nonneg B2))]
  · intro z hz hz'
    rw [hdout z hz hz', notMem_tsupport_iff_eventuallyEq]
    filter_upwards [ball_mem_nhds ζ (show 0 < r / 4 by positivity)] with w hw
    simp only [η, Pi.zero_apply]
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hw), sub_self]
  · intro z hz
    have hz' : r / 2 < dist z ζ := by
      have : r < dist z ζ := lt_of_not_ge fun h ↦ hz (mem_closedBall.2 h)
      linarith
    filter_upwards [hfar z hz'] with w hw
    simp only [η]
    rw [hw, sub_zero]
  · intro z hz hzO
    refine hdin z hz fun he ↦ hzO ?_
    rw [he]
    exact mem_closedBall_self hr.le
  · intro z hz hzc
    have h5 : g z ≤ 5 := hz.2
    exact (not_lt.2 h5) (hball (lt_of_le_of_lt (mem_closedBall.1 hzc) hrr₀))
  · intro z hz hg
    refine ⟨?_, show g z ≤ 5 by linarith⟩
    by_contra hzK
    obtain ⟨i, q, hq, hlen, hqz⟩ := hCover z hz hzK
    have hi := fin_one_eq_zero' i
    subst hi
    simp only [ite_true] at hlen
    rw [hout] at hq
    have hGz : G.toFun z = q := by rw [← hqz]; exact hGe q hq
    have : g z = -q.1 := by simp only [g, hGz, signedStripTailLength, ite_true]
    linarith

end JainFirst.Unconditional.Polygon.Caps
