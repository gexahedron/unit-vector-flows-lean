module

public import JainFirst.Native.StripAnalysis.StripContinuousPlaneFrame
public import JainFirst.Native.StripAnalysis.StripSmoothPlaneFrame
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
public import Mathlib.Topology.UnitInterval

/-!
# Smooth moving-plane frames with exact projected end bases

Trivialize the continuous compactified range bundle, and choose the end bases by reading
that trivialization at its endpoints. Near each endpoint the interpolated frame is induced
by projection of that fixed basis. Relative smoothing preserves these exact formulas.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The compactified negative or positive endpoint. -/
def stripAxisEndpoint (b : Bool) : I := if b then 1 else 0

/-- The real longitudinal filter at the indicated endpoint. -/
def stripAxisTail (b : Bool) : Filter ℝ := if b then atTop else atBot

/-- Smooth moving-plane frames can be chosen to equal the projections of two fixed
end bases for all sufficiently large positive and negative longitudinal coordinates. -/
theorem exists_contDiff_projection_frame_projected_ends
    (p : I → V →L[ℝ] V) (hp : Continuous p) (hi : ∀ t, IsIdempotentElem (p t))
    (n : ℕ) (hn : ∀ t, Module.finrank ℝ (p t).range = n)
    (r : ℝ → I) (hr : ContDiff ℝ ∞ (fun s ↦ (r s : ℝ)))
    (hrEnd : ∀ b, Tendsto r (stripAxisTail b) (𝓝 (stripAxisEndpoint b)))
    (hP : ContDiff ℝ ∞ (p ∘ r)) :
    let F := EuclideanSpace ℝ (Fin n)
    ∃ (A : ℝ → F →L[ℝ] V) (B : Bool → F →L[ℝ] V),
      ContDiff ℝ ∞ A ∧ (∀ s, Injective (A s)) ∧ (∀ s, (A s).range = (p (r s)).range) ∧
      (∀ b, Injective (B b) ∧ (B b).range = (p (stripAxisEndpoint b)).range) ∧
      ∀ b, ∀ᶠ s in stripAxisTail b, A s = p (r s) ∘L B b := by
  classical
  let := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨a, ha, hai, har⟩ := exists_continuous_projection_frame p hp hi n hn
  let F := EuclideanSpace ℝ (Fin n)
  let G := fun x : (V →L[ℝ] V) × (F →L[ℝ] V) ↦
    ContinuousLinearMap.adjoint (x.1 ∘L x.2) ∘L (x.1 ∘L x.2)
  let Ω := {x | IsUnit (G x)}
  have hG : Continuous G :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (continuous_fst.clm_comp continuous_snd)).clm_comp (continuous_fst.clm_comp continuous_snd)
  have hΩ : IsOpen Ω := Units.isOpen.preimage hG
  have hPA (t : I) : p t ∘L a t = a t := by
    ext v
    have h : a t v ∈ (p t).range := har t ▸ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h
    change p t (a t v) = a t v
    change p t w = a t v at hw
    rw [← hw]
    exact DFunLike.congr_fun (hi t).eq w
  have hBase : range (fun t ↦ (p t, a t)) ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    change IsUnit (ContinuousLinearMap.adjoint (p t ∘L a t) ∘L (p t ∘L a t))
    rw [hPA]
    exact (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (a t)).mpr (hai t)
  obtain ⟨ε, hε, hεΩ⟩ :=
    (isCompact_range (hp.prodMk ha)).exists_thickening_subset_open hΩ hBase
  obtain ⟨ε₀, hε₀, ha₀⟩ :=
    Metric.continuousAt_iff.mp (ha.continuousAt (x := (0 : I))) (ε / 3) (by positivity)
  obtain ⟨ε₁, hε₁, ha₁⟩ :=
    Metric.continuousAt_iff.mp (ha.continuousAt (x := (1 : I))) (ε / 3) (by positivity)
  let e := min (1 / 4 : ℝ) (min ε₀ ε₁)
  have he : 0 < e := lt_min (by norm_num) (lt_min hε₀ hε₁)
  have he₀ : e ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : e ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have he₄ : e ≤ 1 / 4 := min_le_left _ _
  let χ (t : ℝ) := TauCeti.Floer.pregluingCutoff (4 * t / e - 3)
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop)
  have hχ₀ (t : ℝ) (ht : e ≤ t) : χ t = 0 := by
    apply TauCeti.Floer.pregluingCutoff_of_one_le
    have h : 4 ≤ 4 * t / e := (le_div_iff₀ he).mpr (by linarith)
    linarith
  have hχ₁ (t : ℝ) (ht : t ≤ e / 2) : χ t = 1 := by
    apply TauCeti.Floer.pregluingCutoff_of_le_neg_one
    have h : 4 * t / e ≤ 2 := (div_le_iff₀ he).mpr (by linarith)
    linarith
  let ā (t : I) : F →L[ℝ] V :=
    a t + χ (t : ℝ) • (a 0 - a t) + χ (1 - (t : ℝ)) • (a 1 - a t)
  have haBar : Continuous ā := by
    refine (ha.add ((hχ.continuous.comp continuous_subtype_val).smul
      (continuous_const.sub ha))).add ?_
    exact (hχ.continuous.comp (continuous_const.sub continuous_subtype_val)).smul
      (continuous_const.sub ha)
  have hcoef (t : ℝ) : |χ t| ≤ 1 := by
    rw [abs_of_nonneg (TauCeti.Floer.pregluingCutoff_nonneg _)]
    exact TauCeti.Floer.pregluingCutoff_le_one _
  have hclose (t : I) : ‖ā t - a t‖ < ε := by
    have h₀ : ‖χ (t : ℝ) • (a 0 - a t)‖ < ε / 3 := by
      by_cases ht : (t : ℝ) < e
      · have hd : dist t (0 : I) < ε₀ := by
          change |(t : ℝ) - 0| < ε₀
          rw [sub_zero, abs_of_nonneg t.property.1]
          exact ht.trans_le he₀
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hcoef _)).trans_lt ?_
        simpa only [← dist_eq_norm, dist_comm] using ha₀ hd
      · rw [hχ₀ _ (le_of_not_gt ht), zero_smul, norm_zero]
        positivity
    have h₁ : ‖χ (1 - (t : ℝ)) • (a 1 - a t)‖ < ε / 3 := by
      by_cases ht : 1 - (t : ℝ) < e
      · have hd : dist t (1 : I) < ε₁ := by
          change |(t : ℝ) - 1| < ε₁
          rw [abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub]
          exact ht.trans_le he₁
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hcoef _)).trans_lt ?_
        simpa only [← dist_eq_norm, dist_comm] using ha₁ hd
      · rw [hχ₀ _ (le_of_not_gt ht), zero_smul, norm_zero]
        positivity
    change ‖a t + χ (t : ℝ) • (a 0 - a t) + χ (1 - (t : ℝ)) • (a 1 - a t) - a t‖ < ε
    rw [show a t + χ (t : ℝ) • (a 0 - a t) + χ (1 - (t : ℝ)) • (a 1 - a t) - a t =
      χ (t : ℝ) • (a 0 - a t) + χ (1 - (t : ℝ)) • (a 1 - a t) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let A₀ (t : I) := p t ∘L ā t
  have hA₀i (t : I) : Injective (A₀ t) := by
    have hG : (p t, ā t) ∈ Ω := hεΩ (mem_thickening_iff.2
      ⟨(p t, a t), mem_range_self t, by simpa [Prod.dist_eq, dist_eq_norm] using hclose t⟩)
    exact (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (A₀ t)).mp hG
  have haBar₀ (t : I) (ht : (t : ℝ) ≤ e / 2) : ā t = a 0 := by
    simp [ā, hχ₁ _ ht, hχ₀ _ (by linarith : e ≤ 1 - (t : ℝ))]
  have haBar₁ (t : I) (ht : 1 - (t : ℝ) ≤ e / 2) : ā t = a 1 := by
    simp [ā, hχ₁ _ ht, hχ₀ _ (by linarith : e ≤ (t : ℝ))]
  let A₁ := A₀ ∘ r
  let P := p ∘ r
  let S₀ : Set ℝ := {s | (r s : ℝ) ≤ e / 4}
  let S₁ : Set ℝ := {s | 1 - (r s : ℝ) ≤ e / 4}
  let U₀ : Set ℝ := {s | (r s : ℝ) < e / 2}
  let U₁ : Set ℝ := {s | 1 - (r s : ℝ) < e / 2}
  have hSc : IsClosed (S₀ ∪ S₁) := (isClosed_le hr.continuous continuous_const).union
    (isClosed_le (continuous_const.sub hr.continuous) continuous_const)
  have hU₀ : IsOpen U₀ := isOpen_lt hr.continuous continuous_const
  have hU₁ : IsOpen U₁ := isOpen_lt (continuous_const.sub hr.continuous) continuous_const
  have heHalf : e / 4 < e / 2 := by linarith only [he]
  have hSU : S₀ ∪ S₁ ⊆ U₀ ∪ U₁ := union_subset_union
    (fun _ h ↦ lt_of_le_of_lt h heHalf) (fun _ h ↦ lt_of_le_of_lt h heHalf)
  have hA₁s₀ : ContDiffOn ℝ ∞ A₁ U₀ :=
    (hP.clm_comp (contDiff_const (c := a 0))).contDiffOn.congr
      (fun s hs ↦ by change p (r s) ∘L ā (r s) = _; rw [haBar₀ (r s) (le_of_lt hs)]; rfl)
  have hA₁s₁ : ContDiffOn ℝ ∞ A₁ U₁ :=
    (hP.clm_comp (contDiff_const (c := a 1))).contDiffOn.congr
      (fun s hs ↦ by change p (r s) ∘L ā (r s) = _; rw [haBar₁ (r s) (le_of_lt hs)]; rfl)
  have hA₁s : ContDiffOn ℝ ∞ A₁ (U₀ ∪ U₁) := hA₁s₀.union_of_isOpen hA₁s₁ hU₀ hU₁
  have hPA₀ (t : I) : p t ∘L A₀ t = A₀ t := by
    rw [show A₀ t = p t ∘L ā t from rfl, ← ContinuousLinearMap.comp_assoc]
    exact congrArg (fun M : V →L[ℝ] V ↦ M ∘L ā t) (hi t).eq
  let K := range (fun t ↦ (p t, A₀ t))
  have hK : IsCompact K := isCompact_range (hp.prodMk (hp.clm_comp haBar))
  obtain ⟨A, hA, hAi, hAr, hEq⟩ := exists_contDiff_projection_frame_eqOn P hP A₁
    ((hp.clm_comp haBar).comp (hr.continuous.subtype_mk _))
    (fun s ↦ hPA₀ (r s)) (fun s ↦ by simpa [P, F] using hn (r s)) hK
    (by rintro _ ⟨s, rfl⟩; exact mem_range_self (r s))
    (by rintro _ ⟨t, rfl⟩; rw [hPA₀]; exact hA₀i t)
    hSc ((hU₀.union hU₁).mem_nhdsSet.mpr hSU) hA₁s
  let B (b : Bool) := a (stripAxisEndpoint b)
  refine ⟨A, B, hA, hAi, hAr, fun b ↦ ⟨hai _, har _⟩, ?_⟩
  intro b
  have hr' := continuous_subtype_val.continuousAt.tendsto.comp (hrEnd b)
  cases b
  · have h := hr'.eventually (Iio_mem_nhds (show (0 : ℝ) < e / 4 by positivity))
    filter_upwards [h] with s hs
    have hs' : s ∈ S₀ := le_of_lt hs
    change A s = p (r s) ∘L a 0
    rw [hEq (Or.inl hs')]
    change p (r s) ∘L ā (r s) = _
    rw [haBar₀ (r s) (by change (r s : ℝ) ≤ e / 4 at hs'; linarith)]
  · have h := hr'.eventually (Ioi_mem_nhds (show 1 - e / 4 < (1 : ℝ) by linarith))
    filter_upwards [h] with s hs
    have hs' : s ∈ S₁ := by
      change 1 - e / 4 < (r s : ℝ) at hs
      change 1 - (r s : ℝ) ≤ e / 4
      linarith only [hs]
    change A s = p (r s) ∘L a 1
    rw [hEq (Or.inr hs')]
    change p (r s) ∘L ā (r s) = _
    rw [haBar₁ (r s) (by change 1 - (r s : ℝ) ≤ e / 4 at hs'; linarith)]

end JainFirst.Native.StripAnalysis

