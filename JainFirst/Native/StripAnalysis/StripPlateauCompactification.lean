module

public import JainFirst.Native.StripAnalysis.StripGaugeCompactification
public import JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# Compactifying plateau frames and their determinant loops

An axial frame with constant tails extends to the native compactified interval.
For a circle loop with constant tails, its degree on a finite window containing
both transitions equals the degree on the whole compactification.
-/

public noncomputable section

open Filter Function Set
open scoped Topology unitInterval

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A continuous axial field with two literal constant tails extends with its
specified end values to the native compactified interval. -/
theorem exists_stripPlateauCompactification {X : Type} [MetricSpace X]
    (f : ℝ → X) (hf : Continuous f) (x₀ x₁ : X) (R : ℝ)
    (h₀ : ∀ s ≤ -R, f s = x₀) (h₁ : ∀ s ≥ R, f s = x₁) :
    ∃ F : C(ChordInterval, X),
      (∀ s : ℝ, F (stripParameter s) = f s) ∧ F chordStart = x₀ ∧ F chordFinish = x₁ := by
  have hbot : TendstoUniformlyOn (fun s (_ : ℝ) ↦ f s) (fun _ ↦ x₀) atBot
      (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_le_atBot (-R)] with s hs t _
    simpa only [h₀ s hs, dist_self] using hε
  have htop : TendstoUniformlyOn (fun s (_ : ℝ) ↦ f s) (fun _ ↦ x₁) atTop
      (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop R] with s hs t _
    simpa only [h₁ s hs, dist_self] using hε
  obtain ⟨F, hF, hF₀, hF₁⟩ :=
    exists_continuous_stripCompactification (hf.comp continuous_fst).continuousOn hbot htop
  let e : C(ChordInterval, EReal) := ⟨stripEndHomeomorph.symm, stripEndHomeomorph.symm.continuous⟩
  have he (s : ℝ) : e (stripParameter s) = (s : EReal) :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have he₀ : e chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have he₁ : e chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  refine ⟨F.comp ⟨fun t ↦ (e t, 0), e.continuous.prodMk continuous_const⟩, ?_, ?_, ?_⟩
  · intro s
    change F (e (stripParameter s), 0) = _
    rw [he, hF]
    rfl
  · change F (e chordStart, 0) = x₀
    rw [he₀, hF₀]
  · change F (e chordFinish, 0) = x₁
    rw [he₁, hF₁]

private theorem lift_constant_left_tail (θ : C(I, ℝ)) (f : ℝ → Circle) (R : ℝ)
    (hθ : ∀ s, Circle.exp (θ (stripParameter s)) = f s)
    (h₀ : ∀ s ≤ -R, f s = 1) : θ (stripParameter (-R)) = θ 0 := by
  let g (s : ℝ) := θ (stripParameter (min s (-R)))
  have hg : Continuous g := θ.continuous.comp
    (JainFirst.Native.Slice.Block.continuous_stripParameter.comp (continuous_id.min continuous_const))
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq hg
    (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦ by
      rw [show g s = θ (stripParameter (min s (-R))) from rfl, hθ,
        h₀ _ (min_le_right _ _), Circle.exp_zero])
  have hmin : (fun s : ℝ ↦ min s (-R)) =ᶠ[atBot] id :=
    (eventually_le_atBot (-R)).mono fun s hs ↦ min_eq_left hs
  have hlim : Tendsto g atBot (𝓝 (θ 0)) := by
    have h := θ.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
    exact h.congr' (hmin.mono fun s hs ↦ by simp only [g, hs, id_eq, Function.comp_apply])
  have hconst : Tendsto g atBot (𝓝 c) := by
    have heq : g = fun _ ↦ c := funext fun s ↦ (hc s).trans (zero_add c)
    rw [heq]
    exact tendsto_const_nhds
  have hc₀ : c = θ 0 := tendsto_nhds_unique hconst hlim
  simpa only [g, min_self, zero_add, hc₀] using hc (-R)

private theorem lift_constant_right_tail (θ : C(I, ℝ)) (f : ℝ → Circle) (R : ℝ)
    (hθ : ∀ s, Circle.exp (θ (stripParameter s)) = f s)
    (h₁ : ∀ s ≥ R, f s = 1) : θ (stripParameter R) = θ 1 := by
  let g (s : ℝ) := θ (stripParameter (max s R))
  have hg : Continuous g := θ.continuous.comp
    (JainFirst.Native.Slice.Block.continuous_stripParameter.comp (continuous_id.max continuous_const))
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq hg
    (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦ by
      rw [show g s = θ (stripParameter (max s R)) from rfl, hθ,
        h₁ _ (le_max_right _ _), Circle.exp_zero])
  have hmax : (fun s : ℝ ↦ max s R) =ᶠ[atTop] id :=
    (eventually_ge_atTop R).mono fun s hs ↦ max_eq_left hs
  have hlim : Tendsto g atTop (𝓝 (θ 1)) := by
    have h := θ.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
    exact h.congr' (hmax.mono fun s hs ↦ by simp only [g, hs, id_eq, Function.comp_apply])
  have hconst : Tendsto g atTop (𝓝 c) := by
    have heq : g = fun _ ↦ c := funext fun s ↦ (hc s).trans (zero_add c)
    rw [heq]
    exact tendsto_const_nhds
  have hc₁ : c = θ 1 := tendsto_nhds_unique hconst hlim
  simpa only [g, max_self, zero_add, hc₁] using hc R

/-- Truncating a loop to any finite window outside which it is constant does
not change its integer degree. The parametrizations are the literal native
strip parameter and the literal affine index window. -/
theorem degree_stripPlateauWindow_eq_compactification
    (Γ γ : Path (1 : Circle) 1) (f : ℝ → Circle) (R : ℝ)
    (hΓ : ∀ s, Γ (stripParameter s) = f s)
    (hγ : ∀ t, γ t = f (stripFrameTime R t))
    (h₀ : ∀ s ≤ -R, f s = 1) (h₁ : ∀ s ≥ R, f s = 1) :
    Circle.degree γ = Circle.degree Γ := by
  obtain ⟨θ, hθ⟩ := Circle.exists_lift Γ
  have hθf (s : ℝ) : Circle.exp (θ (stripParameter s)) = f s := (hθ _).trans (hΓ s)
  have hLeft := lift_constant_left_tail θ f R hθf h₀
  have hRight := lift_constant_right_tail θ f R hθf h₁
  apply Circle.degree_eq_of_sub_eq γ
    (θ.continuous.comp (JainFirst.Native.Slice.Block.continuous_stripParameter.comp
      (continuous_stripFrameTime R)))
    (fun t ↦ (hθf (stripFrameTime R t)).trans (hγ t).symm)
  simp only [Function.comp_apply]
  rw [stripFrameTime_one, stripFrameTime_zero, hRight, hLeft]
  exact Circle.sub_eq_degree_mul Γ θ.continuous hθ

end JainFirst.Native.StripAnalysis
