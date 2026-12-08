module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualSubsequence
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
public import JainFirst.Floer.ContinuationCore

/-! Uniform threshold version of the original isolated interior neck
alternative. Both cut radii may later vary in a diagonal selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- There is a single positive original energy charge independent of
the two trimmed cut radii. At any fixed cuts, an isolated interior
continuation neck either connects the same physical attaching value
or produces one strict subsequence of original balls with that charge. The annulus and each ball keep their literal physical
coordinates; the charge does not include auxiliary horizontal area. -/
theorem exists_native_interior_attachment_or_uniform_charged_probe
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p : M} (hp : p ∈ K) :
    ∃ η > 0, ∃ δ > 0, ∀ {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
      (_hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
      (_hε : ∀ n, 0 < ε n) (_hρ : ∀ n, 0 < ρ n)
      (_hε₀ : Tendsto ε atTop (𝓝 0)) (_hρ₀ : Tendsto ρ atTop (𝓝 0))
      (_hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
      {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
      (_hWide : ∀ᶠ n in atTop,
        let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
        ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I 3 (v n) V ∧ MapsTo (v n) V K ∧
          MapsTo L T V ∧ (∀ z ∈ V, LocalContinuationEquation D (v n) z) ∧
          IntegrableOn (localContinuationDensity D (v n) ∘ L) T)
      (_hAnchor : ∀ᶠ n in atTop, ∀ r ∈ ({b,2*b} : Set ℝ),
        dist (e (L (c n + (ρ n*r : ℝ)),v n (L (c n + (ρ n*r : ℝ))))) (e (s,p)) < η)
      {parent child : ℝ → M} {q : M} (_hq : q ∈ K)
      (_hPK : ∀ t, parent t ∈ K) (_hCK : ∀ R, child R ∈ K)
      (_hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (_hChild : Tendsto child atTop (𝓝 q))
      (_hOut : ∀ t ∈ Ioo 0 (2*b/3),
        Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
      (_hIn : ∀ R ≥ 2*a, Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))),
      p = q ∨ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : ℕ → ℂ,
        ∀ n, z n ∈ interiorNeckAnnulus (c (σ n)) (ε (σ n)*a/2) (2*(ρ (σ n)*b)) ∧
          δ ≤ ∫ w in ball (z n) (‖z n-c (σ n)‖/4), localContinuationDensity D (v (σ n)) (L w) := by
  obtain ⟨η₁,hη₁,θ,hθ,hAttach⟩ := exists_native_interior_neck_attachment hω D he hei.contMDiff hA hK hs hp
  obtain ⟨η₂,hη₂,δ,hδ,hRes⟩ := exists_native_interior_neck_residual_small_or_charged
    hω D he hei hA hK hs hp hθ
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,δ/2,half_pos hδ,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio a b ha hb hWide hAnchor parent child q hq hPK hCK
    hParent hChild hOut hIn
  let S (n : ℕ) := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
  let T (n : ℕ) := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
  let f (n : ℕ) := localContinuationDensity D (v n) ∘ L
  let P (n : ℕ) := volume.real (S n) + (∫ z in S n, f n z) < θ
  have hST (n : ℕ) : S n ⊆ T n := by
    intro z hz
    change ε n*a/2 ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ 2*(ρ n*b) at hz
    change ε n*a/4 ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ 4*(ρ n*b)
    constructor <;> linarith [hz.1,hz.2,mul_pos (hε n) ha,mul_pos (hρ n) hb]
  have hSgeom : ∀ᶠ n in atTop, ε n * a / 2 ≤ 2*(ρ n*b) := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
    rw [show (ε n/ρ n)*(a/2) = (ε n*a/2)/ρ n by ring] at hn
    linarith [((div_lt_iff₀ (hρ n)).1 hn)]
  have hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ S n, δ ≤ volume.real (ball z (‖z-c n‖/4)) +
        (∫ w in ball z (‖z-c n‖/4), f n w) := by
    filter_upwards [hWide,hSgeom,hAnchor] with n hn hgeom hanch
    obtain ⟨V,hV,hVA,hVv,hVK,hVT,hVeq,hInt⟩ := hn
    have hT' : interiorNeckAnnulus (c n) ((ε n*a/2)/2) (2*(2*(ρ n*b))) = T n := by
      change _ = interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
      rw [show (ε n*a/2)/2 = ε n*a/4 by ring,show 2*(2*(ρ n*b)) = 4*(ρ n*b) by ring]
    have hA' : dist (e (L (c n + (2*(ρ n*b) : ℝ)),v n (L (c n + (2*(ρ n*b) : ℝ))))) (e (s,p)) < η₂ := by
      have h := (hanch (2*b) (by simp)).trans_le (min_le_right _ _)
      rw [show ρ n*(2*b) = 2*(ρ n*b) by ring] at h
      exact h
    change MapsTo L (T n) V at hVT
    change IntegrableOn (f n) (T n) at hInt
    rw [← hT'] at hVT hInt
    exact hRes hV hVA hVv hVK hVeq (div_pos (mul_pos (hε n) ha) (by norm_num)) hgeom hVT hInt hA'
  by_cases hEventually : ∀ᶠ n in atTop, P n
  · left
    refine hAttach hc hε hρ hε₀ hρ₀ hRatio ha hb ?_ ?_ hq hPK hCK hParent hChild hOut hIn
    · filter_upwards [hWide,hEventually] with n hn hn'
      obtain ⟨V,hV,hVA,hVu,hVK,hVT,hVeq,hInt⟩ := hn
      exact ⟨V,hV,hVA,hVu,hVK,fun _ hz ↦ hVT (hST n hz),hVeq,hInt.mono_set (hST n),hn'⟩
    · exact hAnchor.mono fun n hn ↦ (hn b (by simp)).trans_le (min_le_left _ _)
  · right
    have hb₀ : Tendsto (fun n ↦ 2*(ρ n*b)) atTop (𝓝 0) :=
      by simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
    obtain ⟨σ,hσ,z,hz⟩ := exists_native_interior_neck_charge_subsequence hb₀ hδ hAlt hEventually
    exact ⟨σ,hσ,z,hz⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_attachment_or_uniform_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_attachment_or_uniform_charged_probe
