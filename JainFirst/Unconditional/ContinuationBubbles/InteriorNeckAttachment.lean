module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentLimit

/-! Exact affine inner and outer cuts of an isolated interior neck.
The estimates and limits concern one and the same original map sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- If a genuine annular neck stays in one compact part of an actual
Darboux chart with energy below its justified threshold, the original
outer and inner normalized ray limits have exactly the same attaching
value. The hypothesis is quantitative chart confinement plus small
symplectic area, not a presupposed neck diameter or any rate of energy
vanishing compared to its increasing modulus. -/
theorem interior_neck_attachment_of_darboux_confinement
    (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V)
    (hg : ∀ v w, ω₀ v (J₀ w) = inner ℝ v w)
    (hDarboux : ∀ y ∈ ψ.target, ∀ v w, boundaryChartForm form ψ y ![v,w] = ω₀ v w)
    {K : Set V} (hK : IsCompact K) (hKW : K ⊆ ψ.target) :
    ∃ δ > 0, ∀ {u : ℕ → ℂ → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
      (_hε : ∀ n, 0 < ε n) (_hρ : ∀ n, 0 < ρ n)
      (_hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0)) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
      (_hAnn : ∀ᶠ n in atTop, ∃ Ω : Set ℂ, IsOpen Ω ∧ ContMDiffOn IC I 3 (u n) Ω ∧
        MapsTo (u n) Ω ψ.source ∧ interiorNeckAnnulus (c n) (ε n*a) (ρ n*b) ⊆ Ω ∧
        MapsTo (ψ ∘ u n) (interiorNeckAnnulus (c n) (ε n*a) (ρ n*b)) K ∧
        (∀ z ∈ Ω, mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ))) ∧
        (∫ z in interiorNeckAnnulus (c n) (ε n*a) (ρ n*b), boundaryAreaDensity form (u n) univ z) < δ)
      {parent child : ℝ → M} {p q : M}
      (_hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (_hChild : Tendsto child atTop (𝓝 q))
      (_hOut : ∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ u n (c n + (ρ n*t : ℝ))) atTop (𝓝 (parent t)))
      (_hIn : ∀ R ≥ 2*a, Tendsto (fun n ↦ u n (c n + (ε n*R : ℝ))) atTop (𝓝 (child R))),
      p = q := by
  obtain ⟨δ,hδ,C,hC,γ,hγ,hOsc⟩ := exists_interior_darboux_neck_estimate hJ ψ ω₀ J₀ hg hDarboux hK hKW
  refine ⟨δ,hδ,?_⟩
  intro u c ε ρ hε hρ hRatio a b ha hb hAnn parent child p q hParent hChild hOut hIn
  let x (t : ℝ) (n : ℕ) := c n + (ρ n*t : ℝ)
  let y (R : ℝ) (n : ℕ) := c n + (ε n*R : ℝ)
  have hCuts (R : ℝ) (hR : 2*a ≤ R) (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
      ∀ᶠ n in atTop, x t n ∈ interiorNeckAnnulus (c n) (ε n*R) (ρ n*t) ∧
        y R n ∈ interiorNeckAnnulus (c n) (ε n*R) (ρ n*t) := by
    have hR₀ : 0 ≤ R := by linarith
    have hT : Tendsto (fun n ↦ (ε n / ρ n)*R) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hRatio.mul_const R
    filter_upwards [hT.eventually (gt_mem_nhds ht.1)] with n hn
    have hOrder : ε n*R ≤ ρ n*t := by
      have heq : (ε n*R) / ρ n = (ε n / ρ n)*R := by ring
      rw [← heq] at hn
      simpa only [mul_comm t (ρ n)] using ((div_lt_iff₀ (hρ n)).1 hn).le
    have hx : ‖x t n - c n‖ = ρ n*t := by
      simp only [x,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hρ n).le ht.1.le)]
    have hy : ‖y R n - c n‖ = ε n*R := by
      simp only [y,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hε n).le hR₀)]
    constructor
    · exact ⟨hx ▸ hOrder,hx ▸ le_rfl⟩
    · exact ⟨hy ▸ le_rfl,hy ▸ hOrder⟩
  let K₀ := ψ.symm '' K
  have hK₀ : IsCompact K₀ := hK.image_of_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono hKW)
  have hK₀source : K₀ ⊆ ψ.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact ψ.map_target (hKW hz)
  have hCarrier (R : ℝ) (hR : 2*a ≤ R) (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
      ∀ᶠ n in atTop, u n (x t n) ∈ K₀ ∧ u n (y R n) ∈ K₀ := by
    filter_upwards [hCuts R hR t ht,hAnn] with n hn hn'
    obtain ⟨Ω,_,_,huψ,hSub,hKmap,_,_⟩ := hn'
    have hLift (z : ℂ) (hz : z ∈ interiorNeckAnnulus (c n) (ε n*R) (ρ n*t)) : u n z ∈ K₀ := by
      have hz' : z ∈ interiorNeckAnnulus (c n) (ε n*a) (ρ n*b) :=
        ⟨(mul_le_mul_of_nonneg_left (by linarith) (hε n).le).trans hz.1,
          hz.2.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (hρ n).le)⟩
      exact ⟨ψ (u n z),hKmap hz',ψ.left_inv (huψ (hSub hz'))⟩
    exact ⟨hLift _ hn.1,hLift _ hn.2⟩
  have hParentK (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) : parent t ∈ K₀ :=
    hK₀.isClosed.mem_of_tendsto (hOut t ht) ((hCarrier (2*a) le_rfl t ht).mono fun _ hn ↦ hn.1)
  have hChildK (R : ℝ) (hR : 2*a ≤ R) : child R ∈ K₀ :=
    hK₀.isClosed.mem_of_tendsto (hIn R hR)
      ((hCarrier R hR (b/3) ⟨by positivity,by linarith⟩).mono fun _ hn ↦ hn.2)
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (2*b/3) :=
    Ioo_mem_nhdsGT (by positivity : 0 < 2*b/3)
  have hp : p ∈ K₀ := hK₀.isClosed.mem_of_tendsto hParent
    (hNear.mono hParentK)
  have hq : q ∈ K₀ := hK₀.isClosed.mem_of_tendsto hChild
    ((eventually_ge_atTop (2*a)).mono hChildK)
  have hψ (m : M) (hm : m ∈ K₀) : ContinuousAt ψ m :=
    ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds (hK₀source hm))
  have hPQ : ψ p = ψ q := by
    apply interior_attachment_of_power_decay_neck (a := a) (C := C * √δ) hb hγ
      ((hψ p hp).tendsto.comp hParent) ((hψ q hq).tendsto.comp hChild)
      (out := fun t n ↦ ψ (u n (x t n))) (inn := fun R n ↦ ψ (u n (y R n)))
      (fun t ht ↦ (hψ _ (hParentK t ht)).tendsto.comp (hOut t ht))
      (fun R hR ↦ (hψ _ (hChildK R hR)).tendsto.comp (hIn R hR))
    intro R hR t ht
    filter_upwards [hCuts R hR t ht,hAnn] with n hn hn'
    obtain ⟨Ω,hΩ,hu,hMap,hSub,hCarrier,hEq,hArea⟩ := hn'
    have hInner : 2 * (ε n*a) ≤ ε n*R := by nlinarith [mul_le_mul_of_nonneg_left hR (hε n).le]
    have hOuter : 3 * (ρ n*t) ≤ 2 * (ρ n*b) := by
      nlinarith [mul_le_mul_of_nonneg_left ht.2.le (hρ n).le]
    have h := hOsc hΩ hu hMap (mul_pos (hε n) ha) hSub hCarrier hEq hArea
      hInner hOuter (x t n) hn.1 (y R n) hn.2
    rw [show 2 * (ε n*a) / (ε n*R) = 2*a/R by field_simp [(hε n).ne'],
      show 3 * (ρ n*t) / (2 * (ρ n*b)) = 3*t/(2*b) by field_simp [(hρ n).ne']] at h
    have hPos : 0 < R := by linarith
    have ht0 : 0 ≤ t := ht.1.le
    exact (show dist (ψ (u n (x t n))) (ψ (u n (y R n))) ≤ _ by rwa [dist_eq_norm]).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hArea.le) hC.le)
        (add_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hPos.le) _)
          (Real.rpow_nonneg (div_nonneg (by positivity : 0 ≤ 3*t) (by positivity)) _)))
  exact ψ.injOn (hK₀source hp) (hK₀source hq) hPQ

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_attachment_of_darboux_confinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_attachment_of_darboux_confinement
