module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformNative
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableBifurcation
public import JainFirst.LagrangianBoundaryEnergy

/-! Native isolated interior necks feed the actual comparable-scale
bifurcation after strict deeper-cut diagonal selection. The domain
may shrink with the parent width; an original fixed-radius source
neighbourhood is not assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M W Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "L" => Complex.equivRealProdCLM

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "aff" => StableExtraction.planeRescale

/-- A mismatch at an actual isolated interior neck supplies either a
nonconstant genuinely middle-scale sphere or an originary smaller-scale
probe inside that middle lens. A fixed positive fraction of the parent
radius suffices for the true local equation and compact containment. -/
theorem exists_native_interior_neck_attachment_or_intermediate_bifurcation
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p q : M} (hp : p ∈ K) (hq : q ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop, MapsTo L (ball (c n) (μ*ρ n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∫ z, g n z ≤ B)
    {parent child : ℝ → M} (hPK : ∀ t, parent t ∈ K) (hCK : ∀ R, child R ∈ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) :
    p = q ∨ ∃ δ > 0, ∃ σ : ℕ → ℕ, ∃ z : ℕ → ℂ,
      StrictMono σ ∧ Tendsto (fun n ↦ L (z n)) atTop (𝓝 s) ∧
      let d (n : ℕ) := ‖z n-c (σ n)‖
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (σ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (σ n)) atTop (𝓝 0) ∧
      ((∃ δ' > 0, ∃ τ : ℕ → ℕ, ∃ ξ : ℂ, ∃ y : ℕ → ℂ, ∃ r : ℕ → ℝ,
        StrictMono τ ∧ ξ ≠ 0 ∧ (∀ n, y n ≠ 0) ∧ Tendsto y atTop (𝓝 ξ) ∧
        (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, δ' ≤ ∫ w in ball (aff (c (σ (τ n))) (d (τ n)) (y n)) (d (τ n)*r n),
          g (σ (τ n)) w) ∨
      (∃ (τ : ℕ → ℕ) (w : ℂ → R2 × M) (b : HolomorphicSphere (D.complexStructure.freezeSmooth s)),
        StrictMono τ ∧ ContMDiffOn IC IG ∞ w P ∧
        (∀ z ∈ P, b.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ z y,b.val z ≠ b.val y) ∧
        δ ≤ b.area form ∧ b.area form ≤ B ∧
        Tendsto (Prod.snd ∘ w) (𝓝[≠] (0:ℂ)) (𝓝 (b.val (0:ℂ))) ∧
        Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (b.val OnePoint.infty)) ∧
        (∀ z,b.val z ∈ K) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (fixedPhysicalGraph (v (σ (τ n))) ∘ L) ∘ aff (c (σ (τ n))) (d (τ n)))
          (e ∘ w) atTop P ∧
        (∀ Q k,TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k
            (extChartAt IG Q ∘ (fixedPhysicalGraph (v (σ (τ n))) ∘ L) ∘ aff (c (σ (τ n))) (d (τ n))))
          (iteratedFDeriv ℝ k (extChartAt IG Q ∘ w)) atTop (P ∩ w ⁻¹' (extChartAt IG Q).source)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ (d (τ n))^2*g (σ (τ n)) (aff (c (σ (τ n))) (d (τ n)) z))
          (boundaryAreaDensity form (Prod.snd ∘ w) univ) atTop P)) := by
  by_cases hMatch : p = q
  · exact Or.inl hMatch
  right
  have hWide (a : ℝ) (_ha : 0 < a) (b : ℝ) (hb : b ∈ Ioo (0:ℝ) (μ/4)) : ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I 3 (v n) V' ∧ MapsTo (v n) V' K ∧
        MapsTo L T V' ∧ (∀ z ∈ V',LocalContinuationEquation D (v n) z) ∧
        IntegrableOn (localContinuationDensity D (v n) ∘ L) T := by
    filter_upwards [hPhysical] with n hn
    let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
    have hT : MapsTo L T (V n) := by
      intro z hz
      apply hn
      change dist z (c n) < μ*ρ n
      rw [dist_eq_norm]
      have hR := hz.2
      nlinarith [mul_pos (hρ n) (show 0 < μ-4*b by linarith [hb.2])]
    refine ⟨V n,hV n,hVA n,(hv n).of_le (by simp),hvK n,hT,hEq n,?_⟩
    apply (hg n).integrableOn.congr
    exact ae_restrict_of_forall_mem (isCompact_setOf_le_norm_sub_le
      (c n) (ε n*a/4) (4*(ρ n*b))).measurableSet fun z hz ↦ hRead n z (hT hz)
  obtain ⟨δ,hδ,σ,z,hσ,hz,hLift,hd,hd₀,hI,hO,hCharge⟩ :=
    exists_intermediate_original_neck_probe_of_attach_mismatch hω D he hei hA hK hs hp hq
      hc hε hρ hε₀ hρ₀ hRatio (show 0 < μ/4 by positivity) hWide
      hPK hCK hParent hChild hrParent hOut hIn hMatch
  let d (n : ℕ) := ‖z n-c (σ n)‖
  have hMass : ∀ᶠ n in atTop, δ ≤ ∫ y in ball (z n) (d n/4), g (σ n) y := by
    have hRatio' : Tendsto (fun n ↦ (d n/ρ (σ n))*(5/4)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hO.mul_const (5/4)
    filter_upwards [hσ.tendsto_atTop.eventually hPhysical,
      hRatio'.eventually (gt_mem_nhds hμ)] with n hn hr
    have hr' : (5/4)*d n < μ*ρ (σ n) := by
      rw [show d n/ρ (σ n)*(5/4) = ((5/4)*d n)/ρ (σ n) by ring] at hr
      exact (div_lt_iff₀ (hρ (σ n))).1 hr
    have hMap : MapsTo L (ball (z n) (d n/4)) (V (σ n)) := by
      intro y hy
      apply hn
      change dist y (c (σ n)) < μ*ρ (σ n)
      have hT := dist_triangle y (z n) (c (σ n))
      change dist y (z n) < d n/4 at hy
      rw [show dist (z n) (c (σ n)) = d n by simp [d,dist_eq_norm]] at hT
      linarith
    rw [setIntegral_congr_fun measurableSet_ball
      (fun y hy ↦ hRead (σ n) y (hMap hy))]
    exact hCharge n
  have hExhaust (T : Set ℂ) (hT : IsCompact T) (_hTP : T ⊆ P) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c (σ n)) (d n)) T (V (σ n)) := by
    obtain ⟨R,hR⟩ := hT.isBounded.subset_closedBall (0:ℂ)
    let C := max R 1
    have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hRatio' : Tendsto (fun n ↦ (d n/ρ (σ n))*C) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hO.mul_const C
    filter_upwards [hσ.tendsto_atTop.eventually hPhysical,
      hRatio'.eventually (gt_mem_nhds hμ)] with n hn hr x hx
    apply hn
    change dist (aff (c (σ n)) (d n) x) (c (σ n)) < μ*ρ (σ n)
    rw [dist_eq_norm]
    change ‖c (σ n)+d n • x-c (σ n)‖ < μ*ρ (σ n)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
    have hRn : ‖x‖ ≤ C := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left hRn (hd n).le).trans_lt ?_
    rw [show d n/ρ (σ n)*C = (d n*C)/ρ (σ n) by ring] at hr
    exact (div_lt_iff₀ (hρ (σ n))).1 hr
  refine ⟨δ,hδ,σ,z,hσ,hLift,hd,hd₀,hI,hO,?_⟩
  exact exists_native_comparable_sphere_or_smaller_charge hω D hi hiS he hei hA hK
    (v := v ∘ σ) (V := V ∘ σ) (c := c ∘ σ) (x := z) (d := d) (g := g ∘ σ)
    (fun n ↦ hV (σ n)) (fun n ↦ hVA (σ n)) (fun n ↦ hv (σ n))
    (fun n ↦ hvK (σ n)) (fun n ↦ hEq (σ n)) hd (fun n ↦ rfl)
    (hc.comp hσ.tendsto_atTop) hd₀ hExhaust (fun n ↦ hg (σ n)) (fun n ↦ hg₀ (σ n))
    (fun n ↦ hRead (σ n)) (hσ.tendsto_atTop.eventually hB) hδ hMass

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_attachment_or_intermediate_bifurcation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_attachment_or_intermediate_bifurcation
