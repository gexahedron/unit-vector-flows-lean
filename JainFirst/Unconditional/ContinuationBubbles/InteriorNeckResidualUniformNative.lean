module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformAttachment
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformDiagonal
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableBifurcation

/-! A true mismatch of the two attaching values on an isolated physical
interior neck yields one strict intermediate-width native probe. In
particular its comparable width is small relative to the parent and
large relative to the child. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "L" => Complex.equivRealProdCLM

/-- In the exact original interior continuation equation, a mismatched
parent and child yield one strictly intermediate rescaling width with a
positive uniform charge in the same native density. The centers satisfy
the actual affine-ray and source-lift identities, with no free
replacement of the original local maps. -/
theorem exists_intermediate_original_neck_probe_of_attach_mismatch
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p q : M} (hp : p ∈ K) (hq : q ∈ K)
    {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
    {rWide : ℝ} (hrWide : 0 < rWide)
    (hWide : ∀ a > 0, ∀ b ∈ Ioo 0 rWide, ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
      ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I 3 (v n) V ∧ MapsTo (v n) V K ∧
        MapsTo L T V ∧ (∀ z ∈ V, LocalContinuationEquation D (v n) z) ∧
        IntegrableOn (localContinuationDensity D (v n) ∘ L) T)
    {parent child : ℝ → M} (hPK : ∀ t, parent t ∈ K) (hCK : ∀ R, child R ∈ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R)))
    (hMismatch : p ≠ q) :
    ∃ δ > 0, ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧
      Tendsto z atTop (𝓝 (Complex.equivRealProdCLM.symm s)) ∧
      Tendsto (fun n ↦ L (z n)) atTop (𝓝 s) ∧
      let d (n : ℕ) := ‖z n-c (σ n)‖
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (σ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (σ n)) atTop (𝓝 0) ∧
      ∀ n, δ ≤ ∫ w in ball (z n) (d n/4), localContinuationDensity D (v (σ n)) (L w) := by
  obtain ⟨η,hη,δ,hδ,hFixed⟩ :=
    exists_native_interior_attachment_or_uniform_charged_probe hω D he hei hA hK hs hp
  have heNear : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (e (s,parent t)) (e (s,p)) < η/2 := by
    have h := (he.continuous.tendsto (s,p)).comp (tendsto_const_nhds.prodMk_nhds hParent)
    exact h.eventually (ball_mem_nhds _ (half_pos hη))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhdsWithin_iff.1 heNear
  let m := min r (min rParent rWide)
  have hm : 0 < m := lt_min hr (lt_min hrParent hrWide)
  let b₀ := m/2
  have hb₀ : 0 < b₀ := half_pos hm
  have hbr : b₀ < r := (half_lt_self hm).trans_le (min_le_left _ _)
  have hbp : b₀ < rParent := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbw : b₀ < rWide := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hAnc (t : ℝ) (ht : 0 < t) (htb : t ≤ b₀) : ∀ᶠ n in atTop,
      dist (e (L (c n + (ρ n*t : ℝ)),v n (L (c n + (ρ n*t : ℝ))))) (e (s,p)) < η := by
    have htR : t ∈ ball (0 : ℝ) r ∩ Ioi 0 :=
      ⟨by simp [abs_of_pos ht,htb.trans_lt hbr],ht⟩
    have htp : t ∈ Ioo 0 rParent := ⟨ht,htb.trans_lt hbp⟩
    have hh := hc.add ((Complex.continuous_ofReal.tendsto _).comp (hρ₀.mul_const t))
    have h' := (Complex.equivRealProdCLM.continuous.tendsto _).comp hh
    have hSource : Tendsto (fun n ↦ L (c n + (ρ n*t : ℝ))) atTop (𝓝 s) := by
      simpa only [zero_mul,Complex.ofReal_zero,add_zero,ContinuousLinearEquiv.apply_symm_apply,
        Function.comp_def] using h'
    have hVal := (he.continuous.tendsto (s,parent t)).comp (hSource.prodMk_nhds (hOut t htp))
    have hNPC : dist (e (s,parent t)) (e (s,p)) < η/2 := hR htR
    filter_upwards [hVal.eventually (ball_mem_nhds _ (half_pos hη))] with n hn
    have hT := dist_triangle
      (e (L (c n + (ρ n*t : ℝ)),v n (L (c n + (ρ n*t : ℝ))))) (e (s,parent t)) (e (s,p))
    change dist (e (L (c n + (ρ n*t : ℝ)),v n (L (c n + (ρ n*t : ℝ))))) (e (s,parent t)) < η/2 at hn
    linarith
  let f (n : ℕ) := localContinuationDensity D (v n) ∘ L
  have hCuts (k : ℕ) : ∃ᶠ n in atTop,
      ∃ z ∈ interiorNeckAnnulus (c n) (((k:ℝ)+1)*ε n) (b₀*ρ n/((k:ℝ)+1)),
        δ ≤ ∫ w in ball z (‖z-c n‖/4), f n w := by
    let k₁ := (k:ℝ)+1
    have hk₁ : 0 < k₁ := by dsimp [k₁]; positivity
    have hk₁' : 1 ≤ k₁ := by dsimp [k₁]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let a := 2*k₁ + max rChild 0
    let b := b₀/(2*k₁)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hBB : 2*b ≤ b₀ := by
      dsimp [b]
      rw [show 2*(b₀/(2*k₁)) = b₀/k₁ by field_simp [hk₁.ne']]
      exact (div_le_iff₀ hk₁).2 (by linarith [mul_le_mul_of_nonneg_left hk₁' hb₀.le])
    have hAnc' : ∀ᶠ n in atTop, ∀ t ∈ ({b,2*b} : Set ℝ),
        dist (e (L (c n + (ρ n*t : ℝ)),v n (L (c n + (ρ n*t : ℝ))))) (e (s,p)) < η := by
      have hAB := hAnc b hb (by linarith [hBB])
      have hAC := hAnc (2*b) (by positivity) hBB
      filter_upwards [hAB,hAC] with n hn hn' t ht
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · exact hn
      · exact hn'
    have hOut' (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
        Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)) :=
      hOut t ⟨ht.1, by linarith [ht.2,hBB,hbp]⟩
    have hIn' (R : ℝ) (hR : R ≥ 2*a) :
        Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R)) :=
      hIn R (by dsimp [a] at hR; linarith [le_max_left rChild 0,le_max_right rChild 0])
    rcases hFixed hc hε hρ hε₀ hρ₀ hRatio ha hb (hWide a ha b ⟨hb,by linarith [hBB,hbw]⟩) hAnc'
      hq hPK hCK hParent hChild hOut' hIn' with heq | ⟨τ,hτ,z,hz⟩
    · exact (hMismatch heq).elim
    · apply frequently_atTop'.2
      intro N
      obtain ⟨j,hj⟩ := (hτ.tendsto_atTop.eventually_gt_atTop N).exists
      refine ⟨τ j,hj,z j,?_,(hz j).2⟩
      have hMem := (hz j).1
      have hLo : k₁*ε (τ j) ≤ ε (τ j)*a/2 := by
        dsimp [a]
        nlinarith [mul_nonneg (hε (τ j)).le (le_max_right rChild (0:ℝ))]
      have hHi : 2*(ρ (τ j)*b) = b₀*ρ (τ j)/k₁ := by dsimp [b]; field_simp [hk₁.ne']
      exact ⟨hLo.trans hMem.1,hMem.2.trans_eq hHi⟩
  obtain ⟨σ,z,hσ,hz,hd,hd₀,hI,hO,hM⟩ :=
    exists_strict_diagonal_intermediate_neck_probe hε hρ hρ₀ hc hb₀ hCuts
  have hLift : Tendsto (fun n ↦ L (z n)) atTop (𝓝 s) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using
      (Complex.equivRealProdCLM.continuous.tendsto _).comp hz
  exact ⟨δ,hδ,σ,z,hσ,hz,hLift,hd,hd₀,hI,hO,hM⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_intermediate_original_neck_probe_of_attach_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_intermediate_original_neck_probe_of_attach_mismatch
