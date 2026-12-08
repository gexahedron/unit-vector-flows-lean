module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassNative
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation

/-! If old sibling bubbles occupy finite points of one interior lens,
two clean end bands can be joined through a clean compact lens corridor.
There is no smallness premise for the union of those bands and the
occupied parts of the lens. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

/-- Measured clean collar mass, including only the genuine native density
and the horizontal source area on the very same collar. -/
def interiorNeckPaddedBandMass (c : ℂ) (a b : ℝ) (g : ℂ → ℝ) : ℝ :=
  let T := interiorNeckAnnulus c (a/2) (2*b)
  volume.real T + ∫ z in T, g z

/-- A single contaminated interior lens with any finite old occupied set
can be bypassed. Clean compact tests in the lens and the two clean end
bands suffice for full physical parent/child matching. The hypothesis
never asks the whole padded annulus to have small area. -/
theorem native_interior_attachment_through_finite_old_lens_bypass
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p q : M} (hp : p ∈ K) (hq : q ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
    (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop, MapsTo L (ball (c n) (μ*ρ n)) (V n))
    (F : Finset ℂ)
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    (hVoid : ∀ T : Set ℂ, IsCompact T → T ⊆ (↑F : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (d n) T, g n z) atTop (𝓝 0))
    {a₀ b₀ : ℝ} (hb₀ : 0 < b₀)
    (hInnerBand : ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      Tendsto (fun n ↦ interiorNeckPaddedBandMass (c n) (ε n*a) (d n*b) (g n)) atTop (𝓝 0))
    (hOuterBand : ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      Tendsto (fun n ↦ interiorNeckPaddedBandMass (c n) (d n*a) (ρ n*b) (g n)) atTop (𝓝 0))
    {parent child : ℝ → M} (hPK : ∀ t, parent t ∈ K) (hCK : ∀ R, child R ∈ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) :
    p = q := by
  have hEx (T : Set ℂ) (hT : IsCompact T) (_hTF : T ⊆ (↑F : Set ℂ)ᶜ) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n) := by
    obtain ⟨R,hR⟩ := hT.isBounded.subset_closedBall (0:ℂ)
    let C := max R 1
    have hRatio : Tendsto (fun n ↦ (d n/ρ n)*C) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hO.mul_const C
    filter_upwards [hPhysical,hRatio.eventually (gt_mem_nhds hμ)] with n hn hr x hx
    apply hn
    change dist (aff (c n) (d n) x) (c n) < μ*ρ n
    rw [dist_eq_norm]
    change ‖c n+d n • x-c n‖ < μ*ρ n
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
    have hRn : ‖x‖ ≤ C := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left hRn (hd n).le).trans_lt ?_
    rw [show d n/ρ n*C = (d n*C)/ρ n by ring] at hr
    exact (div_lt_iff₀ (hρ n)).1 hr
  obtain ⟨R,hR⟩ := F.finite_toSet.isCompact.isBounded.subset_closedBall (0:ℂ)
  let a := max (max a₀ rChild) (max (R+1) 1)
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have ha₀ : a₀ ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have haChild : rChild ≤ 2*a := by
    have h : rChild ≤ a := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have haLarge (t : ℝ) (ht : 2*a ≤ t) : (t:ℂ) ∉ F := by
    intro h
    have hT := mem_closedBall_zero_iff.1 (hR h)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at hT
    have hLa : R+1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  obtain ⟨σ,m,hσ,hm,hLens⟩ := exists_common_native_interior_neck_bypass_value hω D he heS hA hK
    hs hp hV hVA hv hvK hEq hd hc hd₀ F (haLarge (2*a) le_rfl) hEx hg hRead hVoid
  have hdρ : ∀ᶠ n in atTop, d n ≤ ρ n :=
    (hO.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ by
      have h := (div_lt_iff₀ (hρ n)).1 hn
      simpa only [one_mul] using h.le
  have hRayLens (t : ℝ) (ht : (t:ℂ) ∉ F) :
      Tendsto (fun n ↦ v (σ n) (L (c (σ n) + (d (σ n)*t : ℝ)))) atTop (𝓝 m) := by
    have hh := hLens (t:ℂ) ht
    convert hh using 1
    funext n
    congr 2
    rw [StableExtraction.planeRescale,Complex.real_smul,Complex.ofReal_mul]
  have hSrc (β : ℕ → ℝ) (hβ₀ : Tendsto β atTop (𝓝 0)) (t : ℝ) :
      Tendsto (fun n ↦ L (c (σ n)+ (β (σ n)*t : ℝ))) atTop (𝓝 s) := by
    have h := hc.add ((Complex.continuous_ofReal.tendsto _).comp (hβ₀.mul_const t))
    have h' := (Complex.equivRealProdCLM.continuous.tendsto _).comp h
    simpa only [zero_mul,Complex.ofReal_zero,add_zero,ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_def] using h'.comp hσ.tendsto_atTop
  have hPad (κ β : ℕ → ℝ) (hβ : ∀ᶠ n in atTop, β n ≤ ρ n)
      (b : ℝ) (hb : 0 < b) (hbμ : b < μ/2) {θ : ℝ} (hθ : 0 < θ)
      (hMass : Tendsto (fun n ↦ interiorNeckPaddedBandMass (c n) (κ n*a) (β n*b) (g n)) atTop (𝓝 0)) :
      ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c (σ n)) (κ (σ n)*a/2) (2*(β (σ n)*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I 3 (v (σ n)) V' ∧ MapsTo (v (σ n)) V' K ∧
        MapsTo L T V' ∧ (∀ z ∈ V',LocalContinuationEquation D (v (σ n)) z) ∧
        IntegrableOn (localContinuationDensity D (v (σ n)) ∘ L) T ∧
        volume.real T + (∫ z in T,localContinuationDensity D (v (σ n)) (L z)) < θ := by
    filter_upwards [hσ.tendsto_atTop.eventually hPhysical,
      hσ.tendsto_atTop.eventually hβ,
      hσ.tendsto_atTop.eventually (hMass.eventually (gt_mem_nhds hθ))] with n hn hn' hM
    let T := interiorNeckAnnulus (c (σ n)) (κ (σ n)*a/2) (2*(β (σ n)*b))
    have hT : MapsTo L T (V (σ n)) := by
      intro z hz
      apply hn
      change dist z (c (σ n)) < μ*ρ (σ n)
      rw [dist_eq_norm]
      have h1 := hz.2
      nlinarith [mul_pos (hρ (σ n)) (show 0 < μ-2*b by linarith),mul_le_mul_of_nonneg_right hn' hb.le]
    have hTC : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
    have hRd (z : ℂ) (hz : z ∈ T) :
        g (σ n) z = (localContinuationDensity D (v (σ n)) ∘ L) z :=
      hRead (σ n) z (hT hz)
    refine ⟨V (σ n),hV _,hVA _,(hv _).of_le (by simp),hvK _,hT,hEq _,
      (hg _).integrableOn.congr (ae_restrict_of_forall_mem hTC.measurableSet hRd),?_⟩
    change volume.real T + (∫ z in T,(localContinuationDensity D (v (σ n)) ∘ L) z) < θ
    rw [← setIntegral_congr_fun hTC.measurableSet hRd]
    exact hM
  have hFne : (0:ℂ) ∉ F.erase 0 := Finset.notMem_erase _ _
  obtain ⟨r,hr,hR0⟩ := Metric.mem_nhds_iff.1
    ((F.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds hFne)
  have hClean (t : ℝ) (ht : 0 < t) (htr : t < r) : (t:ℂ) ∉ F := by
    intro h
    have htF : (t:ℂ) ∈ F.erase 0 :=
      Finset.mem_erase.2 ⟨by exact_mod_cast ht.ne',h⟩
    exact hR0 (mem_ball_zero_iff.2 (by simpa [Complex.norm_real,abs_of_pos ht] using htr)) htF
  obtain ⟨ηᵢ,hηᵢ,θᵢ,hθᵢ,hAttachᵢ⟩ := exists_native_interior_neck_attachment hω D he heS hA hK hs hm
  let bᵢ := min r (min b₀ (μ/2))/2
  have hbᵢ : 0 < bᵢ := by dsimp [bᵢ]; positivity
  have hbᵢr : bᵢ < r := (half_lt_self (lt_min hr (lt_min hb₀ (half_pos hμ)))).trans_le (min_le_left _ _)
  have hbᵢ₀ : bᵢ < b₀ := (half_lt_self (lt_min hr (lt_min hb₀ (half_pos hμ)))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hbᵢμ : bᵢ < μ/2 := (half_lt_self (lt_min hr (lt_min hb₀ (half_pos hμ)))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hAnchorᵢ : ∀ᶠ n in atTop,
      dist (e (L (c (σ n)+(d (σ n)*bᵢ : ℝ)),v (σ n) (L (c (σ n)+(d (σ n)*bᵢ : ℝ))))) (e (s,m)) < ηᵢ := by
    have h := (he.continuous.tendsto (s,m)).comp
      ((hSrc d hd₀ bᵢ).prodMk_nhds (hRayLens bᵢ (hClean bᵢ hbᵢ hbᵢr)))
    exact h.eventually (ball_mem_nhds _ hηᵢ)
  have hInner : m = q := by
    refine hAttachᵢ (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n)) (fun n ↦ hd (σ n))
      (hε₀.comp hσ.tendsto_atTop) (hd₀.comp hσ.tendsto_atTop) (hI.comp hσ.tendsto_atTop)
      ha hbᵢ (hPad ε d hdρ bᵢ hbᵢ hbᵢμ hθᵢ (hInnerBand a ha₀ bᵢ ⟨hbᵢ,hbᵢ₀⟩))
      hAnchorᵢ (parent := fun _ ↦ m) hq (fun _ ↦ hm) hCK tendsto_const_nhds hChild ?_ ?_
    · intro t ht
      exact hRayLens t (hClean t ht.1 (by linarith [ht.2,hbᵢr]))
    · intro R hR
      exact (hIn R (haChild.trans hR)).comp hσ.tendsto_atTop
  obtain ⟨ηₒ,hηₒ,θₒ,hθₒ,hAttachₒ⟩ := exists_native_interior_neck_attachment hω D he heS hA hK hs hp
  have hParN : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (e (s,parent t)) (e (s,p)) < ηₒ/2 := by
    have h := (he.continuous.tendsto (s,p)).comp (tendsto_const_nhds.prodMk_nhds hParent)
    exact h.eventually (ball_mem_nhds _ (half_pos hηₒ))
  obtain ⟨rA,hrA,hRA⟩ := Metric.mem_nhdsWithin_iff.1 hParN
  let bₒ := min rA (min rParent (min b₀ (μ/2)))/2
  have hb_all : 0 < min rA (min rParent (min b₀ (μ/2))) :=
    lt_min hrA (lt_min hrParent (lt_min hb₀ (half_pos hμ)))
  have hbₒ : 0 < bₒ := half_pos hb_all
  have hbₒa : bₒ < rA := (half_lt_self hb_all).trans_le (min_le_left _ _)
  have hbₒp : bₒ < rParent := (half_lt_self hb_all).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hbₒ₀ : bₒ < b₀ := (half_lt_self hb_all).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbₒμ : bₒ < μ/2 := (half_lt_self hb_all).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hAnchorₒ : ∀ᶠ n in atTop,
      dist (e (L (c (σ n)+(ρ (σ n)*bₒ:ℝ)),v (σ n) (L (c (σ n)+(ρ (σ n)*bₒ:ℝ))))) (e (s,p)) < ηₒ := by
    have hbNear : bₒ ∈ ball (0:ℝ) rA ∩ Ioi 0 := ⟨by simp [abs_of_pos hbₒ,hbₒa],hbₒ⟩
    have h := (he.continuous.tendsto (s,parent bₒ)).comp
      ((hSrc ρ hρ₀ bₒ).prodMk_nhds ((hOut bₒ ⟨hbₒ,hbₒp⟩).comp hσ.tendsto_atTop))
    have hBA : dist (e (s,parent bₒ)) (e (s,p)) < ηₒ/2 := hRA hbNear
    filter_upwards [h.eventually (ball_mem_nhds _ (half_pos hηₒ))] with n hn
    have hh := dist_triangle
      (e (L (c (σ n)+(ρ (σ n)*bₒ : ℝ)),v (σ n) (L (c (σ n)+(ρ (σ n)*bₒ : ℝ)))))
      (e (s,parent bₒ)) (e (s,p))
    change dist (e (L (c (σ n)+(ρ (σ n)*bₒ : ℝ)),v (σ n) (L (c (σ n)+(ρ (σ n)*bₒ : ℝ)))))
      (e (s,parent bₒ)) < ηₒ/2 at hn
    linarith
  have hOuter : p = m := by
    refine hAttachₒ (hc.comp hσ.tendsto_atTop) (fun n ↦ hd (σ n)) (fun n ↦ hρ (σ n))
      (hd₀.comp hσ.tendsto_atTop) (hρ₀.comp hσ.tendsto_atTop) (hO.comp hσ.tendsto_atTop)
      ha hbₒ (hPad d ρ (Eventually.of_forall fun _ ↦ le_rfl) bₒ hbₒ hbₒμ hθₒ
        (hOuterBand a ha₀ bₒ ⟨hbₒ,hbₒ₀⟩))
      hAnchorₒ (child := fun _ ↦ m) hm hPK (fun _ ↦ hm) hParent tendsto_const_nhds ?_ ?_
    · intro t ht
      exact (hOut t ⟨ht.1,by linarith [ht.2,hbₒp]⟩).comp hσ.tendsto_atTop
    · intro R hR
      exact hRayLens R (haLarge R hR)
  exact hOuter.trans hInner

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_attachment_through_finite_old_lens_bypass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_attachment_through_finite_old_lens_bypass
