module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniform

/-! One contaminated comparable boundary lens can be bypassed. Only
the two signed end bands have small original area; old points of the
intermediate half-plane need not have small area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "HP" => boundaryHalfPlane

def boundaryNeckPaddedBandMass (c : ℂ) (a b : ℝ) (g : ℂ → ℝ) : ℝ :=
  let T := boundaryNeckHalfAnnulus c (a/2) (2*b)
  volume.real T + ∫ z in T,g z

/-- Two true signed clean end bands can be joined through any single
constant comparable limit, even if finitely many old points in that
intermediate half-plane have already paid nonzero mass. Both bridges
retain the same literal real rays, actual gauges, and physical endpoint
values. No bound on the whole contaminated padded neck is assumed. -/
theorem native_boundary_attachment_through_constant_old_lens
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p m q : M} (hp : p ∈ K) (hm : m ∈ K) (hq : q ∈ K)
    (hpL : G.symm (s,p) ∈ range j) (hmL : G.symm (s,m) ∈ range j)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V n))
    (hvK : ∀ n, MapsTo (v n) (closedStrip ∩ V n) K)
    (hEq : ∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D (v n) z)
    (hTrace : ∀ n z, z ∈ V n → z.2 = s.2 → G.symm (z,v n z) ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop,
      MapsTo (boundarySourceAffine upper s) (HP ∩ ball (c n) (μ*ρ n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z))
    (hInnerBand : ∀ η > (0 : ℝ), ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      ∀ᶠ n in atTop, boundaryNeckPaddedBandMass (c n) (ε n*a) (d n*b) (g n) < η)
    (hOuterBand : ∀ η > (0 : ℝ), ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      ∀ᶠ n in atTop, boundaryNeckPaddedBandMass (c n) (d n*a) (ρ n*b) (g n) < η)
    (F₀ : Finset ℂ)
    (hLens : ∀ t : ℝ, (t : ℂ) ∉ F₀ →
      Tendsto (fun n ↦ v n (boundarySourceAffine upper s (c n + ((d n*t : ℝ) : ℂ)))) atTop (𝓝 m))
    {parent child : ℝ → M} (hPK : MapsTo parent univ K) (hCK : MapsTo child univ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (boundarySourceAffine upper s (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ v n (boundarySourceAffine upper s (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) :
    p = q := by
  let B := boundarySourceAffine upper s
  let read (x : R2 × M) := e (G.symm x)
  have hReadC : Continuous read := he.contMDiff.continuous.comp G.symm.contMDiff.continuous
  have hSrc (β : ℕ → ℝ) (hβ₀ : Tendsto β atTop (𝓝 0)) (t : ℝ) :
      Tendsto (fun n ↦ B (c n + ((β n*t : ℝ) : ℂ))) atTop (𝓝 s) := by
    have hβR : Tendsto (fun n ↦ β n*t) atTop (𝓝 0) := by
      simpa only [zero_mul] using hβ₀.mul_const t
    have hβ : Tendsto (fun n ↦ ((β n*t : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero,Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hβR
    have hsum : Tendsto (fun n ↦ c n + ((β n*t : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hc.add hβ
    simpa only [B,boundarySourceAffine_zero,Function.comp_def] using
      ((boundarySourceAffine_smooth upper s).continuous.tendsto 0).comp hsum
  have hdρ : ∀ᶠ n in atTop, d n ≤ ρ n :=
    (hO.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ by
      have h := (div_lt_iff₀ (hρ n)).1 hn
      simpa only [one_mul] using h.le
  have hPadded (κ β : ℕ → ℝ) (hβ : ∀ᶠ n in atTop, β n ≤ ρ n)
      {a b θ : ℝ} (hb : 0 < b) (hbμ : b < μ/2)
      (hMass : ∀ᶠ n in atTop, boundaryNeckPaddedBandMass (c n) (κ n*a) (β n*b) (g n) < θ) :
      ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (κ n*a/2) (2*(β n*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V') ∧
        MapsTo (v n) (closedStrip ∩ V') K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo B T V' ∧
        (∀ z ∈ openStrip ∩ V',LocalContinuationEquation D (v n) z) ∧
        (∀ z ∈ V', z.2 = s.2 → G.symm (z,v n z) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D (v n) ∘ B) T ∧
        volume.real T + (∫ z in T,localContinuationDensity D (v n) (B z)) < θ := by
    have hRad : Tendsto (fun n ↦ μ*ρ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hρ₀.const_mul μ
    filter_upwards [hPhysical,hβ,hMass,hc.eventually (ball_mem_nhds 0 (half_pos one_pos)),
      hRad.eventually (gt_mem_nhds (half_pos one_pos))] with n hn hn' hM hcn hr
    let T := boundaryNeckHalfAnnulus (c n) (κ n*a/2) (2*(β n*b))
    have hR (z : ℂ) (hz : z ∈ T) : dist z (c n) < μ*ρ n := by
      rw [dist_eq_norm]
      have h₁ := hz.2.2
      nlinarith only [h₁,mul_pos (hρ n) (show 0 < μ-2*b by linarith),
        mul_le_mul_of_nonneg_right hn' hb.le]
    have hT1 : T ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      exact mem_ball.2 ((dist_triangle z (c n) 0).trans_lt (by
        linarith [hR z hz,mem_ball.1 hcn]))
    have hTB : MapsTo B T (V n) := fun z hz ↦ hn ⟨hz.1,mem_ball.2 (hR z hz)⟩
    have hTC : IsCompact T := boundaryNeckHalfAnnulus_isCompact _ _ _
    have hReadAE : g n =ᵐ[volume.restrict T] localContinuationDensity D (v n) ∘ B := by
      filter_upwards [ae_restrict_mem hTC.measurableSet,
        ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero] with z hz hzi
      exact hRead n z ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl (hT1 hz)
        (lt_of_le_of_ne hz.1 hzi.symm),hTB hz⟩
    refine ⟨V n,hV _,hVA _,hv _,hvK _,hT1,hTB,hEq _,hTrace _,(hg _).integrableOn.congr hReadAE,?_⟩
    change volume.real T + (∫ z in T,localContinuationDensity D (v n) (B z)) < θ
    have hIntEq : (∫ z in T,g n z) = ∫ z in T,localContinuationDensity D (v n) (B z) :=
      integral_congr_ae hReadAE
    exact hIntEq ▸ hM
  have hFne : (0:ℂ) ∉ F₀.erase 0 := Finset.notMem_erase _ _
  obtain ⟨r,hr,hR0⟩ := Metric.mem_nhds_iff.1
    ((F₀.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds hFne)
  have hClean (t : ℝ) (ht : 0 < t) (htr : t < r) : (t:ℂ) ∉ F₀ := by
    intro h
    have htF : (t:ℂ) ∈ F₀.erase 0 :=
      Finset.mem_erase.2 ⟨by exact_mod_cast ht.ne',h⟩
    exact hR0 (mem_ball_zero_iff.2 (by simpa [Complex.norm_real,abs_of_pos ht] using htr)) htF
  obtain ⟨R,hR⟩ := F₀.finite_toSet.isCompact.isBounded.subset_closedBall (0:ℂ)
  have hLarge (t : ℝ) (ht : max (R+1) 1 ≤ t) : (t:ℂ) ∉ F₀ := by
    intro h
    have hn := mem_closedBall_zero_iff.1 (hR h)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((zero_le_one.trans (le_max_right _ _)).trans ht)] at hn
    linarith [((le_max_left (R+1) 1).trans ht)]
  obtain ⟨ηᵢ,hηᵢ,θᵢ,hθᵢ,hAttachᵢ⟩ := exists_native_signed_boundary_neck_attachment hf D G hω U
    (fun x hx a ha ↦ hT hx a ha) hL hLC he.isEmbedding he.contMDiff hA hK hUK upper hs hsA hm hmL
  obtain ⟨aᵢ₀,bᵢ₀,hbᵢ₀,hBandᵢ⟩ := hInnerBand θᵢ hθᵢ
  let aᵢ := max (max aᵢ₀ rChild) 1
  let bᵢ := min r (min bᵢ₀ (μ/2))/2
  have haᵢ : 0 < aᵢ := one_pos.trans_le (le_max_right _ _)
  have haᵢ₀ : aᵢ₀ ≤ aᵢ := (le_max_left _ _).trans (le_max_left _ _)
  have haᵢC : rChild ≤ 2*aᵢ := by
    have h : rChild ≤ aᵢ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hbᵢmin : 0 < min r (min bᵢ₀ (μ/2)) := lt_min hr (lt_min hbᵢ₀ (half_pos hμ))
  have hbᵢ : 0 < bᵢ := half_pos hbᵢmin
  have hbᵢmin' : bᵢ < min r (min bᵢ₀ (μ/2)) := half_lt_self hbᵢmin
  have hbᵢr : bᵢ < r := hbᵢmin'.trans_le (min_le_left _ _)
  have hbᵢb : bᵢ < bᵢ₀ := hbᵢmin'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbᵢμ : bᵢ < μ/2 := hbᵢmin'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hAnchorᵢ : ∀ᶠ n in atTop,
      dist (read (B (c n + ((d n*bᵢ : ℝ) : ℂ)),v n (B (c n + ((d n*bᵢ : ℝ) : ℂ))))) (read (s,m)) < ηᵢ := by
    have hh := (hReadC.tendsto (s,m)).comp
      ((hSrc d hd₀ bᵢ).prodMk_nhds (hLens bᵢ (hClean bᵢ hbᵢ hbᵢr)))
    exact hh.eventually (ball_mem_nhds _ hηᵢ)
  have hInner : m = q := hAttachᵢ hc hε hd hε₀ hd₀ hI hcR haᵢ hbᵢ
    (hPadded ε d hdρ hbᵢ hbᵢμ (hBandᵢ aᵢ haᵢ₀ bᵢ ⟨hbᵢ,hbᵢb⟩))
    hAnchorᵢ (parent := fun _ ↦ m) (fun _ _ ↦ hm) hCK hq tendsto_const_nhds hChild
    (fun t ht ↦ hLens t (hClean t ht.1 (by linarith [ht.2,hbᵢr])))
    (fun R hR ↦ hIn R (haᵢC.trans hR))
  obtain ⟨ηₒ,hηₒ,θₒ,hθₒ,hAttachₒ⟩ := exists_native_signed_boundary_neck_attachment hf D G hω U
    (fun x hx a ha ↦ hT hx a ha) hL hLC he.isEmbedding he.contMDiff hA hK hUK upper hs hsA hp hpL
  obtain ⟨aₒ₀,bₒ₀,hbₒ₀,hBandₒ⟩ := hOuterBand θₒ hθₒ
  let aₒ := max aₒ₀ (max (R+1) 1)
  have haₒ : 0 < aₒ := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have haₒ₀ : aₒ₀ ≤ aₒ := le_max_left _ _
  have hParN : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (read (s,parent t)) (read (s,p)) < ηₒ/2 := by
    have hh := (hReadC.tendsto (s,p)).comp
      (tendsto_const_nhds.prodMk_nhds hParent)
    exact hh.eventually (ball_mem_nhds _ (half_pos hηₒ))
  obtain ⟨rA,hrA,hRA⟩ := Metric.mem_nhdsWithin_iff.1 hParN
  let bₒ := min rA (min rParent (min bₒ₀ (μ/2)))/2
  have hbM : 0 < min rA (min rParent (min bₒ₀ (μ/2))) :=
    lt_min hrA (lt_min hrParent (lt_min hbₒ₀ (half_pos hμ)))
  have hbₒ : 0 < bₒ := half_pos hbM
  have hbM' : bₒ < min rA (min rParent (min bₒ₀ (μ/2))) := half_lt_self hbM
  have hbₒa : bₒ < rA := hbM'.trans_le (min_le_left _ _)
  have hbₒp : bₒ < rParent := hbM'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbₒb : bₒ < bₒ₀ := hbM'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbₒμ : bₒ < μ/2 := hbM'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hAnchorₒ : ∀ᶠ n in atTop,
      dist (read (B (c n + ((ρ n*bₒ : ℝ) : ℂ)),v n (B (c n + ((ρ n*bₒ : ℝ) : ℂ))))) (read (s,p)) < ηₒ := by
    have hbNear : bₒ ∈ ball (0:ℝ) rA ∩ Ioi 0 := ⟨by simp [abs_of_pos hbₒ,hbₒa],hbₒ⟩
    have h := (hReadC.tendsto (s,parent bₒ)).comp ((hSrc ρ hρ₀ bₒ).prodMk_nhds (hOut bₒ ⟨hbₒ,hbₒp⟩))
    have hBA : dist (read (s,parent bₒ)) (read (s,p)) < ηₒ/2 := hRA hbNear
    filter_upwards [h.eventually (ball_mem_nhds _ (half_pos hηₒ))] with n hn
    have hh := dist_triangle (read (B (c n + ((ρ n*bₒ : ℝ) : ℂ)),v n (B (c n + ((ρ n*bₒ : ℝ) : ℂ)))))
      (read (s,parent bₒ)) (read (s,p))
    change dist (read (B (c n + ((ρ n*bₒ : ℝ) : ℂ)),v n (B (c n + ((ρ n*bₒ : ℝ) : ℂ)))))
      (read (s,parent bₒ)) < ηₒ/2 at hn
    linarith
  have hOuter : p = m := hAttachₒ hc hd hρ hd₀ hρ₀ hO hcR haₒ hbₒ
    (hPadded d ρ (Eventually.of_forall fun _ ↦ le_rfl) hbₒ hbₒμ (hBandₒ aₒ haₒ₀ bₒ ⟨hbₒ,hbₒb⟩))
    hAnchorₒ (child := fun _ ↦ m) hPK (fun _ _ ↦ hm) hm hParent tendsto_const_nhds
    (fun t ht ↦ hOut t ⟨ht.1,by linarith [ht.2,hbₒp]⟩)
    (fun t ht ↦ hLens t (hLarge t (by have h : max (R+1) 1 ≤ aₒ := le_max_right _ _; linarith)))
  exact hOuter.trans hInner

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_through_constant_old_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_through_constant_old_lens
