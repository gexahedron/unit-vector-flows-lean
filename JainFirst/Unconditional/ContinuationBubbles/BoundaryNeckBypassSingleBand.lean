module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPaid

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniform

/-! The single signed half-annular paid gap used between consecutive
represented boundary scales. The true two endpoint values agree. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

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

/-- A single actual gap needs only small native mass from the paid-core
tests. Both endpoint rays are genuine, and the density used in the gap
is exactly the old physical density even for the upper half-turn. -/
theorem native_signed_boundary_attachment_across_paid_band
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
    {p q : M} (hp : p ∈ K) (hq : q ∈ K)
    (hpL : G.symm (s,p) ∈ range j)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V n))
    (hvK : ∀ n, MapsTo (v n) (closedStrip ∩ V n) K)
    (hEq : ∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D (v n) z)
    (hTrace : ∀ n z, z ∈ V n → z.2 = s.2 → G.symm (z,v n z) ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop,
      MapsTo (boundarySourceAffine upper s) (HP ∩ ball (c n) (μ*ρ n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z))
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    (hBandGeom : ∀ k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))) (core k n)))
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
  have hPadded
      {a b θ : ℝ} (hb : 0 < b) (hbμ : b < μ/2)
      (hMass : ∀ᶠ n in atTop, boundaryNeckPaddedBandMass (c n) (ε n*a) (ρ n*b) (g n) < θ) :
      ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V') ∧
        MapsTo (v n) (closedStrip ∩ V') K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo B T V' ∧
        (∀ z ∈ openStrip ∩ V',LocalContinuationEquation D (v n) z) ∧
        (∀ z ∈ V', z.2 = s.2 → G.symm (z,v n z) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D (v n) ∘ B) T ∧
        volume.real T + (∫ z in T,localContinuationDensity D (v n) (B z)) < θ := by
    have hRad : Tendsto (fun n ↦ μ*ρ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hρ₀.const_mul μ
    filter_upwards [hPhysical,hMass,hc.eventually (ball_mem_nhds 0 (half_pos one_pos)),
      hRad.eventually (gt_mem_nhds (half_pos one_pos))] with n hn hM hcn hr
    let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    have hR (z : ℂ) (hz : z ∈ T) : dist z (c n) < μ*ρ n := by
      rw [dist_eq_norm]
      have h₁ := hz.2.2
      nlinarith only [h₁,mul_pos (hρ n) (show 0 < μ-2*b by linarith)]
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
  have hBand := hPaid.eventually_small_padded_test_family
    (fun a b n ↦ boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b)))
    (boundary_padded_band_source_volume_tends_zero (fun n ↦ (hρ n).le) hρ₀) hBandGeom
  obtain ⟨ηₒ,hηₒ,θₒ,hθₒ,hAttachₒ⟩ := exists_native_signed_boundary_neck_attachment hf D G hω U
    (fun x hx a ha ↦ hT hx a ha) hL hLC he.isEmbedding he.contMDiff hA hK hUK upper hs hsA hp hpL
  obtain ⟨aₒ₀,bₒ₀,hbₒ₀,hBandₒ⟩ := hBand θₒ hθₒ
  let aₒ := max (max aₒ₀ rChild) 1
  have haₒ : 0 < aₒ := one_pos.trans_le (le_max_right _ _)
  have haₒ₀ : aₒ₀ ≤ aₒ := (le_max_left _ _).trans (le_max_left _ _)
  have haₒC : rChild ≤ 2*aₒ := by
    have h : rChild ≤ aₒ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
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
  exact hAttachₒ hc hε hρ hε₀ hρ₀ hRatio hcR haₒ hbₒ
    (hPadded hbₒ hbₒμ (hBandₒ aₒ haₒ₀ bₒ ⟨hbₒ,hbₒb⟩))
    hAnchorₒ hPK hCK hq hParent hChild
    (fun t ht ↦ hOut t ⟨ht.1,by linarith [ht.2,hbₒp]⟩)
    (fun t ht ↦ hIn t (haₒC.trans ht))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_signed_boundary_attachment_across_paid_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_signed_boundary_attachment_across_paid_band
