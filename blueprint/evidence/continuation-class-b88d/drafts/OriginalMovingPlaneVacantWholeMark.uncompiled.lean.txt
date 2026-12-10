module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualSubsequence
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformDiagonal
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Whole vacant plane bands on the original moving clock.

Failure of small padded mass produces a strict intermediate native charge.
The original clean ring excludes that charge. The existing interior
shell localization then turns padded mass and the actual outer ray
into whole-annulus image control. No small-image premise is introduced. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

private theorem native_plane_outer_anchor
    {M W : Type} [MetricSpace M] [NormedAddCommGroup W]
    {e : R2 × M → W} (he : Continuous e)
    {v : ℕ → R2 → M} {q : R2} {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    {x : M} {parent : ℝ → M}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      Tendsto (fun n ↦ v n (L (c n+(ρ n*t:ℝ)))) atTop (𝓝 (parent t)))
    {η : ℝ} (hη : 0 < η) :
    ∃ b₀ > 0, ∀ t > 0, t ≤ b₀ → ∀ᶠ n in atTop,
      dist (e (L (c n+(ρ n*t:ℝ)),v n (L (c n+(ρ n*t:ℝ))))) (e (q,x)) < η := by
  have heNear : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (e (q,parent t)) (e (q,x)) < η/2 := by
    have h := (he.tendsto (q,x)).comp (tendsto_const_nhds.prodMk_nhds hParent)
    exact h.eventually (ball_mem_nhds _ (half_pos hη))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhdsWithin_iff.1 heNear
  let b₀ := min r rParent/2
  have hb₀ : 0 < b₀ := half_pos (lt_min hr hrParent)
  have hbr : b₀ < r := (half_lt_self (lt_min hr hrParent)).trans_le (min_le_left _ _)
  have hbp : b₀ < rParent := (half_lt_self (lt_min hr hrParent)).trans_le (min_le_right _ _)
  refine ⟨b₀,hb₀,?_⟩
  intro t ht htb
  have htR : t ∈ ball (0:ℝ) r ∩ Ioi 0 :=
    ⟨by simp [abs_of_pos ht,htb.trans_lt hbr],ht⟩
  have htp : t ∈ Ioo (0:ℝ) rParent := ⟨ht,htb.trans_lt hbp⟩
  have hh := hc.add ((Complex.continuous_ofReal.tendsto _).comp (hρ₀.mul_const t))
  have h' := (Complex.equivRealProdCLM.continuous.tendsto _).comp hh
  have hSource : Tendsto (fun n ↦ L (c n+(ρ n*t:ℝ))) atTop (𝓝 q) := by
    simpa only [zero_mul,Complex.ofReal_zero,add_zero,ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_def] using h'
  have hVal := (he.tendsto (q,parent t)).comp (hSource.prodMk_nhds (hOut t htp))
  have hNPC : dist (e (q,parent t)) (e (q,x)) < η/2 := hR htR
  filter_upwards [hVal.eventually (ball_mem_nhds _ (half_pos hη))] with n hn
  have hT := dist_triangle
    (e (L (c n+(ρ n*t:ℝ)),v n (L (c n+(ρ n*t:ℝ))))) (e (q,parent t)) (e (q,x))
  change dist (e (L (c n+(ρ n*t:ℝ)),v n (L (c n+(ρ n*t:ℝ))))) (e (q,parent t)) < η/2 at hn
  linarith

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {shift : ℕ → ℝ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- The genuine original clean-ring conclusion rules out every persistent
padded-annulus charge. The eventual threshold may depend on both fixed cuts. -/
theorem native_selected_vacant_plane_padded_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form)
    {q : R2} {K : Set M} (hK : IsCompact K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (V : NativePackedPlaneOpenWindows D' u σ shift q K c ρ)
    (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hRatio : RadialBelow ε ρ)
    {x : M} (hx : x ∈ K) {parent : ℝ → M}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (c n+(ρ n*t:ℝ))))
        atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (ε ∘ τ) d → RadialBelow d (ρ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ shift (τ (κ n)) z) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ A₀ > 0, ∃ b₁ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo (0:ℝ) b₁, ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*A/2) (2*(ρ n*b))
      volume.real T + (∫ z in T, selectedShiftedBubbleDensity u σ shift n z) < θ := by
  classical
  let w := selectedBubbleWindowMap u σ shift
  let f := selectedShiftedBubbleDensity u σ shift
  obtain ⟨η,hη,δ,hδ,hRes⟩ := exists_native_interior_neck_residual_small_or_charged
    hω D' he hei (isCompact_closedBall q 1) hK (mem_closedBall_self zero_le_one) hx hθ
  obtain ⟨bAnchor,hbAnchor,hAnch⟩ :=
    native_plane_outer_anchor he.continuous hc hρ₀ hParent hrParent hOut hη
  let b₀ := min bAnchor (1/4)
  have hb₀ : 0 < b₀ := lt_min hbAnchor (by norm_num)
  let Small (a b : ℝ) (n : ℕ) :=
    let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    volume.real T + (∫ z in T, f n z) < θ
  have hFixed (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) (hbW : 2*b ≤ b₀) :
      (∀ᶠ n in atTop, Small a b n) ∨
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ z : ℕ → ℂ,
        ∀ n, z n ∈ interiorNeckAnnulus (c (κ n)) (ε (κ n)*a/2) (2*(ρ (κ n)*b)) ∧
          δ/2 ≤ ∫ t in ball (z n) (‖z n-c (κ n)‖/4), f (κ n) t := by
    let aa (n : ℕ) := ε n*a/2
    let bb (n : ℕ) := 2*(ρ n*b)
    let T (n : ℕ) := interiorNeckAnnulus (c n) (aa n/2) (2*bb n)
    let S (n : ℕ) := interiorNeckAnnulus (c n) (aa n) (bb n)
    have hGeom : ∀ᶠ n in atTop, aa n ≤ bb n := by
      have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hRatio.mul_const (a/2)
      filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
      rw [show (ε n/ρ n)*(a/2) = (ε n*a/2)/ρ n by ring] at hn
      change ε n*a/2 ≤ 2*(ρ n*b)
      linarith [(div_lt_iff₀ (hρ n)).1 hn]
    have hbSmall : b < 1/4 := by
      have h := hbW.trans (min_le_right bAnchor (1/4))
      linarith
    have hInside : ∀ᶠ n in atTop, MapsTo L (T n) (V.win n) := by
      filter_upwards [V.outer] with n hn z hz
      apply hn
      change dist z (c n) < ρ n
      rw [dist_eq_norm]
      change aa n/2 ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ 2*bb n at hz
      dsimp only [bb] at hz
      nlinarith [hz.2,mul_pos (hρ n) (show (0:ℝ) < 1-4*b by linarith)]
    have hAnchor := hAnch (2*b) (mul_pos two_pos hb)
      (hbW.trans (min_le_left bAnchor (1/4)))
    have hAlt : ∀ᶠ n in atTop, Small a b n ∨
        ∃ z ∈ S n, δ ≤ volume.real (ball z (‖z-c n‖/4)) +
          (∫ t in ball z (‖z-c n‖/4), f n t) := by
      filter_upwards [hInside,hGeom,hAnchor] with n hIn hG hAn
      have hTc : IsCompact (T n) := isCompact_setOf_le_norm_sub_le _ _ _
      have hInt : IntegrableOn (localContinuationDensity D' (w n) ∘ L) (T n) :=
        (selected_shifted_bubble_density_control u σ shift n).1.integrableOn.congr_fun
          (fun z hz ↦ V.density n z (hIn hz)) hTc.measurableSet
      have hAn' : dist (e (L (c n+(bb n:ℂ)),w n (L (c n+(bb n:ℂ))))) (e (q,x)) < η := by
        simpa only [bb,show 2*(ρ n*b) = ρ n*(2*b) by ring] using hAn
      have hApos : 0 < aa n := half_pos (mul_pos (hε n) ha)
      have hEq (B : Set ℂ) (hB : MeasurableSet B) (hBT : B ⊆ T n) :
          (∫ z in B, f n z) = ∫ z in B, localContinuationDensity D' (w n) (L z) :=
        setIntegral_congr_fun hB (fun z hz ↦ V.density n z (hIn (hBT hz)))
      rcases hRes (V.isOpen n)
          ((V.localStrip n).trans (inter_subset_right.trans ball_subset_closedBall))
          ((V.smooth n).of_le (by norm_num)) (V.confined n) (V.equation n)
          hApos hG hIn hInt hAn' with hSmall | ⟨z,hz,hCharge⟩
      · left
        have hST : S n ⊆ T n := fun _ hz ↦
          ⟨by linarith [hz.1],by linarith [hz.2]⟩
        change volume.real (S n) + (∫ z in S n, f n z) < θ
        rw [hEq (S n) (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet hST]
        exact hSmall
      · right
        have hBT : ball z (‖z-c n‖/4) ⊆ T n := by
          intro t ht
          have hzt : ‖t-z‖ < ‖z-c n‖/4 := by
            simpa only [mem_ball,dist_eq_norm] using ht
          have hlo := norm_sub_le_norm_sub_add_norm_sub z t (c n)
          have hhi := norm_sub_le_norm_sub_add_norm_sub t z (c n)
          rw [norm_sub_rev z t] at hlo
          change aa n/2 ≤ ‖t-c n‖ ∧ ‖t-c n‖ ≤ 2*bb n
          exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
        refine ⟨z,hz,?_⟩
        rw [hEq _ measurableSet_ball hBT]
        exact hCharge
    by_cases hSmall : ∀ᶠ n in atTop, Small a b n
    · exact Or.inl hSmall
    · right
      have hbb₀ : Tendsto bb atTop (𝓝 0) := by
        simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
      exact exists_native_interior_neck_charge_subsequence hbb₀ hδ hAlt hSmall
  by_cases hPadded : ∃ A₀ > 0, ∃ b₁ > 0, ∀ a ≥ A₀, ∀ b ∈ Ioo (0:ℝ) b₁,
      ∀ᶠ n in atTop, Small a b n
  · exact hPadded
  have hCuts (k : ℕ) : ∃ᶠ n in atTop,
      ∃ z ∈ interiorNeckAnnulus (c n) (((k:ℝ)+1)*ε n) (b₀*ρ n/((k:ℝ)+1)),
        δ/2 ≤ ∫ t in ball z (‖z-c n‖/4), f n t := by
    let M : ℝ := (k:ℝ)+1
    let A : ℝ := 2*M
    let B : ℝ := b₀/(2*M)
    have hM : 0 < M := by dsimp only [M]; positivity
    have hM₁ : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hA : 0 < A := mul_pos two_pos hM
    have hB : 0 < B := div_pos hb₀ hA
    have hBad : ∃ a ≥ A, ∃ b ∈ Ioo (0:ℝ) B, ¬ ∀ᶠ n in atTop, Small a b n := by
      by_contra h
      apply hPadded
      refine ⟨A,hA,B,hB,fun a ha b hb ↦ ?_⟩
      by_contra h'
      exact h ⟨a,ha,b,hb,h'⟩
    obtain ⟨a,ha,b,hb,hBadN⟩ := hBad
    have hbW : 2*b ≤ b₀ := by
      have heq : 2*B = b₀/M := by dsimp only [B]; field_simp [hM.ne']
      have hBV := mul_le_mul_of_nonneg_left hb.2.le (show 0 ≤ (2:ℝ) by norm_num)
      rw [heq] at hBV
      exact hBV.trans (div_le_self hb₀.le hM₁)
    rcases hFixed a (hA.trans_le ha) b hb.1 hbW with hDone | ⟨κ,hκ,z,hz⟩
    · exact (hBadN hDone).elim
    apply hκ.tendsto_atTop.frequently
    refine (Eventually.of_forall fun n ↦ ?_).frequently
    refine ⟨z n,?_,(hz n).2⟩
    have hLo : M*ε (κ n) ≤ ε (κ n)*a/2 := by
      calc
        M*ε (κ n) = ε (κ n)*A/2 := by dsimp only [A]; ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha (hε (κ n)).le) (by norm_num)
    have hHi : 2*(ρ (κ n)*b) ≤ b₀*ρ (κ n)/M := by
      calc
        2*(ρ (κ n)*b) ≤ 2*(ρ (κ n)*B) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb.2.le (hρ (κ n)).le) (by norm_num)
        _ = _ := by dsimp only [B]; field_simp [hM.ne']
    exact ⟨hLo.trans (hz n).1.1,(hz n).1.2.trans hHi⟩
  obtain ⟨τ,z,hτ,_hz,hd,hd₀,hSmall,hLarge,hPay⟩ :=
    exists_strict_diagonal_intermediate_neck_probe hε hρ hρ₀ hc hb₀ hCuts
  let d (n : ℕ) := ‖z n-c (τ n)‖
  obtain ⟨κ,_hκ,hZero⟩ := hClean τ d hτ hd hd₀ hSmall hLarge
  let Ring (n : ℕ) := planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing
  have hMass (n : ℕ) : δ/2 ≤ ∫ t in Ring n, f (τ (κ n)) t := by
    have hTR : ball (z (κ n)) (d (κ n)/4) ⊆ Ring n :=
      native_interior_probe_subset_fixed_rescaled_ring (hd (κ n))
    exact (hPay (κ n)).trans (setIntegral_mono_set
      (selected_shifted_bubble_density_control u σ shift (τ (κ n))).1.integrableOn
      (Eventually.of_forall (selected_shifted_bubble_density_control u σ shift (τ (κ n))).2.1)
      hTR.eventuallySubset)
  obtain ⟨n,hn⟩ := (hZero.eventually (Iio_mem_nhds (half_pos hδ))).exists
  exact False.elim ((not_lt_of_ge (hMass n)) hn)

/-- The same original plane band maps into every neighborhood of its
actual outer mark after sufficiently deep fixed cuts. The analytic input
is padded native mass derived above, followed by shell localization. -/
theorem native_selected_vacant_plane_whole_mark
    (hω : form.IsSymplectic) (D' : ContinuationData form)
    {q : R2} {K : Set M} (hK : IsCompact K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (V : NativePackedPlaneOpenWindows D' u σ shift q K c ρ)
    (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hRatio : RadialBelow ε ρ)
    {x : M} (hx : x ∈ K) {parent : ℝ → M}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (c n+(ρ n*t:ℝ))))
        atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (ε ∘ τ) d → RadialBelow d (ρ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ shift (τ (κ n)) z) atTop (𝓝 0))
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo (0:ℝ) b₀, ∀ᶠ n in atTop,
      MapsTo (fun z ↦ selectedBubbleWindowMap u σ shift n (L z))
        (interiorNeckAnnulus (c n) (ε n*A) (ρ n*b)) U := by
  let w := selectedBubbleWindowMap u σ shift
  obtain ⟨η,hη,θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_interior_neck_whole_mark_control
      hω D' he hei.contMDiff (isCompact_closedBall q 1) hK
      (mem_closedBall_self zero_le_one) hx hU
  obtain ⟨A₀,hA₀,bMass,hbMass,hMass⟩ :=
    native_selected_vacant_plane_padded_mass hω D' hK he hei V hc hε hρ hρ₀ hRatio
      hx hParent hrParent hOut hClean hθ
  obtain ⟨bAnchor,hbAnchor,hAnchor⟩ :=
    native_plane_outer_anchor he.continuous hc hρ₀ hParent hrParent hOut hη
  let b₀ := min bMass (min bAnchor (1/4))
  have hb₀ : 0 < b₀ := lt_min hbMass (lt_min hbAnchor (by norm_num))
  refine ⟨A₀,hA₀,b₀,hb₀,?_⟩
  intro A hA b hb
  have hbM : b ∈ Ioo (0:ℝ) bMass := ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
  have hbA : b ≤ bAnchor := hb.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbSmall : b < 1/4 := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let T (n : ℕ) := interiorNeckAnnulus (c n) (ε n*A/2) (2*(ρ n*b))
  have hInside : ∀ᶠ n in atTop, MapsTo L (T n) (V.win n) := by
    filter_upwards [V.outer] with n hn z hz
    apply hn
    change dist z (c n) < ρ n
    rw [dist_eq_norm]
    have h := hz.2
    nlinarith [mul_pos (hρ n) (show (0:ℝ) < 1-2*b by linarith)]
  have hGeom : ∀ᶠ n in atTop, ε n*A ≤ ρ n*b := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*A) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const A
    filter_upwards [h0.eventually (Iio_mem_nhds hb.1)] with n hn
    rw [show (ε n/ρ n)*A = (ε n*A)/ρ n by ring] at hn
    nlinarith [(div_lt_iff₀ (hρ n)).1 hn]
  filter_upwards [hInside,hGeom,hMass A hA b hbM,hAnchor b hb.1 hbA] with n hIn hG hSmall hAn
  have hTc : IsCompact (T n) := isCompact_setOf_le_norm_sub_le _ _ _
  have hEqAE : selectedShiftedBubbleDensity u σ shift n
      =ᵐ[volume.restrict (T n)] (localContinuationDensity D' (w n) ∘ L) :=
    ae_restrict_of_forall_mem (μ := volume) hTc.measurableSet
      (fun z hz ↦ V.density n z (hIn hz))
  have hInt : IntegrableOn (localContinuationDensity D' (w n) ∘ L) (T n) :=
    ((selected_shifted_bubble_density_control u σ shift n).1.integrableOn
      (s := T n)).congr hEqAE
  have hMassEq : (∫ z in T n, selectedShiftedBubbleDensity u σ shift n z) =
      ∫ z in T n, localContinuationDensity D' (w n) (L z) := by
    simpa only [Function.comp_def] using integral_congr_ae hEqAE
  have hSmall' : volume.real (T n) +
      (∫ z in T n, localContinuationDensity D' (w n) (L z)) < θ := by
    rw [← hMassEq]
    exact hSmall
  exact hControl (V.isOpen n)
    ((V.localStrip n).trans (inter_subset_right.trans ball_subset_closedBall))
    ((V.smooth n).of_le (by norm_num)) (V.confined n) (V.equation n)
    (mul_pos (hε n) (hA₀.trans_le hA)) hG hIn hAn hInt hSmall'

/-- Strengthen every vacant band of the already chosen original plane
readout. The exact outer mark, widths and selected clock are retained. -/
theorem cylindrical_selected_ordered_plane_vacant_whole_mark
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u σ shift (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ k n, 0 < width k n) (hw₀ : ∀ k, Tendsto (width k) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (hClear : ∀ k, ∀ᶠ n in atTop, ball (c n) (width k n) ⊆ OpenC)
    (Z : InteriorNeckMiddleIndex m → Finset ℂ) {x y : M}
    (R : NativeInteriorOrderedMarkReadout (selectedBubbleWindowMap u σ shift) c width K x y Z)
    (hClean : ∀ (k : Fin m) (τ : ℕ → ℕ) (d : ℕ → ℝ),
      StrictMono τ → (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
      RadialBelow (width k.castSucc ∘ τ) d → RadialBelow d (width k.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ shift (τ (κ n)) z) atTop (𝓝 0)) :
    ∀ (k : Fin m) (U : Set M), U ∈ 𝓝 (R.mark k.succ) →
      ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo (0:ℝ) b₀, ∀ᶠ n in atTop,
        MapsTo (fun z ↦ selectedBubbleWindowMap u σ shift n (L z))
          (interiorNeckAnnulus (c n) (width k.castSucc n*A) (width k.succ n*b)) U := by
  intro k U hU
  have hSucc : k.succ ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1 = 0 at hh
    omega
  obtain ⟨parent,_hPK,hParent,rParent,hrParent,hOut⟩ := R.outer k.succ hSucc
  obtain ⟨V⟩ := native_packed_plane_open_windows_of_selected_graph
    hData hConf hc (hw₀ k.succ) (hClear k.succ)
  exact native_selected_vacant_plane_whole_mark hω D' hK he hei V hc
    (hw k.castSucc) (hw k.succ) (hw₀ k.succ)
    (hRadial _ _ (by change k.val < k.val+1; omega))
    (R.confined k.succ) hParent hrParent hOut (hClean k) hU

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_padded_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_padded_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_whole_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_vacant_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_vacant_whole_mark
