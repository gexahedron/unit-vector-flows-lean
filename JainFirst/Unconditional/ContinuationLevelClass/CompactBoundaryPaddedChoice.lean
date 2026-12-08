module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualBoundary
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniformDiagonal

/-! For either literal compact fixed edge, arbitrary prescribed
padded half-annulus mass is small at deep fixed cuts, or an actual
strict intermediate probe carries positive original physical energy.
Equality of attaching values is not used as a shortcut. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 12000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}


theorem compact_selected_signed_padded_mass_or_strict_original_charge
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool) (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x : X}
    (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → X} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (boundarySourceAffine upper p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    {θ : ℝ} (hθ : 0 < θ) :
    (∃ A > 0, ∃ B > 0, ∀ a ≥ A, ∀ b ∈ Ioo 0 B, ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
      let Q := originalNeckProbeFootprint (boundarySourceAffine upper p) (s n) T
      Q ⊆ closedStrip ∧ volume.real T + (∫ q in Q, continuationDensity D (u (σ n)).map q) < θ) ∨
    ∃ δ > 0, ∃ (τ : ℕ → ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ),
      StrictMono τ ∧ Tendsto z atTop (𝓝 0) ∧ (∀ n, d n = ‖z n-c (τ n)‖ ∧ 0 < d n ∧ z n ∈ HP) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let Q := originalNeckProbeFootprint (boundarySourceAffine upper p) (s (τ n))
          (boundaryNeckProbe (c (τ n)) (z n))
        Q ⊆ closedStrip ∧ δ ≤ ∫ q in Q, continuationDensity D (u ((σ ∘ τ) n)).map q := by
  classical
  let B := boundarySourceAffine upper p
  let e := compactNeckEuclideanReadback (E := E)
  let w := selectedBubbleWindowMap u σ s
  obtain ⟨η,hη,δ,hδ,hAlt⟩ := compact_selected_boundary_padded_mass_or_probe
    u σ s D' upper hBrane hp hData hx hθ
  have hE := (compact_neck_euclidean_smoothEmbedding (E := E)).contMDiff.continuous
  have hPx : Continuous (fun v : X ↦ e (p,v)) := hE.comp (continuous_const.prodMk continuous_id)
  have hParF := ((hPx.tendsto x).comp hParent).eventually (ball_mem_nhds (e (p,x)) hη)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhdsWithin_iff.1 hParF
  let b₀ := min r rParent / 2
  have hb₀ : 0 < b₀ := half_pos (lt_min hr hrParent)
  have hb₀r : b₀ < r := by dsimp [b₀]; linarith [min_le_left r rParent]
  have hb₀1 : b₀ < rParent := by dsimp [b₀]; linarith [min_le_right r rParent]
  have hAnch (t : ℝ) (ht : 0 < t) (htb : t ≤ b₀) :
      ∀ᶠ n in atTop, dist (e (B (c n + ((ρ n*t : ℝ) : ℂ)),w n (B (c n + ((ρ n*t : ℝ) : ℂ)))))
        (e (p,x)) < η := by
    have hPos : t ∈ Ioo (0 : ℝ) rParent := ⟨ht,htb.trans_lt hb₀1⟩
    have hNear : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      exact htb.trans_lt hb₀r
    have hu := hrV ⟨hNear,ht⟩
    have hRad : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h := hρ₀.mul_const t
      rw [zero_mul] at h
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
    have hSum : Tendsto (fun n ↦ c n + ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [add_zero] using hc.add hRad
    have hPosLim : Tendsto (fun n ↦ B (c n + ((ρ n*t : ℝ) : ℂ))) atTop (𝓝 p) := by
      simpa only [Function.comp_def,add_zero,B,boundarySourceAffine_zero] using
        ((boundarySourceAffine_smooth upper p).continuous.tendsto (0 : ℂ)).comp hSum
    have hG := (hE.tendsto (p,parent t)).comp (hPosLim.prodMk_nhds (hOut t hPos))
    have hball : e (p,parent t) ∈ ball (e (p,x)) η := hu
    exact hG.eventually (isOpen_ball.mem_nhds hball)
  let f (n : ℕ) (q : ℂ) := selectedShiftedBubbleDensity u σ s n (LInv (B q))

  let Small (a b : ℝ) (n : ℕ) :=
    compactSelectedBoundaryPaddedMass u σ s upper p n (c n) (ε n) (ρ n) a b < θ
  by_cases hPadded : ∃ a₀ > 0, ∃ b₁ > 0, ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₁, ∀ᶠ n in atTop, Small a b n
  · obtain ⟨a₀,ha₀,b₁,hb₁,hT⟩ := hPadded
    refine Or.inl ⟨a₀,ha₀,b₁,hb₁,fun a ha b hb ↦ ?_⟩
    have hR : Tendsto (fun n ↦ ‖c n‖+2*(ρ n*b)) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul,mul_zero,zero_add] using
        hc.norm.add ((hρ₀.mul_const b).const_mul 2)
    filter_upwards [hT a ha b hb,hR.eventually (Iio_mem_nhds zero_lt_one)] with n hN hSize
    let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    change ‖c n‖+2*(ρ n*b) < 1 at hSize
    have hStrip : MapsTo B T closedStrip := by
      intro z hz
      apply boundarySourceAffine_mem_strip upper hp le_rfl
      refine ⟨hz.1,mem_ball_zero_iff.2 ?_⟩
      have hh : ‖z‖ ≤ ‖z-c n‖+‖c n‖ := by
        calc
          ‖z‖ = ‖(z-c n)+c n‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hP := hz.2.2
      linarith only [hh,hP,hSize]
    have hI := integral_original_neck_probe u σ s n (A := B)
      (measurePreserving_boundarySourceAffine upper p) (measurableEmbedding_boundarySourceAffine upper p) hStrip
    have hNorm : volume.real T + (∫ z in T,f n z) < θ := hN
    rw [show (∫ z in T,f n z) = ∫ q in originalNeckProbeFootprint B (s n) T,
        continuationDensity D (u (σ n)).map q from hI] at hNorm
    exact ⟨originalNeckProbeFootprint_subset (s n) hStrip,hNorm⟩
  have hF (k : ℕ) : ∃ᶠ n in atTop, ∃ z ∈ boundaryNeckHalfAnnulus (c n) (((k:ℝ)+1)*ε n)
      (b₀*ρ n/((k:ℝ)+1)), δ ≤ ∫ q in boundaryNeckProbe (c n) z, f n q := by
    let M : ℝ := (k:ℝ)+1
    let A : ℝ := 2*M
    let V : ℝ := b₀/(2*M)
    have hM : 0 < M := by dsimp only [M]; positivity
    have hM₁ : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hA : 0 < A := mul_pos two_pos hM
    have hV : 0 < V := div_pos hb₀ hA
    have hBad : ∃ a ≥ A, ∃ b ∈ Ioo 0 V, ¬ ∀ᶠ n in atTop, Small a b n := by
      by_contra h
      apply hPadded
      refine ⟨A,hA,V,hV,fun a ha b hb ↦ ?_⟩
      by_contra h'
      exact h ⟨a,ha,b,hb,h'⟩
    obtain ⟨a,ha,b,hb,hBadN⟩ := hBad
    have hbW : 2*b ≤ b₀ := by
      have heq : 2*V = b₀/M := by dsimp only [V]; field_simp [hM.ne']
      have hBV := mul_le_mul_of_nonneg_left hb.2.le (show 0 ≤ (2:ℝ) by norm_num)
      rw [heq] at hBV
      exact hBV.trans (div_le_self hb₀.le hM₁)
    rcases hAlt hc hε hρ hρ₀ hRatio hReal (hA.trans_le ha) hb.1
      (hAnch (2*b) (mul_pos two_pos hb.1) hbW) with hDone | ⟨κ,hκ,z,hz⟩
    · exact (hBadN hDone).elim
    apply hκ.tendsto_atTop.frequently
    refine (Eventually.of_forall fun n ↦ ?_).frequently
    refine ⟨z n,?_,?_⟩
    · have hLo : M*ε (κ n) ≤ ε (κ n)*a/2 := by
        calc
          M*ε (κ n) = ε (κ n)*A/2 := by dsimp only [A]; ring
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha (hε (κ n)).le) (by norm_num)
      have hHi : 2*(ρ (κ n)*b) ≤ b₀*ρ (κ n)/M := by
        calc
          2*(ρ (κ n)*b) ≤ 2*(ρ (κ n)*V) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb.2.le (hρ (κ n)).le) (by norm_num)
          _ = _ := by dsimp only [V]; field_simp [hM.ne']
      exact ⟨(hz n).1.1,hLo.trans (hz n).1.2.1,(hz n).1.2.2.trans hHi⟩
    · simpa only [f,B,selectedShiftedBubbleDensity,Function.comp_apply] using (hz n).2.2
  obtain ⟨τ,z,hτ,hz,hd,hd₀,hSmall,hLarge,hPay⟩ :=
    exists_strict_diagonal_intermediate_boundary_neck_probe hε hρ hρ₀ hc hb₀
      (f := f) (R := fun _ _ ↦ True) (fun _ ↦ Eventually.of_forall fun _ ↦ trivial) hF
  let d (n : ℕ) := ‖z n-c (τ n)‖
  refine Or.inr ⟨δ,hδ,τ,z,d,hτ,hz,fun n ↦ ⟨rfl,hd n,(hPay n).2.1⟩,hd₀,hSmall,hLarge,?_⟩
  have hWide : ∀ᶠ n in atTop, ‖z n‖ + d n/2 < 1 := by
    have h := hz.norm.add (hd₀.div_const 2)
    rw [norm_zero,zero_div,zero_add] at h
    exact h.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hWide] with n hn
  let S := boundaryNeckProbe (c (τ n)) (z n)
  have hStrip : MapsTo B S closedStrip := by
    intro q hq
    have hQ : ‖q‖ < 1 := by
      have hb : ‖q-z n‖ ≤ d n/2 := by simpa only [mem_closedBall,dist_eq_norm,d] using hq.2
      have htri : ‖q‖ ≤ ‖q-z n‖ + ‖z n‖ := by
        calc
          ‖q‖ = ‖(q-z n)+z n‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    exact boundarySourceAffine_mem_strip upper hp le_rfl ⟨hq.1,by simpa only [mem_ball,dist_zero_right] using hQ⟩
  have hMass := (hPay n).2.2
  have hI := integral_original_neck_probe u σ s (τ n) (A := B) (measurePreserving_boundarySourceAffine upper p)
    (measurableEmbedding_boundarySourceAffine upper p) hStrip
  exact ⟨originalNeckProbeFootprint_subset (s (τ n)) hStrip,hI ▸ hMass⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_signed_padded_mass_or_strict_original_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_signed_padded_mass_or_strict_original_charge
