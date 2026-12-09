module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualBoundary
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniformDiagonal

/-! Compact wall no-neck estimates on the actual original signed
strip: a mismatch forces a strictly intermediate charged half-ball.
The cuts are diagonalized with a single positive charge independent
of both cuts, not an existential charge from a different local proof. The actual outer rays
need only exist up to a positive cutoff and the inner rays only beyond a
finite cutoff; the original affine centre does not move. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- With real-axis marked values at the actual inner and outer scales,
either the values match or their difference forces original positive
mass at a true intermediate signed scale. No vanishing total residual
on the entire contaminated annulus is assumed. -/
theorem compact_selected_boundary_mark_or_strict_diagonal_charge_flexible
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool) (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x y : X}
    (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (boundarySourceAffine upper p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
      (boundarySourceAffine upper p (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) :
    x = y ∨ ∃ δ > 0, ∃ (τ : ℕ → ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ),
      StrictMono τ ∧ Tendsto z atTop (𝓝 0) ∧ (∀ n, d n = ‖z n-c (τ n)‖ ∧ 0 < d n ∧ z n ∈ HP) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let Q := originalNeckProbeFootprint (boundarySourceAffine upper p) (s (τ n))
          (boundaryNeckProbe (c (τ n)) (z n))
        Q ⊆ closedStrip ∧ δ ≤ ∫ q in Q, continuationDensity D (u ((σ ∘ τ) n)).map q := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  let B := boundarySourceAffine upper p
  let e := compactNeckEuclideanReadback (E := E)
  let w := selectedBubbleWindowMap u σ s
  obtain ⟨η₁,hη₁,θ,hθ,hMatch⟩ := exists_compact_selected_boundary_neck_attachment
    u σ s D' upper hBrane hp hData hx
  obtain ⟨η₂,hη₂,δ,hδ,hAlt⟩ := compact_selected_boundary_padded_mass_or_probe
    u σ s D' upper hBrane hp hData hx hθ
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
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
  have hF (k : ℕ) : ∃ᶠ n in atTop, ∃ z ∈ boundaryNeckHalfAnnulus (c n) (((k:ℝ)+1)*ε n)
      (b₀*ρ n/((k:ℝ)+1)), δ ≤ ∫ q in boundaryNeckProbe (c n) z, f n q := by
    let a : ℝ := 2*((k:ℝ)+1)+max rChild 0
    let b : ℝ := b₀/(2*((k:ℝ)+1))
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hChildCut : rChild ≤ 2*a := by
      dsimp [a]
      linarith [le_max_left rChild 0, Nat.cast_nonneg (α := ℝ) k]
    have hB : 2*b ≤ b₀ := by
      dsimp [b]
      have hKN : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hC : b₀/((k:ℝ)+1) ≤ b₀ := div_le_self hb₀.le hKN
      rw [show 2*(b₀/(2*((k:ℝ)+1))) = b₀/((k:ℝ)+1) by
        field_simp [show ((k:ℝ)+1) ≠ 0 by positivity]]
      exact hC
    have hB' : b ≤ b₀ := by linarith
    have hOne := (hAnch b hb hB').mono fun _ hn ↦ hn.trans_le (min_le_left η₁ η₂)
    have hTwo := (hAnch (2*b) (by positivity) hB).mono fun _ hn ↦ hn.trans_le (min_le_right η₁ η₂)
    rcases hAlt hc hε hρ hρ₀ hRatio hReal ha hb hTwo with hSmall | ⟨κ,hκ,z,hz⟩
    · exact False.elim (hxy (hMatch hc hε hρ hε₀ hρ₀ hRatio hReal ha hb hSmall hOne hParent hChild
        (fun t ht ↦ hOut t ⟨ht.1,by linarith [ht.2,hB,hb₀1]⟩)
        (fun R hR ↦ hIn R (hChildCut.trans hR))))
    · apply hκ.tendsto_atTop.frequently
      refine (Eventually.of_forall fun n ↦ ?_).frequently
      refine ⟨z n,?_,?_⟩
      · have hLow : ((k:ℝ)+1)*ε (κ n) ≤ ε (κ n)*a/2 := by
          calc
            ((k:ℝ)+1)*ε (κ n) = ε (κ n)*(2*((k:ℝ)+1))/2 := by ring
            _ ≤ ε (κ n)*a/2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right rChild 0))
                (hε (κ n)).le) (by norm_num)
        have hHigh : 2*(ρ (κ n)*b) = b₀*ρ (κ n)/((k:ℝ)+1) := by
          dsimp [b]
          field_simp [show ((k:ℝ)+1) ≠ 0 by positivity]
        have hZ := (hz n).1
        rw [hHigh] at hZ
        exact ⟨hZ.1,hLow.trans hZ.2.1,hZ.2.2⟩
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_mark_or_strict_diagonal_charge_flexible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_mark_or_strict_diagonal_charge_flexible
