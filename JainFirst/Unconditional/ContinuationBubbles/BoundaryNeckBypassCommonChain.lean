module


public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCommon
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassSingleBand
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonTransfer
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands

/-! A finite ordered collection of occupied signed edge scales is read
on one actual selected subsequence. Each true gap has separate paid
original tests and is joined using the true Lagrangian-boundary estimate;
no contiguous neck containing the paid old bubbles is declared empty. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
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

/-- The nonterminal occupied widths of the finite boundary radial chain. -/
def SignedBoundaryNeckMiddleIndex (m : ℕ) :=
  {i : Fin (m+1) // i ≠ 0 ∧ i ≠ Fin.last m}

instance (m : ℕ) : Finite (SignedBoundaryNeckMiddleIndex m) :=
  inferInstanceAs (Finite {i : Fin (m+1) // i ≠ 0 ∧ i ≠ Fin.last m})

theorem exists_native_signed_boundary_paid_radial_mark_chain
    {m : ℕ} (hm : 0 < m) {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic) (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p q : M} (hp : p ∈ K) (hq : q ∈ K) (hpL : G.symm (s,p) ∈ range j)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V n))
    (hvK : ∀ n, MapsTo (v n) (closedStrip ∩ V n) K)
    (hEq : ∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D (v n) z)
    (hTrace : ∀ n z, z ∈ V n → z.2 = s.2 → G.symm (z,v n z) ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0)) (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop, MapsTo (boundarySourceAffine upper s)
      (HP ∩ ball (c n) (μ*w (Fin.last m) n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z))
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ} (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    (F : SignedBoundaryNeckMiddleIndex m → Finset ℂ)
    (hClean : ∀ i T, IsCompact T → T ⊆ HP \ (↑(F i) : Set ℂ) →
      (∀ᶠ n in atTop, StripCompactness.affineFootprint (c n) (w i.1 n) T ⊆ allowed n) ∧
      (∀ k, ∀ᶠ n in atTop, Disjoint (StripCompactness.affineFootprint (c n) (w i.1 n) T) (core k n)))
    (hBands : ∀ (i : Fin m) k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (w i.castSucc n*a/2) (2*(w i.succ n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (w i.castSucc n*a/2) (2*(w i.succ n*b)))
        (core k n)))
    {parent child : ℝ → M} (hPK : MapsTo parent univ K) (hCK : MapsTo child univ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ v n
      (boundarySourceAffine upper s (c n + ((w (Fin.last m) n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto (fun n ↦ v n
      (boundarySourceAffine upper s (c n + ((w 0 n*R:ℝ):ℂ)))) atTop (𝓝 (child R))) :
    let B := boundarySourceAffine upper s
    ∃ (τ : ℕ → ℕ) (mark : Fin (m+1) → M), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      mark 0 = q ∧ mark (Fin.last m) = p ∧ (∀ i, mark i ∈ K) ∧
      (∀ i, i ≠ 0 → G.symm (s,mark i) ∈ range j) ∧
      (∀ (i : SignedBoundaryNeckMiddleIndex m) z, z ∈ HP \ (↑(F i) : Set ℂ) →
        Tendsto (fun n ↦ v (τ n) (B (planeRescale (c (τ n)) (w i.1 (τ n)) z))) atTop (𝓝 (mark i.1))) ∧
      (∀ i : Fin m, mark i.castSucc = mark i.succ) ∧ p = q := by
  classical
  dsimp only
  let B := boundarySourceAffine upper s
  let _ : Fintype (SignedBoundaryNeckMiddleIndex m) := Fintype.ofFinite _
  have hEndNe : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro heq
    have hz : 0 = m := congrArg Fin.val heq
    omega
  have hSlope (i : SignedBoundaryNeckMiddleIndex m) : RadialBelow (w i.1) (w (Fin.last m)) :=
    hRadial _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2)
  have hEx (i : SignedBoundaryNeckMiddleIndex m) (T : Set ℂ) (hTC : IsCompact T)
      (hTdom : T ⊆ HP \ (↑(F i) : Set ℂ)) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (w i.1 n)) T (ball 0 1 ∩ B ⁻¹' V n) := by
    obtain ⟨R,hR⟩ := hTC.isBounded.subset_closedBall (0:ℂ)
    let Mx := max R 1
    have hScale : Tendsto (fun n ↦ w i.1 n*Mx) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hw₀ i.1).mul_const Mx
    have hRatio : Tendsto (fun n ↦ (w i.1 n/w (Fin.last m) n)*Mx) atTop (𝓝 0) := by
      have hh : Tendsto (fun n ↦ w i.1 n/w (Fin.last m) n) atTop (𝓝 0) := hSlope i
      simpa only [zero_mul] using hh.mul_const Mx
    filter_upwards [hPhysical,hScale.eventually (gt_mem_nhds (half_pos one_pos)),
      hRatio.eventually (gt_mem_nhds hμ),hc.eventually (ball_mem_nhds 0 (half_pos one_pos))] with n hn hsD hRμ hnC z hz
    have hnC' : ‖c n‖ < 1/2 := mem_ball_zero_iff.1 hnC
    have hMz : ‖z‖ ≤ Mx := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_left _ _)
    have hNorm : ‖w i.1 n • z‖ ≤ w i.1 n*Mx := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw _ _)]
      exact mul_le_mul_of_nonneg_left hMz (hw _ _).le
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le (c n) (w i.1 n • z)).trans_lt (by linarith)),hn ?_⟩
    refine ⟨?_,?_⟩
    · change 0 ≤ (planeRescale (c n) (w i.1 n) z).im
      simp only [planeRescale,add_im,hcR,Complex.smul_im,smul_eq_mul,zero_add]
      exact mul_nonneg (hw _ _).le (hTdom hz).1
    · rw [mem_ball,dist_eq_norm]
      change ‖c n+w i.1 n • z-c n‖ < μ*w (Fin.last m) n
      rw [add_sub_cancel_left]
      rw [show w i.1 n/w (Fin.last m) n*Mx = (w i.1 n*Mx)/w (Fin.last m) n by ring] at hRμ
      exact hNorm.trans_lt ((div_lt_iff₀ (hw _ _)).1 hRμ)
  obtain ⟨τ,Q,hτ,hOriginτ,hQ,hLens⟩ := exists_common_native_signed_boundary_paid_lens_values hOrigin
    hf D G hω U hT hL hLC he hA hK hUK upper hs hsA hp hV hVA hv hvK hEq hTrace
    (fun _ : SignedBoundaryNeckMiddleIndex m ↦ hc) (fun _ ↦ hcR) (fun i ↦ hw i.1) (fun i ↦ hw₀ i.1)
    F hg hg₀ hRead hPaid hEx hClean
  let mark (k : Fin (m+1)) : M :=
    if h0 : k = 0 then q else if hL : k = Fin.last m then p else Q ⟨k,h0,hL⟩
  have hMark0 : mark 0 = q := by simp [mark]
  have hMarkLast : mark (Fin.last m) = p := by simp [mark,hEndNe.symm]
  have hMarkMid (i : SignedBoundaryNeckMiddleIndex m) : mark i.1 = Q i := by
    simp [mark,i.2.1,i.2.2]
  have hMarkK (k : Fin (m+1)) : mark k ∈ K := by
    by_cases h0 : k = 0
    · simpa only [h0,hMark0] using hq
    by_cases hLast : k = Fin.last m
    · simpa only [hLast,hMarkLast] using hp
    exact (hMarkMid ⟨k,h0,hLast⟩).symm ▸ (hQ ⟨k,h0,hLast⟩).1
  have hMarkL (k : Fin (m+1)) (h0 : k ≠ 0) : G.symm (s,mark k) ∈ range j := by
    by_cases hLast : k = Fin.last m
    · simpa only [hLast,hMarkLast] using hpL
    exact (hMarkMid ⟨k,h0,hLast⟩).symm ▸ (hQ ⟨k,h0,hLast⟩).2
  have hGhost (i : SignedBoundaryNeckMiddleIndex m) (t : ℝ) (ht : (t:ℂ) ∉ F i) :
      Tendsto (fun n ↦ v (τ n) (B (c (τ n)+((w i.1 (τ n)*t:ℝ):ℂ)))) atTop (𝓝 (Q i)) := by
    have htH : (t : ℂ) ∈ HP := by change 0 ≤ (t:ℂ).im; simp
    simpa only [planeRescale,Complex.real_smul,Complex.ofReal_mul] using hLens i (t:ℂ) ⟨htH,ht⟩
  have hOuter (k : Fin (m+1)) (hk : k ≠ 0) :
      ∃ f : ℝ → M, MapsTo f univ K ∧ Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (mark k)) ∧
        ∃ b > 0, ∀ t ∈ Ioo 0 b,
          Tendsto (fun n ↦ v (τ n) (B (c (τ n)+((w k (τ n)*t:ℝ):ℂ)))) atTop (𝓝 (f t)) := by
    by_cases hL : k = Fin.last m
    · subst k
      exact ⟨parent,hPK,hMarkLast.symm ▸ hParent,rParent,hrParent,
        fun t ht ↦ (hOut t ht).comp hτ.tendsto_atTop⟩
    · let i : SignedBoundaryNeckMiddleIndex m := ⟨k,hk,hL⟩
      obtain ⟨b,hb,_,_,hSmall,_⟩ := finite_old_lens_clean_positive_real_rays (F i)
      exact ⟨fun _ ↦ Q i,fun _ _ ↦ (hQ i).1,(hMarkMid i).symm ▸ tendsto_const_nhds,b,hb,
        fun t ht ↦ hGhost i t (hSmall t ht)⟩
  have hInner (k : Fin (m+1)) (hk : k ≠ Fin.last m) :
      ∃ f : ℝ → M, MapsTo f univ K ∧ Tendsto f atTop (𝓝 (mark k)) ∧
        ∃ a : ℝ, ∀ t ≥ a,
          Tendsto (fun n ↦ v (τ n) (B (c (τ n)+((w k (τ n)*t:ℝ):ℂ)))) atTop (𝓝 (f t)) := by
    by_cases h0 : k = 0
    · subst k
      exact ⟨child,hCK,hMark0.symm ▸ hChild,rChild,
        fun t ht ↦ (hIn t ht).comp hτ.tendsto_atTop⟩
    · let i : SignedBoundaryNeckMiddleIndex m := ⟨k,h0,hk⟩
      obtain ⟨_,_,a,_,_,hLarge⟩ := finite_old_lens_clean_positive_real_rays (F i)
      exact ⟨fun _ ↦ Q i,fun _ _ ↦ (hQ i).1,(hMarkMid i).symm ▸ tendsto_const_nhds,a,
        fun t ht ↦ hGhost i t (hLarge t ht)⟩
  have hBall (k : Fin (m+1)) : ∀ᶠ n in atTop,
      MapsTo B (HP ∩ ball (c (τ n)) (μ*w k (τ n))) (V (τ n)) := by
    by_cases hk : k = Fin.last m
    · subst k
      exact hτ.tendsto_atTop.eventually hPhysical
    · have hRatio := hRadial k (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) hk)
      have hLt : ∀ᶠ n in atTop, w k n < w (Fin.last m) n := by
        filter_upwards [hRatio.eventually (Iio_mem_nhds one_pos)] with n hn
        change w k n/w (Fin.last m) n < 1 at hn
        simpa only [one_mul] using (div_lt_iff₀ (hw _ n)).1 hn
      filter_upwards [hτ.tendsto_atTop.eventually hPhysical,hτ.tendsto_atTop.eventually hLt] with n hN hL
      exact hN.mono_left (inter_subset_inter_right _ (ball_subset_ball (mul_le_mul_of_nonneg_left hL.le hμ.le)))
  have hEdge (i : Fin m) : mark i.castSucc = mark i.succ := by
    have h0 : i.succ ≠ 0 := Fin.succ_ne_zero _
    have hNotLast : i.castSucc ≠ Fin.last m := by
      intro heq
      have he := congrArg Fin.val heq
      change i.val = m at he
      omega
    obtain ⟨f,hfK,hfLim,b,hb,hfRay⟩ := hOuter i.succ h0
    obtain ⟨f',hf'K,hf',a,hf'Ray⟩ := hInner i.castSucc hNotLast
    have hShapeτ (k : ℕ) :
        ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
          (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c (τ n)) (w i.castSucc (τ n)*a/2)
            (2*(w i.succ (τ n)*b)) ⊆ allowed (τ n)) ∧
          (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c (τ n)) (w i.castSucc (τ n)*a/2)
            (2*(w i.succ (τ n)*b))) (core k (τ n))) := by
      obtain ⟨a₀,b₀,hb₀,hCuts⟩ := hBands i k
      exact ⟨a₀,b₀,hb₀,fun a ha b hb ↦
        ⟨hτ.tendsto_atTop.eventually (hCuts a ha b hb).1,hτ.tendsto_atTop.eventually (hCuts a ha b hb).2⟩⟩
    exact (native_signed_boundary_attachment_across_paid_band hf D G hω U hT hL hLC he hA hK hUK
      upper hs hsA (hMarkK i.succ) (hMarkK i.castSucc) (hMarkL i.succ h0)
      (v := v ∘ τ) (V := V ∘ τ) (fun n ↦ hV (τ n)) (fun n ↦ hVA (τ n))
      (fun n ↦ hv (τ n)) (fun n ↦ hvK (τ n)) (fun n ↦ hEq (τ n)) (fun n ↦ hTrace (τ n))
      (c := c ∘ τ) (hc.comp hτ.tendsto_atTop) (fun n ↦ hcR (τ n))
      (ε := w i.castSucc ∘ τ) (ρ := w i.succ ∘ τ) (fun n ↦ hw i.castSucc (τ n))
      (fun n ↦ hw i.succ (τ n)) ((hw₀ i.castSucc).comp hτ.tendsto_atTop)
      ((hw₀ i.succ).comp hτ.tendsto_atTop) ((hRadial _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).comp hτ.tendsto_atTop)
      hμ (hBall i.succ) (g := g ∘ τ) (fun n ↦ hg (τ n)) (fun n ↦ hRead (τ n))
      (hPaid.refine hτ) hShapeτ hfK hf'K hfLim hf' hb hfRay hf'Ray).symm
  have hMarks (k : Fin (m+1)) : mark k = mark 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hEdge k).symm.trans ih
  have hPQ := hMarks (Fin.last m)
  rw [hMarkLast,hMark0] at hPQ
  exact ⟨τ,mark,hτ,hOriginτ,hMark0,hMarkLast,hMarkK,hMarkL,
    fun i z hz ↦ (hMarkMid i).symm ▸ hLens i z hz,hEdge,hPQ⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_signed_boundary_paid_radial_mark_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_signed_boundary_paid_radial_mark_chain
