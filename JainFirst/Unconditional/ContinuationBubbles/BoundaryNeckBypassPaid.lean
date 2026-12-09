module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassNative
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassAttachment
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassPaidFamily
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! On the original physical boundary the old paid cores may intersect
the comparable lens in finitely many points. Clean compact tests and
the two adjacent signed bands are controlled by avoiding only fixed
cores, not their whole growing footprints. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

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

omit [I.Boundaryless] in
theorem boundary_padded_band_source_volume_tends_zero {c : ℕ → ℂ} {κ β : ℕ → ℝ}
    (hβ : ∀ n, 0 ≤ β n) (hβ₀ : Tendsto β atTop (𝓝 0)) (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n ↦ volume.real (boundaryNeckHalfAnnulus (c n) (κ n*a/2) (2*(β n*b)))) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n ↦ (2*(β n*b))^2*Real.pi) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((((hβ₀.mul_const b).const_mul 2).pow 2).mul_const Real.pi)
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hUpper
  intro n
  let T := boundaryNeckHalfAnnulus (c n) (κ n*a/2) (2*(β n*b))
  have hC : T ⊆ closedBall (c n) (2*(β n*b)) := fun z hz ↦ by
    rw [mem_closedBall,dist_eq_norm]
    exact hz.2.2
  refine (measureReal_mono hC measure_closedBall_lt_top.ne).trans_eq ?_
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mul_nonneg (hβ n) hb.le))]
  simp

theorem native_boundary_attachment_through_finite_old_lens_bypass_of_paid_core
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
    {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ᶠ n in atTop,
      MapsTo (boundarySourceAffine upper s) (HP ∩ ball (c n) (μ*ρ n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z))
    (F₀ : Finset ℂ) {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    (hLens : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) →
      (∀ᶠ n in atTop, affineFootprint (c n) (d n) T ⊆ allowed n) ∧
      (∀ m, ∀ᶠ n in atTop, Disjoint (affineFootprint (c n) (d n) T) (core m n)))
    (hInnerGeom : ∀ m, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b))) (core m n)))
    (hOuterGeom : ∀ m, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b))) (core m n)))
    {parent child : ℝ → M} (hPK : MapsTo parent univ K) (hCK : MapsTo child univ K)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (hChild : Tendsto child atTop (𝓝 q))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ v n (boundarySourceAffine upper s (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ v n (boundarySourceAffine upper s (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) :
    p = q := by
  let B := boundarySourceAffine upper s
  have hEx (T : Set ℂ) (hTC : IsCompact T) (hTdom : T ⊆ HP \ (↑F₀ : Set ℂ)) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T (ball 0 1 ∩ B ⁻¹' V n) := by
    obtain ⟨R,hR⟩ := hTC.isBounded.subset_closedBall (0:ℂ)
    let Mx := max R 1
    have hScale : Tendsto (fun n ↦ d n*Mx) atTop (𝓝 0) := by
      simpa only [zero_mul] using hd₀.mul_const Mx
    have hRatio : Tendsto (fun n ↦ (d n/ρ n)*Mx) atTop (𝓝 0) := by
      simpa only [zero_mul] using hO.mul_const Mx
    filter_upwards [hPhysical,hScale.eventually (gt_mem_nhds (half_pos one_pos)),
      hRatio.eventually (gt_mem_nhds hμ),hc.eventually (ball_mem_nhds 0 (half_pos one_pos))] with n hn hsD hr hnC z hz
    have hnC' : ‖c n‖ < 1/2 := mem_ball_zero_iff.1 hnC
    have hMz : ‖z‖ ≤ Mx := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_left _ _)
    have hNorm : ‖d n • z‖ ≤ d n*Mx := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
      exact mul_le_mul_of_nonneg_left hMz (hd n).le
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le (c n) (d n • z)).trans_lt (by linarith)),hn ?_⟩
    refine ⟨?_,?_⟩
    · change 0 ≤ (planeRescale (c n) (d n) z).im
      simp only [planeRescale,add_im,hcR,Complex.smul_im,smul_eq_mul,zero_add]
      exact mul_nonneg (hd n).le (hTdom hz).1
    · rw [mem_ball,dist_eq_norm]
      change ‖c n+d n • z-c n‖ < μ*ρ n
      rw [add_sub_cancel_left]
      rw [show d n/ρ n*Mx = (d n*Mx)/ρ n by ring] at hr
      exact hNorm.trans_lt ((div_lt_iff₀ (hρ n)).1 hr)
  have hVoid (T : Set ℂ) (hTC : IsCompact T) (hTdom : T ⊆ HP \ (↑F₀ : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in affineFootprint (c n) (d n) T,g n z) atTop (𝓝 0) :=
    hPaid.tendsto_test_zero hg₀ (hLens T hTC hTdom).1 (hLens T hTC hTdom).2
  obtain ⟨R,hR⟩ := F₀.finite_toSet.isCompact.isBounded.subset_closedBall (0:ℂ)
  let x : ℂ := ((max R 1 + 1 : ℝ) : ℂ)
  have hxR : x.im = 0 := Complex.ofReal_im _
  have hx : x ∈ HP \ (↑F₀ : Set ℂ) := by
    refine ⟨hxR.ge,?_⟩
    intro hh
    have hNorm := mem_closedBall_zero_iff.1 (hR hh)
    have hpos : 0 ≤ max R 1 + 1 := by linarith [le_max_right R 1]
    simp only [x,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos] at hNorm
    linarith [le_max_left R 1]
  obtain ⟨σ,m,hσ,hm,hmL,hM⟩ := exists_common_native_signed_boundary_neck_bypass_value hf D G hω U hT hL hLC he
    hA hK hUK upper hs hsA hp hV hVA hv hvK hEq hTrace hc hcR hd hd₀ F₀ hx hxR hg hRead hEx hVoid
  have hInner := hPaid.eventually_small_padded_test_family
    (fun a b n ↦ boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b)))
    (boundary_padded_band_source_volume_tends_zero (fun n ↦ (hd n).le) hd₀) hInnerGeom
  have hOuter := hPaid.eventually_small_padded_test_family
    (fun a b n ↦ boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b)))
    (boundary_padded_band_source_volume_tends_zero (fun n ↦ (hρ n).le) hρ₀) hOuterGeom
  apply native_boundary_attachment_through_constant_old_lens hf D G hω U hT hL hLC he hA hK hUK
    upper hs hsA hp hm hq hpL hmL
    (v := v ∘ σ) (V := V ∘ σ) (fun n ↦ hV (σ n)) (fun n ↦ hVA (σ n))
    (fun n ↦ hv (σ n)) (fun n ↦ hvK (σ n)) (fun n ↦ hEq (σ n)) (fun n ↦ hTrace (σ n))
    (hc.comp hσ.tendsto_atTop) (fun n ↦ hcR (σ n))
    (fun n ↦ hε (σ n)) (fun n ↦ hd (σ n)) (fun n ↦ hρ (σ n))
    (hε₀.comp hσ.tendsto_atTop) (hd₀.comp hσ.tendsto_atTop) (hρ₀.comp hσ.tendsto_atTop)
    (hI.comp hσ.tendsto_atTop) (hO.comp hσ.tendsto_atTop)
    hμ (hσ.tendsto_atTop.eventually hPhysical)
    (g := g ∘ σ) (fun n ↦ hg (σ n)) (fun n ↦ hRead (σ n))
    ?_ ?_ F₀ ?_ hPK hCK hParent hChild hrParent
    (fun t ht ↦ (hOut t ht).comp hσ.tendsto_atTop)
    (fun t ht ↦ (hIn t ht).comp hσ.tendsto_atTop)
  · intro θ hθ
    obtain ⟨a₀,b₀,hb,hCut⟩ := hInner θ hθ
    exact ⟨a₀,b₀,hb,fun a ha b hb ↦ hσ.tendsto_atTop.eventually (hCut a ha b hb)⟩
  · intro θ hθ
    obtain ⟨a₀,b₀,hb,hCut⟩ := hOuter θ hθ
    exact ⟨a₀,b₀,hb,fun a ha b hb ↦ hσ.tendsto_atTop.eventually (hCut a ha b hb)⟩
  · intro t ht
    have h := hM (t:ℂ) ⟨(Complex.ofReal_im t).ge,ht⟩
    simpa only [Function.comp_def,planeRescale,Complex.real_smul,Complex.ofReal_mul] using h

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_through_finite_old_lens_bypass_of_paid_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_through_finite_old_lens_bypass_of_paid_core
