module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerNormalization
import all JainFirst.StripBubble2Separation

/-! A true signed, relatively smaller half-ball yields original
Euclidean-ball concentration, with the original clipped strip density.
The upper edge reflects both the offset and its finite exclusion set. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale
local notation "ι" => sphereProductInclusion (Dart E)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}

def compactBoundaryPhysicalOffset (top : Bool) (z : ℂ) : ℂ :=
  if top then -z else z

theorem compact_boundary_physical_offset_injective (top : Bool) :
    Injective (compactBoundaryPhysicalOffset top) := by
  cases top
  · exact injective_id
  · exact neg_injective

def compactBoundaryPhysicalOffsetEmbedding (top : Bool) : ℂ ↪ ℂ :=
  ⟨compactBoundaryPhysicalOffset top,compact_boundary_physical_offset_injective top⟩

theorem compact_boundary_physical_offset_not_mem
    (top : Bool) {q : ℂ} {F : Finset ℂ} (hq : q ∉ F) :
    compactBoundaryPhysicalOffset top q ∉ F.map (compactBoundaryPhysicalOffsetEmbedding top) := by
  intro h
  obtain ⟨z,hz,he⟩ := Finset.mem_map.1 h
  exact hq ((compact_boundary_physical_offset_injective top he) ▸ hz)

private theorem compact_boundary_signed_offset_affine (top : Bool) (C : ℂ) (d : ℝ) (z : ℂ) :
    aff C (if top then -d else d) z = aff C d (compactBoundaryPhysicalOffset top z) := by
  cases top <;> simp [StableExtraction.planeRescale,compactBoundaryPhysicalOffset,neg_smul]

private theorem compact_boundary_comparable_probe_subset_ball
    (top : Bool) (p : R2) (s : ℝ) (c y : ℂ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    L ⁻¹' originalNeckProbeFootprint (boundarySourceAffine top p) s
      (aff c d '' (HP ∩ closedBall y (r/2))) ⊆
      ball (aff ((s : ℂ) + LInv (boundarySourceAffine top p c)) d
        (compactBoundaryPhysicalOffset top y)) (d*r) := by
  intro z hz
  change L z ∈ (fun q ↦ boundarySourceAffine top p q + (s,0)) ''
    (aff c d '' (HP ∩ closedBall y (r/2))) at hz
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hz
  change boundarySourceAffine top p (aff c d w) + (s,0) = L z at he
  rw [← compact_boundary_comparable_signed_source top p c d s w,
    compact_boundary_signed_offset_affine] at he
  rw [← Complex.equivRealProdCLM.injective he,mem_ball,dist_eq_norm]
  let C := (s : ℂ) + LInv (boundarySourceAffine top p c)
  change ‖(C+d • compactBoundaryPhysicalOffset top w) -
    (C+d • compactBoundaryPhysicalOffset top y)‖ < d*r
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have hle : ‖w-y‖ ≤ r/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw.2
  have hsmall : ‖w-y‖ < r := hle.trans_lt (half_lt_self hr)
  apply mul_lt_mul_of_pos_left _ hd
  cases top
  · exact hsmall
  · simpa only [compactBoundaryPhysicalOffset,ite_true,neg_sub_neg,norm_sub_rev] using hsmall

/-- The measured physical half-ball may be enlarged to an open physical
ball without either inventing energy outside the strip or changing the
shrinking rate. The resulting concentration is still on the same
original strip and the same composed strict subsequence. -/
theorem compact_boundary_smaller_probe_original_ball_charge
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (top : Bool) (p : R2) (s : ℝ) (c y : ℂ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    {η : ℝ}
    (hW : originalNeckProbeFootprint (boundarySourceAffine top p) s
      (aff c d '' (HP ∩ closedBall y (r/2))) ⊆ closedStrip)
    (h : η ≤ ∫ q in originalNeckProbeFootprint (boundarySourceAffine top p) s
      (aff c d '' (HP ∩ closedBall y (r/2))), continuationDensity D u.map q) :
    η ≤ ∫ z in ball (aff ((s : ℂ) + LInv (boundarySourceAffine top p c)) d
      (compactBoundaryPhysicalOffset top y)) (d*r), continuationBubbleComplexDensity u z := by
  let W := originalNeckProbeFootprint (boundarySourceAffine top p) s
    (aff c d '' (HP ∩ closedBall y (r/2)))
  have hNull : W ∩ openStrip =ᵐ[volume] W :=
    (closedStrip_ae_le_openStrip hW).mono fun _ hz ↦ and_iff_left_of_imp hz
  have hE := continuationBubbleComplexDensity_integral u W
  rw [setIntegral_congr_set hNull] at hE
  exact (h.trans_eq hE.symm).trans
    (setIntegral_mono_set (continuationBubbleComplexDensity_integrable u).integrableOn
      (Eventually.of_forall (continuationBubbleComplexDensity_nonneg u))
      ((compact_boundary_comparable_probe_subset_ball top p s c y hd hr).eventuallySubset))

/-- Normalize the genuine original smaller signed charge. Its lens
offset is retained and reflected at the upper edge; later packing still
has to compare this offset with the actual old-chart finite set. -/
theorem compact_normalized_smaller_signed_lens_from_original_charge
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (s : ℕ → ℝ)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (top : Bool) (p : R2) {c y : ℕ → ℂ} {d r : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hCharge : ∀ᶠ n in atTop,
      let W := originalNeckProbeFootprint (boundarySourceAffine top p) (s n)
        (aff (c n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
      W ⊆ closedStrip ∧ η ≤ ∫ z in W, continuationDensity D (u (σ n)).map z) :
    let b n := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
    ∃ (τ : ℕ → ℕ) (c' : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ (∀ n, c' n ∈ StripCompactness.complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c' atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((s (τ n) : ℂ)+c' n-b (τ n))/(d (τ n) : ℂ)) atTop
        (𝓝 (compactBoundaryPhysicalOffset top q)) ∧
      Tendsto (fun n ↦ ε n/d (τ n)) atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘
          compactSelectedPhysicalGraph u (σ ∘ τ) (s ∘ τ) n)
          StripCompactness.complexStrip (c' n)‖ = 1 ∧
        ∀ z ∈ StripCompactness.complexStrip, dist (c' n) z ≤ ε n*R n →
          ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘
            compactSelectedPhysicalGraph u (σ ∘ τ) (s ∘ τ) n)
            StripCompactness.complexStrip z‖ ≤ 2 := by
  dsimp only
  let b n := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
  have hb : Tendsto (fun n ↦ b n - (s n : ℂ)) atTop (𝓝 (LInv p)) := by
    have hC := (Complex.equivRealProdCLM.symm.continuous.tendsto p).comp
      (((boundarySourceAffine_smooth top p).continuous.tendsto' _ _
        (boundarySourceAffine_zero top p)).comp hc)
    refine hC.congr fun n ↦ ?_
    change LInv (boundarySourceAffine top p (c n)) =
      (s n : ℂ) + LInv (boundarySourceAffine top p (c n)) - (s n : ℂ)
    abel
  have hy' : Tendsto (compactBoundaryPhysicalOffset top ∘ y) atTop
      (𝓝 (compactBoundaryPhysicalOffset top q)) := by
    cases top
    · exact hy
    · exact hy.neg
  exact compact_normalized_smaller_lens_from_original_charge u hσ s hCut hNeg hPos hd hb hd₀
    hy' hr₀ hη (hCharge.mono fun n hn ↦
      compact_boundary_smaller_probe_original_ball_charge (u (σ n)) top p (s n) (c n) (y n)
        (hd n) (hr n) hn.1 hn.2)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_smaller_probe_original_ball_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_smaller_probe_original_ball_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_normalized_smaller_signed_lens_from_original_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_normalized_smaller_signed_lens_from_original_charge
