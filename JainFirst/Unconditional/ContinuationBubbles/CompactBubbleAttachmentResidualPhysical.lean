module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualBoundary
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximal

/-! A charged probe is a named original real footprint, not a bubble.
Its centres, exact affine frame, relative radius, physical energy and
strict choice are preserved. The already chosen payload pack only
refines on that same choice. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StripCompactness Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

def originalNeckProbeFootprint (A : ℂ → R2) (s : ℝ) (S : Set ℂ) : Set R2 :=
  (fun z ↦ A z + (s,0)) '' S

theorem originalNeckProbeFootprint_subset
    {A : ℂ → R2} (s : ℝ) {S : Set ℂ} (hS : MapsTo A S closedStrip) :
    originalNeckProbeFootprint A s S ⊆ closedStrip := by
  rintro q ⟨z,hz,rfl⟩
  simpa only [closedStrip,mem_ofPred_eq,Prod.snd_add,add_zero] using hS hz

/-- The chart probe is measured exactly over the translated real
physical footprint. The real signed half-turn may be used for `A`. -/
theorem integral_original_neck_probe
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ)
    {A : ℂ → R2} (hA : MeasurePreserving A) (hAe : MeasurableEmbedding A)
    {S : Set ℂ} (hS : MapsTo A S closedStrip) :
    (∫ z in S, selectedShiftedBubbleDensity u σ s n (LInv (A z))) =
      ∫ p in originalNeckProbeFootprint A (s n) S, continuationDensity D (u (σ n)).map p := by
  let T : R2 ≃ₜ R2 := Homeomorph.addRight (s n,0)
  let g : ℂ → ℂ := LInv ∘ T ∘ A
  have hM : MeasurePreserving g :=
    Complex.volume_preserving_equiv_real_prod.symm.comp
      ((measurePreserving_add_right volume (s n,0)).comp hA)
  have hg : MeasurableEmbedding g :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp (T.measurableEmbedding.comp hAe)
  let Q := originalNeckProbeFootprint A (s n) S
  have hpre : L ⁻¹' Q = g '' S := by
    ext q
    constructor
    · rintro ⟨z,hz,heq⟩
      refine ⟨z,hz,?_⟩
      change LInv (A z + (s n,0)) = q
      change A z + (s n,0) = L q at heq
      rw [heq,Complex.equivRealProdCLM.symm_apply_apply]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z,hz,?_⟩
      exact (Complex.equivRealProdCLM.apply_symm_apply (A z + (s n,0))).symm
  have hNull : Q ∩ openStrip =ᵐ[volume] Q :=
    (closedStrip_ae_le_openStrip (originalNeckProbeFootprint_subset (s n) hS)).mono
      fun q hq ↦ and_iff_left_of_imp hq
  have hRead := continuationBubbleComplexDensity_integral (u (σ n)) Q
  rw [hpre,setIntegral_congr_set hNull] at hRead
  rw [← hRead,hM.setIntegral_image_emb hg]
  apply integral_congr_ae
  filter_upwards with z
  have hEq : LInv (A z + (s n,0)) = LInv (A z) + (s n : ℂ) := by
    rw [map_add]
    congr 1
  exact congrArg (continuationBubbleComplexDensity (u (σ n))) hEq.symm

/-- A residual probe retains, without normalization, the original
annular centre and the exact measured ball or signed half-ball. -/
def OriginalSelectedNeckCharge
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (A : ℂ → R2)
    (annulus : ℂ → ℝ → ℝ → Set ℂ) (probe : ℂ → ℂ → Set ℂ)
    (c : ℕ → ℂ) (ε ρ : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ δ > 0, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℕ → ℂ,
    (∀ n, z n ∈ annulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b))) ∧
    ∀ᶠ n in atTop,
      let Q := originalNeckProbeFootprint A (s (τ n)) (probe (c (τ n)) (z n))
      Q ⊆ closedStrip ∧ δ ≤ ∫ x in Q, continuationDensity D (u ((σ ∘ τ) n)).map x

/-- Read back the positive lower bound in the native real strip, for
either the full interior ball or the exact signed half-ball. -/
theorem original_selected_neck_charge_of_complex
    (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {A : ℂ → R2}
    (hA : MeasurePreserving A) (hAe : MeasurableEmbedding A)
    {annulus : ℂ → ℝ → ℝ → Set ℂ} {probe : ℂ → ℂ → Set ℂ}
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ annulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b)))
    (hS : ∀ᶠ n in atTop, MapsTo A (probe (c (τ n)) (z n)) closedStrip)
    (hMass : ∀ n, δ ≤ ∫ q in probe (c (τ n)) (z n),
      selectedShiftedBubbleDensity u (σ ∘ τ) (s ∘ τ) n (LInv (A q))) :
    OriginalSelectedNeckCharge u σ s A annulus probe c ε ρ a b := by
  refine ⟨δ,hδ,τ,hτ,z,hz,?_⟩
  filter_upwards [hS] with n hn
  exact ⟨originalNeckProbeFootprint_subset (s (τ n)) hn,
    (hMass n).trans_eq (integral_original_neck_probe u (σ ∘ τ) (s ∘ τ) n hA hAe hn)⟩

variable {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {g : FrozenPayloadRootGap D' p lo hi K} {P : PhysicalAffinePacking u g.η N}
  {Q₀ : FrozenPayloadPackingOn D' p lo hi K P₀}
  {Q : FrozenPayloadPackingOn D' p lo hi K P}

/-- Take a real charge without altering the old packed maps or marks.
The same strict subsequence carries the maximal payload pack, every
retained seed, and the charged physical probe. No new charge counts
towards the packing before a compatible new limit is proved. -/
theorem original_selected_neck_charge_refines_maximal
    (R : FrozenPayloadPackingRetains Q₀ Q) (hMax : FrozenPayloadPackingCardMaximal Q₀ g N)
    {s : ℕ → ℝ} {A : ℂ → R2} {annulus : ℂ → ℝ → ℝ → Set ℂ} {probe : ℂ → ℂ → Set ℂ}
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} {a b : ℝ}
    (h : OriginalSelectedNeckCharge u P.subsequence s A annulus probe c ε ρ a b) :
    ∃ δ > 0, ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ), ∃ z : ℕ → ℂ,
      Nonempty (FrozenPayloadPackingRetains Q₀ (Q.refineOriginal τ hτ)) ∧
      FrozenPayloadPackingCardMaximal Q₀ g N ∧
      (∀ n, z n ∈ annulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b))) ∧
      ∀ᶠ n in atTop,
        let S := originalNeckProbeFootprint A (s (τ n)) (probe (c (τ n)) (z n))
        S ⊆ closedStrip ∧ δ ≤ ∫ x in S, continuationDensity D (u ((P.refineOriginal τ hτ).subsequence n)).map x := by
  obtain ⟨δ,hδ,τ,hτ,z,hz,hArea⟩ := h
  exact ⟨δ,hδ,τ,hτ,z,⟨R.refineOriginal τ hτ⟩,hMax,hz,hArea⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.originalNeckProbeFootprint_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.originalNeckProbeFootprint_subset

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.integral_original_neck_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.integral_original_neck_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_selected_neck_charge_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_selected_neck_charge_of_complex

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_selected_neck_charge_refines_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_selected_neck_charge_refines_maximal
