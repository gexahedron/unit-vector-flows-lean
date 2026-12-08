module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOldFootprint
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassBandFootprint
import all JainFirst.StripBubble2Separation
import all JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation

/-! Genuine old points of a signed comparable lens are limits of
the actual original packed affine centres. A fixed trimmed chart at
such a point eventually fits into the corresponding arbitrarily small
normalized ball; charts in the true inner and outer regions use their
actual radial envelopes. These imply the clean tests, not assumptions
that the whole paid area vanished. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

private theorem original_affineFootprint_eq_bubble_footprint (a : ℂ) (r : ℝ) (T : Set ℂ) :
    StripCompactness.affineFootprint a r T = affineFootprint a r T := by
  simp only [StripCompactness.affineFootprint,affineFootprint,Complex.real_smul]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

theorem PhysicalAffinePacking.signedBoundary_fixed_core_old_envelopes
    (P : PhysicalAffinePacking u δ N) (top : Bool) (s : R2) (shift : ℕ → ℝ) (τ : ℕ → ℕ)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (F : Finset ℂ) (hF0 : 0 ∉ F)
    {l u₀ : ℝ} (hlF : ∀ q ∈ F, l ≤ ‖q‖/2) (huF : ∀ q ∈ F, 2*‖q‖ ≤ u₀)
    (α γ : ℕ → ℝ) :
    let B := LInv ∘ boundarySourceAffine top s
    let core (k n : ℕ) :=
      B ⁻¹' ((fun z : ℂ ↦ z + (shift n : ℂ)) ⁻¹' (L ⁻¹' P.covered k (τ n)))
    let oldCentre (i : Fin N) (n : ℕ) :=
      boundarySourceAffineInv top s (L (P.center i (τ n)-(shift n : ℂ)))
    let oldScale (i : Fin N) (n : ℕ) := if top then -P.scale i (τ n) else P.scale i (τ n)
    let old (k : ℕ) (i : Fin N) (n : ℕ) := StripCompactness.affineFootprint
      (oldCentre i n) (oldScale i n) (trimmedBubbleDomain (P.domain i) (P.attachment i) k)
    (∀ k i, (∀ᶠ n in atTop, ∀ z ∈ old k i n, ‖z-c n‖ ≤ α k*ε n) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (oldCentre i n-c n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ oldScale i n/d n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, ∀ z ∈ old k i n, γ k*ρ n ≤ ‖z-c n‖)) →
    ∀ k r, 0 < r → ∀ᶠ n in atTop, ∀ z ∈ core k n,
      ‖z-c n‖ ≤ α k*ε n ∨
      (l*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ u₀*d n ∧
        ∃ w : ℂ, z = planeRescale (c n) (d n) w ∧ ∃ q ∈ F, dist w q < r) ∨
      γ k*ρ n ≤ ‖z-c n‖ := by
  dsimp only
  intro hClass k r hr
  let B := LInv ∘ boundarySourceAffine top s
  let core (n : ℕ) :=
    B ⁻¹' ((fun z : ℂ ↦ z + (shift n : ℂ)) ⁻¹' (L ⁻¹' P.covered k (τ n)))
  let a (i : Fin N) (n : ℕ) := boundarySourceAffineInv top s (L (P.center i (τ n)-(shift n : ℂ)))
  let b (i : Fin N) (n : ℕ) := if top then -P.scale i (τ n) else P.scale i (τ n)
  let T (i : Fin N) := trimmedBubbleDomain (P.domain i) (P.attachment i) k
  have hStep (i : Fin N) : ∀ᶠ n in atTop, ∀ z ∈ StripCompactness.affineFootprint (a i n) (b i n) (T i),
      ‖z-c n‖ ≤ α k*ε n ∨
      (l*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ u₀*d n ∧
        ∃ w : ℂ, z = planeRescale (c n) (d n) w ∧ ∃ q ∈ F, dist w q < r) ∨
      γ k*ρ n ≤ ‖z-c n‖ := by
    rcases hClass k i with hIn | ⟨q,hq,hA,hB⟩ | hOut
    · exact hIn.mono fun n h z hz ↦ Or.inl (h z hz)
    · have hq0 : q ≠ 0 := fun h ↦ hF0 (h ▸ hq)
      have hTc : IsCompact (T i) :=
        trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) k
      have hR := native_old_intrusive_footprint_radial_envelope hq0 hd hTc.isBounded hA hB
      have hNear := affineFootprint_child_subset_eventually hTc.isBounded hA hB hr
      filter_upwards [hR,hNear] with n hn hn' z hz
      have hz' : z ∈ affineFootprint (a i n) (b i n) (T i) := by
        rwa [← original_affineFootprint_eq_bubble_footprint]
      have hNtz := hz'
      rw [affineFootprint_nested_readback (a := c n) (hd n).ne'] at hNtz
      obtain ⟨w,hw,hwz⟩ := hNtz
      refine Or.inr (Or.inl ⟨?_,?_,w,?_,q,hq,mem_ball.1 (hn' hw)⟩)
      · exact (mul_le_mul_of_nonneg_right (hlF q hq) (hd n).le).trans (hn z hz').1
      · exact (hn z hz').2.trans (mul_le_mul_of_nonneg_right (huF q hq) (hd n).le)
      · simpa only [planeRescale,Complex.real_smul] using hwz.symm
    · exact hOut.mono fun n h z hz ↦ Or.inr (Or.inr (h z hz))
  filter_upwards [eventually_all.2 hStep] with n hn z hz
  have hEq : core n = ⋃ i, StripCompactness.affineFootprint (a i n) (b i n) (T i) :=
    P.signedBoundary_fixed_core_affine_readback top s (shift n) k (τ n)
  change z ∈ core n at hz
  rw [hEq] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.1 hz
  exact hn i z hi

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_fixed_core_old_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_fixed_core_old_envelopes
