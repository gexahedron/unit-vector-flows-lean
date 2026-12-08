module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection

/-! The finite signed clearance exclusions are the genuine original
occupied centres. At this width the displacement is exactly the
signed normal clearance, not zero. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- A finite genuine exclusion set on a single common original clock
at the original sphere's *true* clearance lens. The smaller native
charge can be read back at a literal offset outside the unprojected
exclusion set. -/
theorem PhysicalAffinePacking.exists_original_mixed_root_clearance_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0) (shift : ℕ → ℝ)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0)) :
    let b n := compactSignedNeckCenter top q (P.center inner n - (shift n:ℂ))
    let l := if top then Complex.I else -Complex.I
    ∃ (τ : ℕ → ℕ) (F₀ F : Finset ℂ), StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (0 : ℂ) ∈ F₀ ∧ (F : Set ℂ) ⊆ HP ∧ (0 : ℂ) ∈ F ∧
      Tendsto (fun n ↦ (originalMovingRootProjectedCentre top q shift (P.center inner) (τ n) -
        P.center inner (τ n))/(d (τ n):ℂ)) atTop (𝓝 l) ∧
      (∀ site ∈ HP \ (F : Set ℂ), l+compactBoundaryPhysicalOffset top site ∉ F₀) ∧
      (∀ T, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      ∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ n))
          (planeRescale (b (τ n)) (d (τ n)) '' T))
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  let l := if top then Complex.I else -Complex.I
  have hRatio : Tendsto (fun n ↦ d n/d n) atTop (𝓝 (1:ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    exact (div_self (hd n).ne').symm
  have hD : Tendsto (fun n ↦ (originalMovingRootProjectedCentre top q shift (P.center inner) n -
      P.center inner n)/(d n:ℂ)) atTop (𝓝 l) := by
    simpa only [l,Complex.ofReal_one,mul_one] using
      original_moving_root_projected_centre_drift top q hq shift (P.center inner) hd hClear hRatio
  obtain ⟨τ,F₀,F,hτ,hOrigin,h0,hF,hF0,hOff,hOld,hSigned⟩ :=
    P.exists_original_moving_root_signed_clock_fences inner hRoot top q shift (fun _ : Unit ↦ d)
      (fun _ ↦ hd) (fun _ ↦ hInner) (fun _ ↦ l) (fun _ ↦ hD)
  refine ⟨τ,F₀ (),F (),hτ,hOrigin,h0 (),hF (),hF0 (),hD.comp hτ.tendsto_atTop,
    ?_,hOld (),hSigned ()⟩
  intro site hs
  rw [add_comm]
  exact hOff () site hs.1 hs.2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences
