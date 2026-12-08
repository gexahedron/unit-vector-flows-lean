module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedSignedTests

/-! The exact maximality test adapter for the signed original root.
The labels, original clock and full preexisting packing stay unchanged;
only the tested compact lens is moved to the real source footprint. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}

/-- The fixed signed native test needed from actual maximality,
retaining both exception sets and literal relative projection drift. -/
def OriginalMovingRootBoundaryCompactMassExclusion (P : PhysicalAffinePacking u η N)
    (inner : Fin N) (a : ℕ → ℝ) (top : Bool) (q : R2) : Prop :=
  ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (d : ℕ → ℝ),
    (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun n ↦ P.scale inner (ν n)/d n) atTop (𝓝 0) →
    (∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (ν n)-P.center j (ν n))/(P.scale j (ν n):ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner (ν n)/P.scale j (ν n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j (ν n)) atTop (𝓝 0)) →
    Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q a (P.center inner) (ν n)-P.center inner (ν n))/(d n:ℂ)) atTop (𝓝 0) →
    ∀ (F₀ F : Finset ℂ), (F : Set ℂ) ⊆ HP →
    (∀ z ∈ HP \ (F : Set ℂ), compactBoundaryPhysicalOffset top z ∉ F₀) →
    (∀ T : Set ℂ, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (ν n)) (d n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (ν n) m)) →
    ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (F : Set ℂ) →
      let b n := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
      let Q (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (a (ν n))
        (planeRescale (b (ν n)) (d n) '' T)
      (∀ᶠ n in atTop,Q n ⊆ closedStrip) ∧ Tendsto (fun n ↦
        ∫ z in Q n,continuationDensity D (u (P.subsequence (ν n))).map z) atTop (𝓝 0)

theorem OriginalMovingRootOrderedBands.boundary_compact_tests_of_mass_exclusion
    {ε ρ : ℕ → ℝ} (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hε : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (top : Bool) (hEdge : hShape.edge = some top) (q : R2)
    (hq : q.2 = if top then 1 else 0) (a : ℕ → ℝ)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner a top q) :
    let b n := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(B.signed_exception top i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select n))
        (planeRescale (b (B.select n)) (B.width i.1 n) '' T),
        continuationDensity D (u (P.subsequence (B.select n))).map z) atTop (𝓝 0)) ∧
    ∀ (i : Fin B.m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (B.width i.castSucc ∘ τ) d → RadialBelow d (B.width i.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W n := originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select (τ (κ n))))
          (planeRescale (b (B.select (τ (κ n)))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop,W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n,continuationDensity D (u (P.subsequence (B.select (τ (κ n))))).map z) atTop (𝓝 0) := by
  dsimp only
  have hDrift (ν : ℕ → ℕ) (hν : StrictMono ν) (d : ℕ → ℝ) : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q a (P.center inner) (ν n)-P.center inner (ν n))/(d n:ℂ))
      atTop (𝓝 0) := by
    let P' := P.refineOriginal ν hν
    exact P'.original_moving_signed_root_projected_drift_zero inner (hShape.refine hν) top hEdge q hq (a ∘ ν) d
  obtain ⟨hF,_,hSign,_⟩ := B.signed_occupied_fences hShape top hEdge q hq a
  refine ⟨?_,?_⟩
  · intro i T hT hTF
    have hInner := P.original_moving_root_signed_width_rate inner (τ := B.select) (B.width_pos i.1)
      (show ∀ᶠ n in atTop, B.width 0 n = |P.scale inner (B.select n)| by
        rw [B.first]
        exact B.strict.tendsto_atTop.eventually hε)
      (B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1))
    exact (hMass B.select B.strict (B.width i.1) (B.width_pos i.1) (B.width_zero i.1) hInner
      (P.original_moving_root_ancestor_rates_after_refine inner hRoot B.strict (B.width i.1))
      (hDrift B.select B.strict (B.width i.1)) (B.F i) (B.signed_exception top i) (hF i)
      (fun z hz ↦ hSign i z hz.1 hz.2) (B.fences i) T hT hTF).2
  · intro i τ d hτ hd hD₀ hLo hHi
    obtain ⟨κ,hκ,hSmall,hFence⟩ := B.vacant_fences hRoot hε i hτ hd hLo hHi
    let sel := B.select ∘ τ ∘ κ
    have hSel : StrictMono sel := B.strict.comp (hτ.comp hκ)
    have hF : (({0} : Finset ℂ) : Set ℂ) ⊆ HP := by
      intro z hz
      have h : z = 0 := by simpa only [Finset.coe_singleton,mem_singleton_iff] using hz
      subst z
      change 0 ≤ (0:ℂ).im
      simp
    have hSignOff (z : ℂ) (hz : z ∈ HP \ (({0} : Finset ℂ) : Set ℂ)) :
        compactBoundaryPhysicalOffset top z ∉ ({0} : Finset ℂ) := by
      intro ht
      have hz0 : compactBoundaryPhysicalOffset top z = 0 := Finset.mem_singleton.1 ht
      have h0 : compactBoundaryPhysicalOffset top (0:ℂ) = 0 := by cases top <;> simp [compactBoundaryPhysicalOffset]
      exact hz.2 (Finset.mem_singleton.2 (compact_boundary_physical_offset_injective top (hz0.trans h0.symm)))
    refine ⟨κ,hκ,?_⟩
    exact hMass sel hSel (d ∘ κ) (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop) hSmall
      (P.original_moving_root_ancestor_rates_after_refine inner hRoot hSel (d ∘ κ))
      (hDrift sel hSel (d ∘ κ)) {0} {0} hF hSignOff
      (fun T hT hDis m ↦ hFence T hT (fun h0 ↦ Set.disjoint_left.mp hDis h0 (by simp)) m)
      nativeBoundaryProbeRing nativeBoundaryProbeRing_compact
        (by simpa only [Finset.coe_singleton] using nativeBoundaryProbeRing_off_zero)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.boundary_compact_tests_of_mass_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.boundary_compact_tests_of_mass_exclusion
