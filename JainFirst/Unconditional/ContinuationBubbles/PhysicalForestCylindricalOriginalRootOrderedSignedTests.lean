module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCommonChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscFences
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedFences

/-! Exact signed footprints of the ordered original disc root. The
actual selected edge has zero normalized projection drift at every
width, including every later proposed vacant width. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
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
  {P : PhysicalAffinePacking u η N} {inner : Fin N} {ε ρ : ℕ → ℝ}

/-- The exact signed version of the finite old obstruction set,
restricted to the actual closed half-plane; no off-domain point
can be a signed secondary concentration site. -/
def OriginalMovingRootOrderedBands.signed_exception
    (B : OriginalMovingRootOrderedBands P inner ε ρ) (top : Bool)
    (i : SignedBoundaryNeckMiddleIndex B.m) : Finset ℂ := by
  classical
  exact ((B.F i).map (compactBoundaryPhysicalOffsetEmbedding top)).filter fun z ↦ z ∈ HP

private theorem original_moving_root_offset_continuous (top : Bool) :
    Continuous (compactBoundaryPhysicalOffset top) := by
  cases top
  · exact continuous_id
  · exact continuous_neg

/-- Occupied signed compact tests avoid actual paid physical
footprints away from the finite obstruction set. The stored matching
of signed to unsigned exceptional sites also stays available. -/
theorem OriginalMovingRootOrderedBands.signed_occupied_fences
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (top : Bool) (hEdge : hShape.edge = some top) (q : R2)
    (hq : q.2 = if top then 1 else 0) (a : ℕ → ℝ) :
    let b n := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
    let F := B.signed_exception top
    (∀ i,(F i : Set ℂ) ⊆ HP) ∧ (∀ i, (0:ℂ) ∈ F i) ∧
    (∀ i z, z ∈ HP → z ∉ F i → compactBoundaryPhysicalOffset top z ∉ B.F i) ∧
    ∀ i T, IsCompact T → T ⊆ HP \ (↑(F i) : Set ℂ) → ∀ k : ℕ, ∀ᶠ n in atTop,
      Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select n))
        (planeRescale (b (B.select n)) (B.width i.1 n) '' T))
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (B.select n) k) := by
  classical
  dsimp only
  let F := B.signed_exception top
  have hZero : compactBoundaryPhysicalOffset top (0:ℂ) = 0 := by
    cases top <;> simp [compactBoundaryPhysicalOffset]
  have hZeroHP : (0 : ℂ) ∈ HP := by
    change 0 ≤ (0:ℂ).im
    simp
  have hF (i : SignedBoundaryNeckMiddleIndex B.m) (z : ℂ) (hz : z ∈ HP) (hZ : z ∉ F i) :
      compactBoundaryPhysicalOffset top z ∉ B.F i := by
    intro ht
    apply hZ
    change z ∈ ((B.F i).map (compactBoundaryPhysicalOffsetEmbedding top)).filter (fun z ↦ z ∈ HP)
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_map.2 ⟨compactBoundaryPhysicalOffset top z,ht,
      compact_boundary_physical_offset_involutive top z⟩,hz⟩
  refine ⟨?_,?_,hF,?_⟩
  · intro i z hz
    change z ∈ ((B.F i).map (compactBoundaryPhysicalOffsetEmbedding top)).filter (fun z ↦ z ∈ HP) at hz
    exact (Finset.mem_filter.1 hz).2
  · intro i
    change (0:ℂ) ∈ ((B.F i).map (compactBoundaryPhysicalOffsetEmbedding top)).filter (fun z ↦ z ∈ HP)
    exact Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨0,B.zero_mem i,hZero⟩,hZeroHP⟩
  · intro i T hT hTF k
    have hDis : Disjoint (compactBoundaryPhysicalOffset top '' T) (B.F i : Set ℂ) := by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨z,hz,rfl⟩ hz'
      exact hF i z (hTF hz).1 (hTF hz).2 hz'
    let P' := P.refineOriginal B.select B.strict
    have hEq := P'.cylindrical_packed_disc_original_signed_footprint inner
      (hShape.refine B.strict) top hEdge q hq (a ∘ B.select) (B.width i.1) T
    filter_upwards [B.fences i _ (hT.image (original_moving_root_offset_continuous top)) hDis k,hEq]
      with n hDis' he
    rw [show originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select n))
      (planeRescale (compactSignedNeckCenter top q (P.center inner (B.select n)-(a (B.select n):ℂ)))
        (B.width i.1 n) '' T) =
      physicalBubbleFootprint (P.center inner (B.select n)) (B.width i.1 n)
        (compactBoundaryPhysicalOffset top '' T) from he]
    exact hDis'

/-- The actual signed vacant interval exposes *both* the unprojected
off-zero fence used for genuine insertion and the original signed ring
fence used for the analytic mark comparison, on one real clock. -/
theorem OriginalMovingRootOrderedBands.signed_vacant_fences
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hε : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (top : Bool) (hEdge : hShape.edge = some top) (q : R2)
    (hq : q.2 = if top then 1 else 0) (a : ℕ → ℝ)
    (i : Fin B.m) {ν : ℕ → ℕ} (hν : StrictMono ν)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hLo : RadialBelow (B.width i.castSucc ∘ ν) d)
    (hHi : RadialBelow d (B.width i.succ ∘ ν)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ StrictMono (P.subsequence ∘ B.select ∘ ν ∘ κ) ∧
      Tendsto (fun n ↦ P.scale inner (B.select (ν (κ n))) / d (κ n)) atTop (𝓝 0) ∧
      (∀ j, NativeAffineParent (fun j ↦ P.center j ∘ B.select ∘ ν ∘ κ)
          (fun j ↦ P.scale j ∘ B.select ∘ ν ∘ κ) P.attachment inner j →
        Tendsto (fun n ↦ d (κ n) / P.scale j (B.select (ν (κ n)))) atTop (𝓝 0)) ∧
      (∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ k : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (B.select (ν (κ n)))) (d (κ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (B.select (ν (κ n))) k)) ∧
      ∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ k : ℕ, ∀ᶠ n in atTop,
        Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select (ν (κ n))))
          (planeRescale (compactSignedNeckCenter top q
            (P.center inner (B.select (ν (κ n)))-(a (B.select (ν (κ n))):ℂ))) (d (κ n)) '' T))
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (B.select (ν (κ n))) k) := by
  obtain ⟨κ,hκ,hSmall,hFence⟩ := B.vacant_fences hRoot hε i hν hd hLo hHi
  let sel := B.select ∘ ν ∘ κ
  have hSel : StrictMono sel := B.strict.comp (hν.comp hκ)
  refine ⟨κ,hκ,P.strict.comp hSel,hSmall,?_,hFence,?_⟩
  · intro j hj
    exact (hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hSel hj⟩).elim
  · intro T hT h0T k
    have hZero : compactBoundaryPhysicalOffset top (0:ℂ) = 0 := by
      cases top <;> simp [compactBoundaryPhysicalOffset]
    have hOff : (0:ℂ) ∉ compactBoundaryPhysicalOffset top '' T := by
      rintro ⟨z,hz,he⟩
      exact h0T ((compact_boundary_physical_offset_injective top (he.trans hZero.symm)) ▸ hz)
    let P' := P.refineOriginal sel hSel
    have hEq := P'.cylindrical_packed_disc_original_signed_footprint inner
      (hShape.refine hSel) top hEdge q hq (a ∘ sel) (d ∘ κ) T
    filter_upwards [hFence _ (hT.image (original_moving_root_offset_continuous top)) hOff k,hEq]
      with n hDis he
    change Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (a (sel n))
      (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(a (sel n):ℂ)))
        (d (κ n)) '' T)) (oldNativeTrimUnion P.center P.scale P.domain P.attachment (sel n) k)
    rw [show originalNeckProbeFootprint (boundarySourceAffine top q) (a (sel n))
      (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(a (sel n):ℂ)))
        (d (κ n)) '' T) =
      physicalBubbleFootprint (P.center inner (sel n)) (d (κ n))
        (compactBoundaryPhysicalOffset top '' T) from he]
    exact hDis

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.signed_occupied_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.signed_occupied_fences

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.signed_vacant_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.signed_vacant_fences
