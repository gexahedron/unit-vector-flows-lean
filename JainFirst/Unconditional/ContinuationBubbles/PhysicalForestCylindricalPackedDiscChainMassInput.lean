module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscData

/-! The exact native fixed-test conclusion used by the signed
cylindrical telescope. Old marked charts may carry all their own
mass; only compact tests fenced away from them enter this contract. -/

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

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- A fixed compact signed test on a strict original refinement
vanishes when it is below the actual ancestors and misses all old
trimmed footprints. The physical density is not replaced by graph
area or extended across the signed boundary. -/
def NativePackedDiscFixedCleanMass (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ)
    (inner : Fin N) (top : Bool) (q : R2) : Prop :=
  ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (d : ℕ → ℝ), (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) →
    (∀ j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (τ n)-P.center j (τ n))/(P.scale j (τ n):ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner (τ n)/P.scale j (τ n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0)) →
    ∀ F : Finset ℂ, (F : Set ℂ) ⊆ HP →
      (∀ U, IsCompact U → Disjoint U ((F.map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) →
        ∀ k : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d n) U)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) k)) →
      ∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) →
        let Q (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (s (τ n))
          (planeRescale (compactSignedNeckCenter top q (P.center inner (τ n)-(s (τ n):ℂ)))
            (d n) '' T)
        (∀ᶠ n in atTop, Q n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in Q n, continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0)

/-- Realize both analytic inputs to the telescope, using the same
true widths, same projected center, and same original strict packet. -/
theorem CylindricalPackedDiscOrderedFences.clean_tests_and_rings
    {P : PhysicalAffinePacking u δ N} {s : ℕ → ℝ}
    {inner outer : Fin N} {top : Bool} {q : R2}
    (C : CylindricalPackedDiscOrderedFences P inner outer top q s)
    (hMass : NativePackedDiscFixedCleanMass P s inner top q) :
    let B := boundarySourceAffine top q
    let shift := s ∘ C.select
    let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner (C.select n)-(shift n:ℂ))
    let σ := P.subsequence ∘ C.select
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(C.F i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (C.width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) ∧
    (∀ (i : Fin C.m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ C.width i.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/C.width i.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let Q (n : ℕ) := originalNeckProbeFootprint B (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, Q n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ q in Q n, continuationDensity D (u ((σ ∘ ψ ∘ κ) n)).map q) atTop (𝓝 0)) := by
  dsimp only
  constructor
  · intro i T hT hTF
    exact (hMass C.select C.strict (C.width i.1) (C.width_pos i.1) (C.width_zero i.1)
      (C.inner_rate i) (fun j z hz hPt hRate ↦ C.ancestor_rate i j ⟨z,hz,hPt,hRate⟩)
      (C.F i) (C.in_halfplane i) (C.old_tests i) T hT hTF).2
  · intro i ψ d hψ hd hd₀ hSmall hLarge
    obtain ⟨κ,hκ,_,hInner,hAnc,hOld,_⟩ := C.gaps i ψ d hψ hd hSmall hLarge
    let ξ := C.select ∘ ψ ∘ κ
    have hξ : StrictMono ξ := C.strict.comp (hψ.comp hκ)
    have hF : (({0} : Finset ℂ) : Set ℂ) ⊆ HP := by
      intro z hz
      have hz0 : z = 0 := by simpa only [Finset.coe_singleton,mem_singleton_iff] using hz
      subst z
      change 0 ≤ (0:ℂ).im
      simp
    have hT : nativeBoundaryProbeRing ⊆ HP \ (({0} : Finset ℂ) : Set ℂ) := by
      simpa only [Finset.coe_singleton] using nativeBoundaryProbeRing_off_zero
    have h0 : (0 : ℂ) ∈ ({0} : Finset ℂ).map (compactBoundaryPhysicalOffsetEmbedding top) := by
      refine Finset.mem_map.2 ⟨0,by simp,?_⟩
      cases top <;> simp [compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset]
    refine ⟨κ,hκ,?_⟩
    exact hMass ξ hξ (d ∘ κ) (fun n ↦ hd (κ n)) (hd₀.comp hκ.tendsto_atTop)
      hInner (fun j z hz hPt hRate ↦ hAnc j ⟨z,hz,hPt,hRate⟩) {0} hF
      (fun U hU hDis k ↦ hOld U hU (fun hz ↦ Set.disjoint_left.mp hDis hz h0) k)
      nativeBoundaryProbeRing nativeBoundaryProbeRing_compact hT

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.clean_tests_and_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.clean_tests_and_rings
