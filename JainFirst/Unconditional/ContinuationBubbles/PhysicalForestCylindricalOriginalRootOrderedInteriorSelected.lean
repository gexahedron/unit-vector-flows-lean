module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInteriorFinish

/-! The selected original interior site uses its own filled branch,
its actual first terminal, and the same original clock all the way
through the finite native telescope. -/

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
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}
  {a : ℕ → ℝ} {q : R2} {K lo hi : Set M} {lo₀ hi₀ : ℝ → Set M}
  {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → M} {v : ℂ → M} {F : Finset ℂ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

theorem NativeSelectedBubbleWindows.original_cylindrical_sphere_root_physical_chain
    (hW : NativeSelectedBubbleWindows u P.subsequence a δ K Z v₀)
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z v₀ w)
    (hqZ : q ∈ Z) (hqI : q ∈ openStrip)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (univ : Set ℂ))
    (T : FrozenPayloadOnChart D' q lo hi K v univ)
    (hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner) v univ F)
    (hω : form.IsSymplectic) {G : Gauge} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence a n) closedStrip K)
    {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    (hMass : NativePackedPlaneFixedCleanMass P a inner) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel) T.payload.attachmentValue (w q)) := by
  obtain ⟨_,_,C,_,_⟩ := hW.exists_original_cylindrical_sphere_root_ordered_telescope
    fill hqZ hqI hRoot hAnchor hShape T hMap
  obtain ⟨τ,hτ,hOrigin,hChain⟩ := C.interior_chain_of_native_maximal_tests hRoot hqI hAnchor
    hω D' hK hData hConf he hMass
  exact ⟨C.preselect ∘ C.bands.select ∘ τ,C.prestrict.comp (C.bands.strict.comp hτ),hOrigin,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.original_cylindrical_sphere_root_physical_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.original_cylindrical_sphere_root_physical_chain
