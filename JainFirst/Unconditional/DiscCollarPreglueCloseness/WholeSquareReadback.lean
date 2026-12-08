module

public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripBreakPhysicalCuts

/-! Uniform comparison on the literal finite strip gives the actual
compactified-square comparison: neither weighted tails nor the complete
original chord paths are discarded at the two ends. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁} {upper : Bool}

theorem nativeWholeSquareClose_of_originalPhysical
    (hω : form.IsNondegenerate) (d : AttachedDisc x upper) (u : ℕ → Strip D x x)
    (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hNative : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      dist (stripMap (u n).map p) (physicalMap d s (ε n) p) < η) :
    Tendsto (fun n ↦ dist (u n).map (compactifiedMap hω d s (hε n))) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun _ ↦ hl.trans_le dist_nonneg
  · intro η hη
    filter_upwards [hNative η hη] with n hn
    apply (ContinuousMap.dist_lt_iff hη).2
    rintro ⟨σ,τ⟩
    rcases param_cases σ with rfl | rfl | ⟨r,rfl⟩
    · change dist ((u n).map (chordStart,τ))
        (compactifiedMap hω d s (hε n) (chordStart,τ)) < η
      rw [(u n).atOutput,compactifiedMap_atOutput hω d s (hε n),dist_self]
      exact hη
    · change dist ((u n).map (chordFinish,τ))
        (compactifiedMap hω d s (hε n) (chordFinish,τ)) < η
      rw [(u n).atInput,compactifiedMap_atInput hω d s (hε n),dist_self]
      exact hη
    · have hp : (r,(τ : ℝ)) ∈ closedStrip := τ.property
      have h := hn (r,(τ : ℝ)) hp
      rw [← compactifiedMap_stripMap hω d s (hε n) hp] at h
      simpa only [stripMap,projIcc_of_mem zero_le_one τ.property] using h

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalPhysical
