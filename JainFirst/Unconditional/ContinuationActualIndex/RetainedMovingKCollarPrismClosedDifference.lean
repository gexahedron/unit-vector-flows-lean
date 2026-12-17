module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrismClass
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference

/-! The exact selected-pair prism comparison in the original labelled
boundary kernel. Both sides use their literal original continuous maps and
the common complete chords. No Maslov character or index is changed here. -/

@[expose] public noncomputable section

open CategoryTheory Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace _root_.JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false

local notation "CI" => ChordInterval

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form}
  {lower upper lower' upper' : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U
local notation "hc" => continuous_movingBoundaryClock forward

/-- The selected original unflattened collar difference is exactly the
tapered difference in the same original full-product boundary kernel.
The entire two end paths coincide using the shared original input and
output chords, not just their corner marks. -/
theorem selectedOriginalCollaredClosedDifference_eq_tapered
    (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower' upper' input output)
    (hL₀ : ∀ s, lower s = cobordismFixedBoundaryLower (movingProfile W forward s) L)
    (hU₀ : ∀ s, upper s = U)
    (hL₁ : ∀ s, lower' s = cobordismFixedBoundaryLower (movingProfile W forward s) L)
    (hU₁ : ∀ s, upper' s = U) :
    let V₀ := planarGaugePullbackCenter W forward u.map
    let V₁ := planarGaugePullbackCenter W forward v.map
    ∃ (hV₀L : ∀ s, V₀ (s,chordStart) ∈ Labels false)
      (hV₀U : ∀ s, V₀ (s,chordFinish) ∈ Labels true)
      (hV₁L : ∀ s, V₁ (s,chordStart) ∈ Labels false)
      (hV₁U : ∀ s, V₁ (s,chordFinish) ∈ Labels true)
      (hLeft : ∀ t, V₀ (chordStart,t) = V₁ (chordStart,t))
      (hRight : ∀ t, V₀ (chordFinish,t) = V₁ (chordFinish,t)),
      actualCollaredClosedDifference W hc hc u v L U hL₀ hU₀ hL₁ hU₁ rfl rfl =
        closedSignedSquareDifference (X := TopCat.of M) Labels false true
          V₀ V₁ hV₀L hV₀U hV₁L hV₁U hLeft hRight := by
  intro V₀ V₁
  obtain ⟨hA₀L, hA₀U, hA₁L, hA₁U, hV₀L, hV₀U, hV₁L, hV₁U, hDiff⟩ :=
    selectedOriginalCollarPair_signedDifference_eq_tapered W forward L U u v hL₀ hU₀ hL₁ hU₁
  have hLeft (t : CI) : V₀ (chordStart,t) = V₁ (chordStart,t) := by
    change planarGaugeMotion W (-taperedGaugeClock forward (chordStart,t)) (u.map (chordStart,t)) =
      planarGaugeMotion W (-taperedGaugeClock forward (chordStart,t)) (v.map (chordStart,t))
    rw [u.atOutput t, v.atOutput t]
  have hRight (t : CI) : V₀ (chordFinish,t) = V₁ (chordFinish,t) := by
    change planarGaugeMotion W (-taperedGaugeClock forward (chordFinish,t)) (u.map (chordFinish,t)) =
      planarGaugeMotion W (-taperedGaugeClock forward (chordFinish,t)) (v.map (chordFinish,t))
    rw [u.atInput t, v.atInput t]
  refine ⟨hV₀L, hV₀U, hV₁L, hV₁U, hLeft, hRight, ?_⟩
  apply Subtype.ext
  exact (actualCollaredClosedDifference_val W hc hc u v L U hL₀ hU₀ hL₁ hU₁ rfl rfl).trans hDiff

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedOriginalCollaredClosedDifference_eq_tapered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedOriginalCollaredClosedDifference_eq_tapered

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
