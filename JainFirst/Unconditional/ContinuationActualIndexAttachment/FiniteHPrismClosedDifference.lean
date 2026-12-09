module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClass
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference

/-! The exact finite-neck pair prism comparison, with independent necks, in the original labelled
boundary kernel. Both sides use their literal original continuous maps and
the common complete chords. No Maslov character or index is changed here. -/

@[expose] public noncomputable section

open CategoryTheory Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer _root_.JainFirst.Pairwise GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving _root_.JainFirst.Unconditional.ContinuationCollaredMaslov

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
local notation "hc" T:max => continuous_compactClock forward T

/-- The selected original unflattened collar difference is exactly the
tapered difference in the same original full-product boundary kernel.
The entire two end paths coincide using the shared original input and
output chords, not just their corner marks. -/
theorem finiteH_originalCollaredClosedDifference_eq_tapered (T₀ T₁ : ℝ)
    (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower' upper' input output)
    (hL₀ : ∀ s, lower s = cobordismFixedBoundaryLower (profile W forward T₀ s) L)
    (hU₀ : ∀ s, upper s = U)
    (hL₁ : ∀ s, lower' s = cobordismFixedBoundaryLower (profile W forward T₁ s) L)
    (hU₁ : ∀ s, upper' s = U) :
    let V₀ := finiteHTaperedCenter W forward T₀ u.map
    let V₁ := finiteHTaperedCenter W forward T₁ v.map
    ∃ (hV₀L : ∀ s, V₀ (s,chordStart) ∈ Labels false)
      (hV₀U : ∀ s, V₀ (s,chordFinish) ∈ Labels true)
      (hV₁L : ∀ s, V₁ (s,chordStart) ∈ Labels false)
      (hV₁U : ∀ s, V₁ (s,chordFinish) ∈ Labels true)
      (hLeft : ∀ t, V₀ (chordStart,t) = V₁ (chordStart,t))
      (hRight : ∀ t, V₀ (chordFinish,t) = V₁ (chordFinish,t)),
      actualCollaredClosedDifference W (hc T₀) (hc T₁) u v L U hL₀ hU₀ hL₁ hU₁
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish]) =
        closedSignedSquareDifference (X := TopCat.of M) Labels false true
          V₀ V₁ hV₀L hV₀U hV₁L hV₁U hLeft hRight := by
  intro V₀ V₁
  obtain ⟨hA₀L, hA₀U, hA₁L, hA₁U, hV₀L, hV₀U, hV₁L, hV₁U, hDiff⟩ :=
    finiteH_originalCollarPair_signedDifference_eq_tapered W forward L U T₀ T₁ u v hL₀ hU₀ hL₁ hU₁
  have hCopies (d : Bool) (t : CI) :
      u.map (if d then chordFinish else chordStart,t) =
        v.map (if d then chordFinish else chordStart,t) := by
    cases d
    · exact (u.atOutput t).trans (v.atOutput t).symm
    · exact (u.atInput t).trans (v.atInput t).symm
  have hLeft (t : CI) : V₀ (chordStart,t) = V₁ (chordStart,t) :=
    finiteHTaperedCenter_sameEnds W forward T₀ T₁ u.map v.map hCopies false t
  have hRight (t : CI) : V₀ (chordFinish,t) = V₁ (chordFinish,t) :=
    finiteHTaperedCenter_sameEnds W forward T₀ T₁ u.map v.map hCopies true t
  refine ⟨hV₀L, hV₀U, hV₁L, hV₁U, hLeft, hRight, ?_⟩
  apply Subtype.ext
  exact (actualCollaredClosedDifference_val W (hc T₀) (hc T₁) u v L U hL₀ hU₀ hL₁ hU₁
    (by rw [compactClock_chordStart,compactClock_chordStart])
    (by rw [compactClock_chordFinish,compactClock_chordFinish])).trans hDiff

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollaredClosedDifference_eq_tapered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_originalCollaredClosedDifference_eq_tapered

end JainFirst.Unconditional.ContinuationActualIndexAttachment
