module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Generic

/-!
# Package RR: residual selection in the final frame of the image ends (agent `irr`)

The frozen statement `ImageFinalResidual` (`ImageEnd/Interfaces.lean:292`), proved with no extra hypothesis as the
instance of the generic `Residual.residual_of_sphereAtlas` (`Residual/Generic.lean`) at

* the family `p ↦ imageFinal Q s p = chordFinalFrameData (Q.data p (insert edge s, true))` (zero Hamiltonian by
  definition), the embeddings `imageLower a s` (moved vertex brane) and `imageUpperEmbedding s` (outgoing-image brane),
  the frozen set `imageFrozenSet a U`;
* the strata labels: the seed end chords `EndChord … (P a (imageIndex edge s))` (finite by `hFinite s`), labelled by
  their final points. A chord of a member's final frame is a chord of the seed's final frame (the same zero
  Hamiltonian, `range_movedVertexEmbedding`, `range_imageUpperEmbedding`), hence the constant final-frame chord of a
  seed end chord (`chordFinalFrameChordEquiv`, `chordFinalFrameChord_apply`): `exists_endChord_finish_eq_of_finalChord`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- **Strata labels of the image-end final frames.** Every chord `g` of a datum `B` with the (zero) Hamiltonian of
the final frame of `A`, from the moved vertex brane of `A` to the outgoing-image brane of `s`, starts at the final
point of an end chord of `A` at the image index of `s`. -/
theorem exists_endChord_finish_eq_of_finalChord (s : Finset E) (A B : StripData σ)
    (hH : B.hamiltonian = (chordFinalFrameData A hσ).hamiltonian)
    (g : HamiltonianChord B (range (movedVertexEmbedding G φ A)) (range (imageUpperEmbedding hR edge s))) :
    ∃ c : EndChord G edge hR A (imageIndex edge s), c.val chordFinish = g.val chordStart := by
  obtain ⟨h₀, h₁, hs, hv⟩ := g.property
  have h₀' : g.val chordStart ∈ chordFinalLower A G.vertexConstraint := by
    rw [← range_movedVertexEmbedding G φ (A := A) (B := A) rfl]
    exact h₀
  have h₁' : g.val chordFinish ∈
      range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)) := by
    rw [← range_imageUpperEmbedding hR edge s]
    exact h₁
  let g' : HamiltonianChord (chordFinalFrameData A hσ) (chordFinalLower A G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))) :=
    ⟨g.val, h₀', h₁', hs, fun t ht ↦ by simpa only [hH] using hv t ht⟩
  refine ⟨(chordFinalFrameChordEquiv A hσ).symm g', ?_⟩
  have h : (chordFinalFrameChordEquiv A hσ ((chordFinalFrameChordEquiv A hσ).symm g')).val chordStart =
      g'.val chordStart := by
    rw [Equiv.apply_symm_apply]
  rw [chordFinalFrameChordEquiv_apply, chordFinalFrameChord_apply] at h
  exact h

/-- **Package RR (`ImageFinalResidual`, the frozen statement of `Interfaces.lean:292`).** For every height with
finite image chord carriers, every collar, every end family over it, every stage and every `0 < δ < η ≤ r`: if every
final-frame strip of every member has the physical sections at `(r, η)` and every nonstationary one with a Fredholm
section at `δ` has a joint centre, then residually many parameters make every nonstationary final-frame strip of
`imageFinal Q s p` regular in a realized chart with the two embedding branes. -/
theorem imageFinalResidual : ImageFinalResidual G φ edge hR := by
  intro a hFinite U _hU Q s δ r η hδ hδη hηr hSec hJC
  have : Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) := hFinite s
  exact Residual.residual_of_sphereAtlas (imageLower G φ edge hR a s) (imageUpperEmbedding hR edge s)
    (imageFrozenSet edge hR a U) (imageFinal edge hR Q s) (fun _ _ _ ↦ rfl)
    (C₀ := EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)) (fun c ↦ c.val chordFinish)
    (fun p g ↦ exists_endChord_finish_eq_of_finalChord G φ edge hR s (P a (imageIndex edge s))
      (imageFinal edge hR Q s p) rfl g)
    hδ hδη hηr hSec hJC

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
