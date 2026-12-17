module

public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
public import JainFirst.Pairwise.MixedStageFinalFrameEndCharts
public import JainFirst.Pairwise.NativeVertexAreaSupport
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Pairwise.HamiltonianImageStripCarriers

/-!
# The image ends in the final frame: the two branes and the chord transport (agent `ier`)

Blueprint action `cylindrical-test-curves--image-end-residual-regularity` (plan:
`research/agents/cyl_end_data/image_end/survey/PLAN.md`). The proof of the plan runs the manifold-generic
fixed-boundary engines of `JainFirst/Pairwise/CobordismFixedBoundary*` (zero Hamiltonian, time-dependent compatible
structure, families frozen off a closed set) on the **final-frame** data `chordFinalFrameData (Q.data p i)` of the
outgoing-image end `i = (insert edge s, true)`; the final frame is the exact transport of the same equation by the
height flow (`HamiltonianImageStripData.lean`), not a different equation. This file supplies its two branes as smooth
embeddings and the transport of strips between end chords and final-frame chords.

* `movedVertexEmbedding G φ A`: `chordFlow A 0 1 ∘ vertexBraneParam G φ` (the vertex brane moved by the time-one
  flow; Lagrangian by `chordFlowForward_lagrangianEmbedding`), range `chordFinalLower A G.vertexConstraint`.
* `imageUpperEmbedding hR edge s`: `nativeTraceEndStageParam … (insert edge s, true)` = `Φ ∘ nativeStageParam`, the
  outgoing-image brane (Lagrangian by `nativeTraceEndStageParam_isLagrangianEmbedding`); unchanged by the final frame.
* `exists_finalStrip_of_endStrip` (**package CT, proved**): every strip of a datum with the height Hamiltonian between
  end chords of the image index has a final-frame strip between chords of the two embedding ranges, with map
  `chordToFinalMap`, nonstationary when the original is.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D

/-- The outgoing-image end index of the stage `s`: `(insert edge s, true)` (the index `endIndex` uses at `s`). -/
abbrev imageIndex (edge : E) (s : Finset E) : Finset E × Bool := (insert edge s, true)

/-- The vertex brane moved by the time-one flow of `A`: the lower brane of the final frame of `A`. -/
def movedVertexEmbedding (A : StripData σ) :
    SmoothEmbedding (nativeVertexModel V) Iₛ ∞ (V → TrineLevel) Pt :=
  SmoothEmbedding.ofIsSmoothEmbedding (chordFlow A 0 1 ∘ vertexBraneParam G φ)
    (chordFlowForward_lagrangianEmbedding A hσ (nativeVertexParam_isLagrangianEmbedding G φ) 1).isSmoothEmbedding

theorem coe_movedVertexEmbedding (A : StripData σ) :
    ⇑(movedVertexEmbedding G φ A) = chordFlow A 0 1 ∘ vertexBraneParam G φ :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The moved vertex brane is a Lagrangian embedding. -/
theorem movedVertexEmbedding_isLagrangian (A : StripData σ) :
    (hσ).isNondegenerate.IsLagrangianEmbedding (nativeVertexModel V) (movedVertexEmbedding G φ A) := by
  rw [coe_movedVertexEmbedding]
  exact chordFlowForward_lagrangianEmbedding A hσ (nativeVertexParam_isLagrangianEmbedding G φ) 1

/-- The range of the moved vertex brane of `B` is the final-frame lower support of every datum `A` with the same
Hamiltonian. -/
theorem range_movedVertexEmbedding {A B : StripData σ} (hH : A.hamiltonian = B.hamiltonian) :
    range (movedVertexEmbedding G φ B) = chordFinalLower A G.vertexConstraint := by
  rw [coe_movedVertexEmbedding, range_comp, range_vertexBraneParam]
  change chordFlow B 0 1 '' G.vertexConstraint = chordFlow A 0 1 '' G.vertexConstraint
  rw [chordFlow_eq_of_hamiltonian hH]

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- The outgoing-image brane `Φ ∘ nativeStageParam (insert edge s)` of the stage `s`. -/
def imageUpperEmbedding (edge : E) (s : Finset E) :
    SmoothEmbedding (nativeStageModel (imageIndex edge s).1) Iₛ ∞ (NativeStageCarrier (imageIndex edge s).1) Pt :=
  SmoothEmbedding.ofIsSmoothEmbedding
    (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
    (nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge
      (imageIndex edge s)).isSmoothEmbedding

theorem coe_imageUpperEmbedding (edge : E) (s : Finset E) :
    ⇑(imageUpperEmbedding hR edge s) =
      nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s) :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The outgoing-image brane is a Lagrangian embedding. -/
theorem imageUpperEmbedding_isLagrangian (edge : E) (s : Finset E) :
    (hσ).isNondegenerate.IsLagrangianEmbedding (nativeStageModel (imageIndex edge s).1)
      (imageUpperEmbedding hR edge s) := by
  rw [coe_imageUpperEmbedding]
  exact nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)

theorem range_imageUpperEmbedding (edge : E) (s : Finset E) :
    range (imageUpperEmbedding hR edge s) =
      range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)) := by
  rw [coe_imageUpperEmbedding]

/-! ## Package CT: strips between end chords and final-frame chords -/

/-- Relabel the two boundary sets of a strip along set equalities; the map is unchanged. -/
theorem exists_strip_of_sets_eq {A : StripData σ} {L₀ L₁ L₀' L₁' : Set Pt} (h₀ : L₀ = L₀')
    (h₁ : L₁ = L₁') {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y) :
    ∃ (x' y' : HamiltonianChord A L₀' L₁') (v : Strip A x' y'),
      v.map = u.map ∧ (u.Nonstationary → v.Nonstationary) := by
  subst h₀ h₁
  exact ⟨x, y, u, rfl, id⟩

/-- **Package CT (proved).** A strip `u` of a datum `A` with the Hamiltonian of `B` between end chords of the image
index of `s` has a final-frame strip of `chordFinalFrameData A` between chords of the two embedding ranges (moved
vertex brane of `B`, outgoing-image brane), with map `chordToFinalMap A u.map`, nonstationary when `u` is. -/
theorem exists_finalStrip_of_endStrip (edge : E) (s : Finset E) {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian) {x y : EndChord G edge hR A (imageIndex edge s)}
    (u : Strip A x y) :
    ∃ (x' y' : HamiltonianChord (chordFinalFrameData A hσ) (range (movedVertexEmbedding G φ B))
        (range (imageUpperEmbedding hR edge s)))
      (v : Strip (chordFinalFrameData A hσ) x' y'),
      v.map = chordToFinalMap A (hσ).isNondegenerate u.map ∧ (u.Nonstationary → v.Nonstationary) := by
  obtain ⟨x', y', v, hv, hns⟩ := exists_strip_of_sets_eq
    (range_movedVertexEmbedding G φ hH).symm (range_imageUpperEmbedding hR edge s).symm
    (chordFinalFrameStrip hσ u)
  exact ⟨x', y', v, hv, fun hu ↦ hns ((chordFinalFrameStrip_nonstationary_iff hσ u).2 hu)⟩

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
