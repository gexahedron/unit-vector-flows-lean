module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine

/-! Strict original refinement of the actual compact maximum.

The original W, seed charts, root labels, frozen terminal payloads and
cardinality maximality witness stay fixed. Only the actual packing clock
and its retained map/shape certificates are composed with the supplied
strict selector. This is used before finite common-junction selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E]
  {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

namespace CompactActualForestPacking

/-- Compose only the actual original clock and retained certificates.
All seed data and the actual maximality witness are those of A. -/
def refineOriginal (A : CompactActualForestPacking W)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : CompactActualForestPacking W :=
  { A with
    packing := A.packing.refineOriginal σ hσ
    payload := A.payload.refineOriginal σ hσ
    retains := A.retains.refineOriginal σ hσ
    actual := A.actual.refineOriginal hσ }

/-- The original seed selection and the actual refined packing,
payload and retaining certificate are literal fields of the constructor. -/
theorem refineOriginal_readback (A : CompactActualForestPacking W)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    (A.refineOriginal σ hσ).τ = A.τ ∧
      (A.refineOriginal σ hσ).size = A.size ∧
      (A.refineOriginal σ hσ).packing = A.packing.refineOriginal σ hσ ∧
      HEq (A.refineOriginal σ hσ).payload (A.payload.refineOriginal σ hσ) ∧
      HEq (A.refineOriginal σ hσ).retains (A.retains.refineOriginal σ hσ) ∧
      HEq (A.refineOriginal σ hσ).maximal A.maximal := by
  exact ⟨rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end CompactActualForestPacking
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.refineOriginal
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.refineOriginal_readback
