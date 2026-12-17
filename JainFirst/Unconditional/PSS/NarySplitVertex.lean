module

public import JainFirst.Unconditional.PSS.NarySplitChords
public import JainFirst.SphereIntersection

/-!
# The vertex block decomposition of the dart sphere product

For a graph `G` with an enumeration `φ v : Fin 3 ≃ G.Incident v` of the darts at each vertex
(for a cubic graph `φ := PaperFaithful.incidentEnumeration G hc`), the darts are the disjoint
union of the vertex blocks: `vertexDartEquiv G φ : (Σ v, Fin 3) ≃ Dart E`, `⟨v, i⟩ ↦ φ v i`.
The literal vertex constraint is exactly the product of the literal trines of the blocks
(`mem_vertexConstraint_iff`), which is the brane hypothesis `hL` of the block-split strip
results (`NarySplitChords`, `NarySplitStrips`, `NarySplitIsolated`), with factor ambient
`Fin 3 → UnitSphere` and factor brane `trine`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer

set_option autoImplicit false

variable {V E : Type} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The darts are the disjoint union of the three darts at each vertex. -/
def vertexDartEquiv : (Σ _ : V, Fin 3) ≃ Dart E where
  toFun p := (φ p.1 p.2).val
  invFun d := ⟨G.vertex d, (φ (G.vertex d)).symm ⟨d, rfl⟩⟩
  left_inv := by
    rintro ⟨v, i⟩
    have key : ∀ (w : V) (_ : w = v) (h : G.vertex (φ v i).val = w),
        (⟨w, (φ w).symm ⟨(φ v i).val, h⟩⟩ : Σ _ : V, Fin 3) = ⟨v, i⟩ := by
      rintro w rfl h
      congr 1
      exact (φ w).symm_apply_apply i
    exact key _ (φ v i).property rfl
  right_inv d := by
    change ((φ (G.vertex d)) ((φ (G.vertex d)).symm ⟨d, rfl⟩)).val = d
    rw [Equiv.apply_symm_apply]

theorem vertexDartEquiv_apply (v : V) (i : Fin 3) :
    vertexDartEquiv G φ ⟨v, i⟩ = (φ v i).val := rfl

/-- **The vertex constraint is the product of the block trines.** -/
theorem mem_vertexConstraint_iff [Fintype E] (x : Dart E → UnitSphere) :
    x ∈ G.vertexConstraint ↔ ∀ v, blockRestrict (vertexDartEquiv G φ) v x ∈ trine := by
  refine forall_congr' fun v ↦ ?_
  let := Fintype.ofFinite (G.Incident v)
  change (∑ d : G.Incident v, (x d.val : Vec3)) = 0 ↔ ∑ i : Fin 3, (x (φ v i).val : Vec3) = 0
  rw [(φ v).sum_comp (fun d : G.Incident v ↦ (x d.val : Vec3))]

end JainFirst.Unconditional.PSS
