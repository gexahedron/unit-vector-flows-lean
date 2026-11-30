module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProjectiveFlags
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProjectiveFlags
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereMorseExclusion

/-! Exclude negative-dimensional pure Morse remnants for the actual chosen
ordinary tuple. Each broken leg keeps its own model throughout. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem connection_indices_le (d : ProjectiveDiffeomorph) {i j : Fin 4}
    (h : Connection d i j) : j ≤ i := by
  by_contra! hij
  obtain ⟨q, ⟨hBack⟩, ⟨hForward⟩⟩ := h
  have hu := (mem_unstableSet_projective_iff d i q).mp (Flow.mem_unstableSet.2
    (hBack.flow_tendsto (cupInputField_adapted d) isPreconnected_Iic (Iic_mem_atBot 0)))
  have hs := (mem_stableSet_projective_iff d j q).mp (Flow.mem_stableSet.2
    (hForward.flow_tendsto (cupInputField_adapted d) isPreconnected_Ici (Ici_mem_atTop 0)))
  exact ((rp3SymmetricField_mem_stableSet_iff j _).mp hs).2 i hij
    ((rp3SymmetricField_mem_unstableSet_iff i _).mp hu).1

private theorem chain_indices_le (d : ProjectiveDiffeomorph) {i j : Fin 4}
    (h : Relation.ReflTransGen (Connection d) i j) : j ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => exact (connection_indices_le d hc).trans ih

private theorem missing_brokenInput_rows (d : ProjectiveDiffeomorph) {i : Fin 4} {q : TrineLevel}
    (h : BrokenInput d q i) (b : Fin 4) (hb : b < i) :
    d (trineShearCoordinates q) ∉ affineOpen b := by
  obtain ⟨j, ⟨ray⟩, hc⟩ := h
  have hs := (mem_stableSet_projective_iff d j q).mp (Flow.mem_stableSet.2
    (ray.flow_tendsto (cupInputField_adapted d) isPreconnected_Ici (Ici_mem_atTop 0)))
  exact ((rp3SymmetricField_mem_stableSet_iff j _).mp hs).2 b
    (hb.trans_le (chain_indices_le d hc))

private theorem missing_brokenOutput_rows (d : ProjectiveDiffeomorph) {z : Fin 4} {q : TrineLevel}
    (h : BrokenOutput d q z) (b : Fin 4) (hb : z < b) :
    d (trineShearCoordinates q) ∉ affineOpen b := by
  obtain ⟨j, hc, ⟨ray⟩⟩ := h
  have hu := (mem_unstableSet_projective_iff d j q).mp (Flow.mem_unstableSet.2
    (ray.flow_tendsto (cupInputField_adapted d) isPreconnected_Iic (Iic_mem_atBot 0)))
  exact ((rp3SymmetricField_mem_unstableSet_iff j _).mp hu).2 b
    ((chain_indices_le d hc).trans_lt hb)

private abbrev ConstraintTag (i j z : Fin 4) := Fin i.val ⊕ Fin j.val ⊕ Fin (3 - z.val)

private def constraintRows {a l r : Fin 3} (i j z : Fin 4)
    (hal : a ≠ l) (har : a ≠ r) (hlr : l ≠ r) : ConstraintTag i j z ↪ FrameRow where
  toFun
    | .inl b => (l, ⟨b.val, b.isLt.trans i.isLt⟩)
    | .inr (.inl b) => (r, ⟨b.val, b.isLt.trans j.isLt⟩)
    | .inr (.inr b) => (a, ⟨z.val + 1 + b.val, by have := b.isLt; omega⟩)
  inj' := by
    rintro (b | b | b) (c | c | c) e
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun p : FrameRow ↦ p.2.val) e))
    · exact (hlr (congrArg Prod.fst e)).elim
    · exact (hal.symm (congrArg Prod.fst e)).elim
    · exact (hlr.symm (congrArg Prod.fst e)).elim
    · exact congrArg (fun p ↦ Sum.inr (Sum.inl p))
        (Fin.ext (congrArg (fun p : FrameRow ↦ p.2.val) e))
    · exact (har.symm (congrArg Prod.fst e)).elim
    · exact (hal (congrArg Prod.fst e)).elim
    · exact (har (congrArg Prod.fst e)).elim
    · apply congrArg (fun p ↦ Sum.inr (Sum.inr p))
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg (fun p : FrameRow ↦ p.2.val) e)

/-- Independently selected frames exclude every negative-dimensional pure
Y with any finite same-model Morse breaks on the three legs. -/
theorem no_negativeDimension_brokenPureY (t : ℝ) (h : IndependentFrames t)
    {a l r : Fin 3} (hal : a ≠ l) (har : a ≠ r) (hlr : l ≠ r)
    (i j z : Fin 4) (hneg : z.val < i.val + j.val) :
    ¬ ∃ q : TrineLevel, BrokenOutput (frameModels t h a) q z ∧
      BrokenInput (frameModels t h l) q i ∧ BrokenInput (frameModels t h r) q j := by
  rintro ⟨q, ho, hl, hr⟩
  let s := constraintRows i j z hal har hlr
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (ConstraintTag i j z) := by
    simp only [ConstraintTag, Fintype.card_fin, Fintype.card_sum]
    have hz := z.isLt
    omega
  obtain ⟨m⟩ := Function.Embedding.nonempty_iff_card_le.2 hcard
  let ρ := m.trans s
  have hrows (e : ConstraintTag i j z) :
      frameModels t h (s e).1 (trineShearCoordinates q) ∉ affineOpen (s e).2 := by
    rcases e with b | b | b
    · exact missing_brokenInput_rows _ hl _ b.isLt
    · exact missing_brokenInput_rows _ hr _ b.isLt
    · exact missing_brokenOutput_rows _ ho _ (by change z.val < z.val + 1 + b.val; omega)
  obtain ⟨k, hk⟩ := exists_mem_affineOpen
    (mapDiffeomorph (rowEquiv t h ρ) ∞ (trineShearCoordinates q))
  apply hrows (m k)
  exact (row_coordinate_mem_iff t h ρ (trineShearCoordinates q) k).mp hk

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
