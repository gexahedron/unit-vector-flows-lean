module

public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Disc
import all JainFirst.StableExtractionReparametrize
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Actual block disc representatives with boundary mark one

The existing native Blaschke normalization is used at centre zero. It produces
an actual holomorphic marked disc in the same integral class and quotient orbit,
with mark exactly one. The marked evaluation is the original fibre point. This
discharges the representative-normalization part of V2's endpoint contract for
both labelled block fibres. No Banach chart or smoothing is inferred from it.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Every actual block-target disc orbit has a representative with mark exactly one. -/
theorem exists_mark_one_representative {L : Set (Fin 3 → UnitSphere)}
    {B : DiscClass L}
    (q : DiscModuli (potentialProductStructure (Fin 3)) 1 B) :
    ∃ u : MarkedDisc (potentialProductStructure (Fin 3)) 1 B,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Fin 3)) 1 B) = q ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ := by
  refine Quotient.inductionOn q fun u ↦ ?_
  let a : Complex.UnitDisc := Complex.UnitDisc.mk 0 (by norm_num)
  let f := DiscAutomorphism.markedNormalization a (u.mark 0)
  let v : MarkedDisc (potentialProductStructure (Fin 3)) 1 B :=
    ⟨u.map.reparametrize f.symm,
      by
        change (u.map.val.reparametrize f.symm).relClass = B
        rw [Disc.relClass_reparametrize, u.class_eq],
      ⟨fun _ ↦ ⟨1, by simp [discBoundary]⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hrel : u.Reparametrized v := by
    refine ⟨f, ?_, ?_⟩
    · intro z hz
      change u.map.val z = u.map.val (f.invFun (f.toFun z))
      rw [f.inverse.1 hz]
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact DiscAutomorphism.markedNormalization_mark a (u.mark 0)
  exact ⟨v, (Quotient.sound hrel).symm, rfl⟩

/-- Normalizing a native one-marked evaluation fibre retains the exact target point. -/
theorem exists_mark_one_fibre_representative {L : Set (Fin 3 → UnitSphere)}
    {μ : DiscClass L → ℤ} {p : L}
    (v : MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) μ p) :
    ∃ u : MarkedDisc (potentialProductStructure (Fin 3)) 1 v.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Fin 3)) 1 v.1.val) =
        v.2.val ∧ u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧ u.map.val 1 = p.val := by
  obtain ⟨u, hu, hm⟩ := exists_mark_one_representative v.2.val
  refine ⟨u, hu, hm, ?_⟩
  have he := v.2.property
  rw [← hu] at he
  have hp := congrArg Subtype.val he
  change u.map.val (u.mark 0) = p.val at hp
  simpa only [hm] using hp

end JainFirst.Native.BlockG2
