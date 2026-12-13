module

public import JainFirst.Unconditional.CobordismTransfer.Blocks
public import JainFirst.Unconditional.MovingChainMaps.Paper

/-! Cancel the relabelling of outgoing paths in the counted homotopy. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.CobordismTransfer

open JainFirst.Pairwise JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {F A B C Y : Type} [Field F]

theorem retract_of_counts {X M Z : Type}
    [AddCommGroup X] [Module F X] [AddCommGroup M] [Module F M]
    [AddCommGroup Z] [Module F Z] (d : X →ₗ[F] X) (d' : M →ₗ[F] M)
    (e : M ≃ₗ[F] Z) (i : X →ₗ[F] Z) (p : Z →ₗ[F] X) (h : X →ₗ[F] X)
    (maps : (∀ x, d' (e.symm (i x)) = e.symm (i (d x))) ∧
      (∀ y, d (p (e y)) = p (e (d' y))))
    (total : ∀ x, x = p (i x) + (d (h x) + h (d x))) :
    Nonempty (ChainRetract d d') := by
  refine ⟨⟨e.symm.toLinearMap.comp i,p.comp e.toLinearMap,h,maps.1,maps.2,?_⟩⟩
  intro x
  change x = p (e (e.symm (i x))) + (d (h x) + h (d x))
  rw [e.apply_symm_apply]
  exact total x

def Transfers {e : A ⊕ B ≃ C}
    {dA : (A → F) →ₗ[F] (A → F)} {a : (B → F) →ₗ[F] (A → F)}
    {dB : (B → F) →ₗ[F] (B → F)} {d : (C → F) →ₗ[F] (C → F)}
    (_ : ∀ z, sumProdEquiv e (triangular dA a dB z) = d (sumProdEquiv e z))
    (dY : (Y → F) →ₗ[F] (Y → F)) : Prop :=
  Acyclic dY → (Acyclic dA ↔ Acyclic dB)

theorem transfer [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (e : A ⊕ B ≃ C) (J : C → C → Type) [∀ i o, Fintype (J i o)]
    (f : ∀ {i o}, J i o → F)
    {dA : (A → F) →ₗ[F] (A → F)} {a : (B → F) →ₗ[F] (A → F)}
    {dB : (B → F) →ₗ[F] (B → F)}
    (h : ∀ z, sumProdEquiv e (triangular dA a dB z) =
      weightedDifferential J f (sumProdEquiv e z))
    {dY : (Y → F) →ₗ[F] (Y → F)}
    (hr : Nonempty (ChainRetract (identifiedTriangle (e := e) h) dY))
    (hx : Crossed e J f) : Transfers (e := e) h dY := by
  intro hY
  obtain ⟨r⟩ := hr
  have ht := r.acyclic hY
  have hc := read_cross e J f h hx
  exact ⟨lower_of_total_and_upper_of_cross dA a dB hc ht,
    upper_of_total_and_lower_of_cross dA a dB hc ht⟩

end JainFirst.Unconditional.CobordismTransfer
