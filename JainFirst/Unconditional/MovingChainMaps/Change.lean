module
public import JainFirst.Unconditional.MovingChainMaps.Reindex

/-! Transport the two operator identities through the same endpoint identifications. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.MovingChainMaps

set_option autoImplicit false

theorem change_pair {A B C D F : Type} [Field F] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module F A] [Module F B] [Module F C] [Module F D]
    (e : A ≃ₗ[F] C) (g : B ≃ₗ[F] D)
    (a : A →ₗ[F] A) (b : B →ₗ[F] B) (c : C →ₗ[F] C) (d : D →ₗ[F] D)
    (i : C →ₗ[F] D) (p : D →ₗ[F] C)
    (ha : ∀ x, e (a x) = c (e x)) (hb : ∀ y, g (b y) = d (g y))
    (h : (∀ x, i (c x) = d (i x)) ∧ (∀ y, p (d y) = c (p y))) :
    let I := g.symm.toLinearMap.comp (i.comp e.toLinearMap)
    let P := e.symm.toLinearMap.comp (p.comp g.toLinearMap)
    (∀ x, b (I x) = I (a x)) ∧ (∀ y, a (P y) = P (b y)) := by
  intro I P
  exact ⟨fun x ↦ (conjugate_map e g a b c d I i ha hb
    (fun z ↦ g.apply_symm_apply (i (e z))) h.1 x).symm,
    fun y ↦ (conjugate_map g e b a d c P p hb ha
    (fun z ↦ e.apply_symm_apply (p (g z))) h.2 y).symm⟩

end JainFirst.Unconditional.MovingChainMaps
