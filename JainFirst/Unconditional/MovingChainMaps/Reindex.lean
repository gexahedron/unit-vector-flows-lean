module
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
public import JainFirst.Unconditional.CylindricalEndBlocks.Main

/-! Relabel both ends of a rectangular count while retaining each weighted fibre. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Unconditional.MovingTotalHomotopy JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false

theorem relabel_count {A B C D F : Type} [Field F]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A ≃ C) (g : B ≃ D)
    (K : C → D → Type) (w : ∀ {i o}, K i o → F)
    [fg : ∀ i o, Fintype (K i o)] [fr : ∀ i o, Fintype (K (e i) (g o))]
    (x : A → F) :
    chordRelabelEquiv g ((count (fun i o ↦ K (e i) (g o)) (fun u ↦ w u)).mulVecLin x) =
      (count K w).mulVecLin (chordRelabelEquiv e x) := by
  have heq : fr = (fun i o ↦ fg (e i) (g o)) := Subsingleton.elim _ _
  subst fr
  funext y
  obtain ⟨o,rfl⟩ := g.surjective y
  rw [chordRelabelEquiv_apply_eq,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply]
  unfold Matrix.mulVec dotProduct
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [chordRelabelEquiv_apply_eq]
  rfl

theorem conjugate_map {A B C D F : Type} [Field F] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module F A] [Module F B] [Module F C] [Module F D]
    (e : A ≃ₗ[F] C) (g : B ≃ₗ[F] D)
    (a : A →ₗ[F] A) (b : B →ₗ[F] B) (c : C →ₗ[F] C) (d : D →ₗ[F] D)
    (u : A →ₗ[F] B) (v : C →ₗ[F] D)
    (ha : ∀ x, e (a x) = c (e x)) (hb : ∀ y, g (b y) = d (g y))
    (hu : ∀ x, g (u x) = v (e x)) (hv : ∀ z, v (c z) = d (v z)) (x : A) :
    u (a x) = b (u x) := by
  apply g.injective
  rw [hu,ha,hv,hb,hu]

end JainFirst.Unconditional.MovingChainMaps
