module

public import JainFirst.Unconditional.CylindricalEndBlocks.Main
public import JainFirst.Pairwise.RawStripExactness
public import JainFirst.Pairwise.RetractedEdgeComparison

/-! Recover the diagonal blocks in exactly the coordinates of the selected triangular operator. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.CobordismTransfer

open JainFirst.Pairwise JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {F A B C : Type} [Field F] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq C] (e : A ⊕ B ≃ C)
  (J : C → C → Type) [∀ i o, Fintype (J i o)] (f : ∀ {i o}, J i o → F)

def Crossed : Prop :=
  let u : Matrix A A F := fun y x ↦ weightedMatrix J f (e (.inl y)) (e (.inl x))
  let t : Matrix B B F := fun y x ↦ weightedMatrix J f (e (.inr y)) (e (.inr x))
  let a := crossBlockMap e J f
  u.mulVecLin.comp a + a.comp t.mulVecLin = 0

theorem read_cross
    {dA : (A → F) →ₗ[F] (A → F)} {dB : (B → F) →ₗ[F] (B → F)}
    {a : (B → F) →ₗ[F] (A → F)}
    (h : ∀ z, sumProdEquiv e (triangular dA a dB z) =
      weightedDifferential J f (sumProdEquiv e z))
    (hc : Crossed e J f) : dA.comp a + a.comp dB = 0 := by
  let u : Matrix A A F := fun y x ↦ weightedMatrix J f (e (.inl y)) (e (.inl x))
  let t : Matrix B B F := fun y x ↦ weightedMatrix J f (e (.inr y)) (e (.inr x))
  have hs (z : (A → F) × (B → F)) (w : A ⊕ B) :
      Sum.elim (dA z.1 + a z.2) (dB z.2) w =
        (∑ x : A, weightedMatrix J f (e w) (e (.inl x)) * z.1 x) +
        (∑ x : B, weightedMatrix J f (e w) (e (.inr x)) * z.2 x) := by
    have hz := congrFun (h z) (e w)
    rw [weightedDifferential_apply] at hz
    have hsplit := Fintype.sum_equiv e (fun s : A ⊕ B ↦
      (∑ q : J (e s) (e w), f q) * sumProdEquiv e z (e s))
      (fun x : C ↦ (∑ q : J x (e w), f q) * sumProdEquiv e z x) (fun _ ↦ rfl)
    rw [← hsplit,Fintype.sum_sum_type] at hz
    simpa only [sumProdEquiv,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,triangular_apply,weightedMatrix] using hz
  have ha : dA = u.mulVecLin := by
    ext x y
    simpa [u,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using hs (x,0) (.inl y)
  have hb : dB = t.mulVecLin := by
    ext x y
    simpa [t,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using hs (0,x) (.inr y)
  have hx : a = crossBlockMap e J f := by
    ext x y
    simpa [crossBlockMap,weightedMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      using hs (0,x) (.inl y)
  rw [ha,hb,hx]
  exact hc

end JainFirst.Unconditional.CobordismTransfer
