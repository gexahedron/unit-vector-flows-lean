module

public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
import all JainFirst.LocalPearlCounts

/-!
# The actual unary antidiagonal count is empty by index

The index theorem is on the supplied geometric solutions. It rules out even
the zero-class unary slot with these two generators.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.FloerCountData

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

variable (D : MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass)

/-- The literal solution index on the antidiagonal unary moduli. -/
@[expose] def AntidiagonalUnaryRigidIndex : Prop :=
  ∀ i z (u : D.moduli i z),
    antidiagonalPearlDegree z + antidiagonalRelativeMaslov (D.relClass i z u) =
      antidiagonalPearlDegree i + 1

theorem antidiagonalUnary_isEmpty (h : AntidiagonalUnaryRigidIndex D) (i z : Fin 2) :
    IsEmpty (D.moduli i z) := by
  refine ⟨fun u ↦ ?_⟩
  obtain ⟨r, hr⟩ := four_dvd_antidiagonalRelativeMaslov (D.relClass i z u)
  have he := h i z u
  rw [hr] at he
  change 2 * (z.val : ℤ) + 4 * r = 2 * (i.val : ℤ) + 1 at he
  omega

theorem antidiagonalUnary_finite (h : AntidiagonalUnaryRigidIndex D) :
    D.FiniteFibres := fun i z ↦ by
  let := antidiagonalUnary_isEmpty D h i z
  infer_instance

theorem antidiagonalUnary_weightedCount_eq_zero {k : Type} [Field k] [CharP k 2]
    (h : AntidiagonalUnaryRigidIndex D) (w : AntidiagonalDiscClass →+ Additive kˣ) (i z : Fin 2) :
    weightedUnaryCount D (antidiagonalUnary_finite D h) w i z = 0 := by
  have hc : D.integralClassCount (antidiagonalUnary_finite D h) i z = 0 := by
    ext B
    rw [D.integralClassCount_coeff]
    let := antidiagonalUnary_isEmpty D h i z
    simp
  simp [weightedUnaryCount, hc]

variable {k : Type} [Field k] [CharP k 2]
  (h : AntidiagonalUnaryRigidIndex D) (w : AntidiagonalDiscClass →+ Additive kˣ)

/-- The count complex of the supplied antidiagonal unary solutions. -/
abbrev antidiagonalUnaryComplex : FloerTensor.PeriodicComplex k :=
  unaryPearlComplex D (antidiagonalUnary_finite D h) w
    (fun i ↦ (antidiagonalPearlDegree i : ZMod 2)) (antidiagonalUnary_weightedCount_eq_zero D h w)

theorem antidiagonalUnaryComplex_even_nonzero :
    Nontrivial ((antidiagonalUnaryComplex D h w).homology 0) :=
  unaryPearlComplex_homology_nontrivial _ _ _ (fun i : Fin 2 ↦ (antidiagonalPearlDegree i : ZMod 2))
    _ (p := 0) 0 (by decide)

end JainFirst.PaperFaithful.Pearl
