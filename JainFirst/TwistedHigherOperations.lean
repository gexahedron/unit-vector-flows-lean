module

public import JainFirst.TwistedHigherPaths
public import JainFirst.TwistedComplexHom
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexShifts

/-!
# Operations and functor components on one-sided twisted complexes

The positive-arity operations insert the twisting matrices between the marked Hom inputs.
They satisfy the parity rules, and their unary terms recover the checked Hom differential
and unary comparison.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'}

variable (C) in
/-- The operations of the twisted Hom quiver, with zero curvature and the marked path
operation in each positive arity. -/
def twistedOperations : (homQuiver C).Operations :=
  fun n T ↦ if n = 0 then 0 else multipleOperation T (φ := id) C.m

/-- The twisted operations have degree `2 - n` in arity `n`. -/
theorem twistedOperations_respectsGrading :
    (twistedOperations C).RespectsGrading := by
  intro n T p x hx
  by_cases hn : n = 0
  · simp only [twistedOperations, ite_eq_left hn, zero_apply, Submodule.zero_mem]
  · change twistedOperations C n T x ∈ homPiece (T 0) (T (Fin.last n)) _
    rw [twistedOperations, ite_eq_right hn, mem_homPiece_iff]
    intro i j
    exact multipleOperation_mem_grade T (φ := id) C.m 2
      (fun _ Y q z hz ↦ C.respectsGrading _ Y q z hz) x p hx i j

/-- The twisted nullary operation vanishes. -/
theorem twistedOperations_curvature (T : C.OneSidedTwistedComplex) :
    (twistedOperations C).curvature T = 0 := by
  simp [ParityLinearQuiver.Operations.curvature, twistedOperations]
  rfl

/-- The unary operation is the original twisted Hom differential. -/
theorem twistedOperations_differential (T S : C.OneSidedTwistedComplex) :
    (twistedOperations C).differential T S = homDifferential T S := by
  apply LinearMap.ext
  intro x
  let z : ∀ e : Fin 1, HomCochains (![T, S] e.castSucc) (![T, S] e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) x
  calc
    _ = twistedOperations C 1 ![T, S] z :=
      MultilinearMap.curryRight_apply (twistedOperations C 1 ![T, S]) (fun e ↦ e.elim0) x
    _ = multipleOperation (![T, S] : Fin 2 → C.OneSidedTwistedComplex) (φ := id) C.m z := by
      rw [twistedOperations, ite_eq_right Nat.one_ne_zero]
      rfl
    _ = matrixHomDifferential T S x := multipleOperation_one (φ := id) C.m T S z
    _ = _ := LinearMap.congr_fun (homDifferential_eq_matrix T S).symm x

variable (F : C.ParityFunctor D)

/-- The marked path components of the pushforward on twisted complexes. -/
def twistedFunctorComponents :
    FunctorComponents (Q := homQuiver C) (Q' := homQuiver D) (map F) :=
  fun n T ↦ if n = 0 then 0 else multipleOperation T F.component

/-- Each positive-arity component of the pushforward has degree `1 - n`. -/
theorem twistedFunctorComponents_mem_grade {n : ℕ} (hn : 0 < n)
    (T : Fin (n + 1) → C.OneSidedTwistedComplex) (p : Fin n → ZMod 2)
    (x : ∀ i : Fin n, HomCochains (T i.castSucc) (T i.succ))
    (hx : ∀ i, x i ∈ homPiece (T i.castSucc) (T i.succ) (p i)) :
    twistedFunctorComponents F n T x ∈
      homPiece (map F (T 0)) (map F (T (Fin.last n))) ((∑ i, p i) + (1 - n : ZMod 2)) := by
  rw [twistedFunctorComponents, ite_eq_right hn.ne', mem_homPiece_iff]
  intro i j
  exact multipleOperation_mem_grade T F.component 1
    (fun hr Y q z hz ↦ F.degree hr Y q z hz) x p hx i j

/-- The first component agrees with the unary chain map used in the filtered comparison. -/
theorem twistedFunctorComponents_first (T S : C.OneSidedTwistedComplex) :
    (twistedFunctorComponents F).first T S = mapHomLinear F T S := by
  apply LinearMap.ext
  intro x
  let z : ∀ e : Fin 1, HomCochains (![T, S] e.castSucc) (![T, S] e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) x
  calc
    _ = twistedFunctorComponents F 1 ![T, S] z :=
      FunctorComponents.first_apply (twistedFunctorComponents F) T S x
    _ = multipleOperation (![T, S] : Fin 2 → C.OneSidedTwistedComplex) F.component z := by
      rw [twistedFunctorComponents, ite_eq_right Nat.one_ne_zero]
      rfl
    _ = _ := multipleOperation_one F.component T S z

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
