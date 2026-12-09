module

public import JainFirst.PaperFaithful.CO.Smith
public import JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Comparison

/-!
# Transport of the source assertions in the paper-faithful root

The source quantum space, completed universal target, and restricted Hochschild target
need not be definitionally equal to their native presentations. AD09 is therefore a
pair of commuting squares, with an injective comparison on the completed target.
This file proves the transport of Smith C's subspace assertion through those squares.
It does not postulate an identification with Smith's geometric maps.

AD11 similarly transports the special pearl map through chain comparisons. The source
map remains separate from the unary map of the native localized mirror functor.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

section Smith

variable {k Q Qs B Bs H Hs : Type} [Field k]
  [AddCommGroup Q] [Module k Q] [AddCommGroup Qs] [Module k Qs]
  [AddCommGroup B] [Module k B] [AddCommGroup Bs] [Module k Bs]
  [AddCommGroup H] [Module k H] [AddCommGroup Hs] [Module k Hs]

/-- AD09: transport the exact source subspace rule through two actual-map squares.
Injectivity is required of the completed-target comparison, not of native CO.
The equations cannot be replaced by names attached to unrelated linear maps. -/
theorem smithCTransfer_of_source_squares
    (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H)
    (sourceCompleted : Qs →ₗ[k] Bs) (sourceCO : Qs →ₗ[k] Hs)
    (quantum : Q ≃ₗ[k] Qs) (completedComparison : B →ₗ[k] Bs)
    (hochschildComparison : H →ₗ[k] Hs)
    (hcompleted : Function.Injective completedComparison)
    (hcompletedSquare : sourceCompleted ∘ₗ quantum.toLinearMap =
      completedComparison ∘ₗ completed)
    (hcoSquare : sourceCO ∘ₗ quantum.toLinearMap = hochschildComparison ∘ₗ co)
    (hsource : CO.SmithCTransfer sourceCompleted sourceCO) :
    CO.SmithCTransfer completed co := by
  intro V hV
  let W := V.map quantum.toLinearMap
  have hW : Function.Injective (sourceCompleted ∘ₗ W.subtype) := by
    intro a b hab
    obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.mp a.property
    obtain ⟨y, hy, hyb⟩ := Submodule.mem_map.mp b.property
    change quantum x = a.val at hxa
    change quantum y = b.val at hyb
    have hxy : completed x = completed y := hcompleted (by
      have ha := LinearMap.congr_fun hcompletedSquare x
      have hb := LinearMap.congr_fun hcompletedSquare y
      change sourceCompleted a.val = sourceCompleted b.val at hab
      change sourceCompleted (quantum x) = completedComparison (completed x) at ha
      change sourceCompleted (quantum y) = completedComparison (completed y) at hb
      rw [hxa] at ha
      rw [hyb] at hb
      exact ha.symm.trans (hab.trans hb))
    have he : (⟨x, hx⟩ : V) = ⟨y, hy⟩ := hV hxy
    apply Subtype.ext
    exact hxa.symm.trans ((congrArg quantum (congrArg Subtype.val he)).trans hyb)
  have hco := hsource W hW
  intro x y hxy
  let a : W := ⟨quantum x.val, Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  let b : W := ⟨quantum y.val, Submodule.mem_map.mpr ⟨y.val, y.property, rfl⟩⟩
  have hab : sourceCO a.val = sourceCO b.val := by
    have hx := LinearMap.congr_fun hcoSquare x.val
    have hy := LinearMap.congr_fun hcoSquare y.val
    exact hx.trans ((congrArg hochschildComparison hxy).trans hy.symm)
  have he : a = b := hco hab
  apply Subtype.ext
  exact quantum.injective (congrArg (fun t : W ↦ t.val) he)

/-- AD09: source/native identifications and the source assertion supply native
injectivity. The only injective CO input is the completed native count. -/
theorem closedOpen_injective_of_source_squares
    (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H)
    (sourceCompleted : Qs →ₗ[k] Bs) (sourceCO : Qs →ₗ[k] Hs)
    (quantum : Q ≃ₗ[k] Qs) (completedComparison : B →ₗ[k] Bs)
    (hochschildComparison : H →ₗ[k] Hs)
    (hcompleted : Function.Injective completedComparison)
    (hcompletedSquare : sourceCompleted ∘ₗ quantum.toLinearMap =
      completedComparison ∘ₗ completed)
    (hcoSquare : sourceCO ∘ₗ quantum.toLinearMap = hochschildComparison ∘ₗ co)
    (hsource : CO.SmithCTransfer sourceCompleted sourceCO)
    (hnative : Function.Injective completed) : Function.Injective co :=
  CO.injective_of_smithCTransfer completed co
    (smithCTransfer_of_source_squares completed co sourceCompleted sourceCO quantum
      completedComparison hochschildComparison hcompleted hcompletedSquare hcoSquare hsource)
    hnative

end Smith

end JainFirst.PaperFaithful
