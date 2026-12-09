module

public import JainFirst.PaperFaithful.RootThetaZero
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.CharP.Algebra
public import TauCeti.Algebra.Homology.SquareZero
import all JainFirst.PaperFaithful.RootThetaZero

/-!
# A binary-action shortcut does not supply Smith's mixed Hochschild comparison

The scalar action on a finite free, square-zero, rank-two mixed module can kill a
nonzero scalar in endomorphism homology. Here the coefficient ring is the dual numbers,
the odd differential is multiplication by epsilon followed by the parity swap, and
epsilon times identity is the boundary of an explicit odd endomorphism.

This is an algebraic diagnostic for AD09. It is not asserted to be a geometric pearl
model, and it does not contradict Theorem C, whose target is the full mixed Hochschild
complex. In particular the native binary chain map in `RootThetaZero` is insufficient
to replace that theorem's target by the endomorphism complex.
-/

public noncomputable section

open LinearMap
open scoped DualNumber

namespace JainFirst.PaperFaithful

private instance dualNumberCharTwo (k : Type) [Field k] [CharP k 2] : CharP k[ε] 2 :=
  charP_of_injective_algebraMap (algebraMap k k[ε]).injective 2

section General

variable {R : Type} [CommRing R]

private def swapDifferential (r : R) : Module.End R (R × R) :=
  (r • LinearMap.snd R R R).prod (r • LinearMap.fst R R R)

private def lowerHomotopy : Module.End R (R × R) :=
  (0 : (R × R) →ₗ[R] R).prod (LinearMap.fst R R R)

private theorem swapDifferential_square (r : R) (hr : r * r = 0) :
    swapDifferential r ∘ₗ swapDifferential r = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [swapDifferential, smul_eq_mul, ← mul_assoc, hr]

private theorem lowerHomotopy_boundary (r : R) :
    smithEndDifferential (swapDifferential r) lowerHomotopy = r • LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [smithEndDifferential, swapDifferential, lowerHomotopy]

private theorem scalarIdentity_ne_zero (r : R) (hr : r ≠ 0) :
    (r • LinearMap.id : Module.End R (R × R)) ≠ 0 := by
  intro h
  have he := congrArg (fun f : Module.End R (R × R) ↦ (f (1, 0)).1) h
  exact hr (by simpa using he)

/-- AD09: even a free rank-two square-zero mixed complex need not detect its scalar
ring through endomorphism homology. The nonzero scalar is the dual-number epsilon;
all differentials and its boundary witness are constructed, rather than assumed. -/
theorem exists_nonzero_scalar_endBoundary (k : Type) [Field k] [CharP k 2] :
    ∃ (d h : Module.End k[ε] (k[ε] × k[ε])) (r : k[ε]),
      r ≠ 0 ∧ d ∘ₗ d = 0 ∧
        (r • LinearMap.id : Module.End k[ε] (k[ε] × k[ε])) ≠ 0 ∧
        smithEndDifferential d h = r • LinearMap.id := by
  have he : (ε : k[ε]) ≠ 0 := by
    intro he
    have hs := congrArg TrivSqZeroExt.snd he
    simp at hs
  exact ⟨swapDifferential ε, lowerHomotopy, ε, he,
    swapDifferential_square _ (DualNumber.eps_mul_eps), scalarIdentity_ne_zero _ he,
    lowerHomotopy_boundary _⟩

private theorem scalarAction_chain [CharP R 2] (d : Module.End R (R × R)) :
    LinearMap.lsmul R (R × R) ∘ₗ (0 : Module.End R R) =
      smithEndDifferential d ∘ₗ LinearMap.lsmul R (R × R) := by
  refine LinearMap.ext fun r ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.map_zero,
    smithEndDifferential_apply, LinearMap.lsmul_apply]
  rw [map_smul, ← two_smul R, CharTwo.two_eq_zero, zero_smul]

private theorem endDifferential_square_of_zero [CharP R 2]
    (d : Module.End R (R × R)) (hd : d ∘ₗ d = 0) :
    smithEndDifferential d ∘ₗ smithEndDifferential d = 0 :=
  smithEndDifferential_sq_of_scalar d (0 : R)
    (hd.trans (zero_smul R (LinearMap.id : Module.End R (R × R))).symm)

private theorem dualNumber_identity_not_boundary (k : Type) [Field k]
    (h : Module.End k[ε] (k[ε] × k[ε])) :
    smithEndDifferential (swapDifferential (ε : k[ε])) h ≠ LinearMap.id := by
  intro he
  have hlin := h.map_smul (ε : k[ε]) (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at hlin
  have hx := congrArg
    (fun f : Module.End k[ε] (k[ε] × k[ε]) ↦ TrivSqZeroExt.fst ((f (1, 0)).1)) he
  simp [smithEndDifferential, swapDifferential, hlin] at hx

private theorem dualNumber_endHomology_nontrivial (k : Type) [Field k] [CharP k 2] :
    let d := swapDifferential (ε : k[ε])
    let hd : d ∘ₗ d = 0 := swapDifferential_square _ DualNumber.eps_mul_eps
    Nontrivial ((smithEndDifferential d).homology
      (endDifferential_square_of_zero d hd)) := by
  dsimp only
  let d := swapDifferential (ε : k[ε])
  have hd : d ∘ₗ d = 0 := swapDifferential_square _ DualNumber.eps_mul_eps
  let δ := smithEndDifferential d
  have hδ : δ ∘ₗ δ = 0 :=
    endDifferential_square_of_zero d hd
  have hid : δ LinearMap.id = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    change d x + d x = 0
    rw [← two_smul k[ε], CharTwo.two_eq_zero, zero_smul]
  let z : LinearMap.ker δ := ⟨LinearMap.id, hid⟩
  have hz : δ.homologyπ hδ z ≠ 0 := by
    intro hz
    obtain ⟨h, hh⟩ := (homologyπ_eq_zero_iff δ hδ z).mp hz
    exact dualNumber_identity_not_boundary k h hh
  exact nontrivial_of_ne _ _ hz

/-- AD09: the scalar action can fail to be injective on homology even when the actual
endomorphism homology is nontrivial. The source scalar epsilon survives its zero
differential and becomes the explicitly constructed target boundary. This excludes a
binary-action replacement of the full mixed Hochschild target without an extra theorem. -/
theorem scalarAction_homology_counterexample (k : Type) [Field k] [CharP k 2] :
    ∃ (d : Module.End k[ε] (k[ε] × k[ε]))
      (hδ : smithEndDifferential d ∘ₗ smithEndDifferential d = 0)
      (hf : LinearMap.lsmul k[ε] (k[ε] × k[ε]) ∘ₗ (0 : Module.End k[ε] k[ε]) =
        smithEndDifferential d ∘ₗ LinearMap.lsmul k[ε] (k[ε] × k[ε])),
      d ∘ₗ d = 0 ∧ Nontrivial ((smithEndDifferential d).homology hδ) ∧
      ¬ Function.Injective (homologyMap (LinearMap.lsmul k[ε] (k[ε] × k[ε]))
        (show (0 : Module.End k[ε] k[ε]) ∘ₗ 0 = 0 by simp) hδ
        hf) := by
  let d := swapDifferential (ε : k[ε])
  have hd : d ∘ₗ d = 0 := swapDifferential_square _ DualNumber.eps_mul_eps
  have hδ := endDifferential_square_of_zero d hd
  refine ⟨d, hδ, scalarAction_chain d, hd, dualNumber_endHomology_nontrivial k, ?_⟩
  rw [homologyMap_injective_iff]
  intro hi
  have he : (ε : k[ε]) ∈ LinearMap.range (0 : Module.End k[ε] k[ε]) :=
    hi ε (by simp) ⟨lowerHomotopy, lowerHomotopy_boundary _⟩
  have he0 : (ε : k[ε]) = 0 := by
    simpa only [LinearMap.range_zero, Submodule.mem_bot] using he
  have hs := congrArg TrivSqZeroExt.snd he0
  simp at hs

end General

end JainFirst.PaperFaithful
