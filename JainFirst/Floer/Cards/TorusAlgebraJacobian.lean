module

public import JainFirst.Floer.CliffordTorus

/-!
# The Laurent Jacobian card as a property of a complex

`HasLaurentJacobian C q` is a property of the supplied two-periodic complex `C`. It is not a
closed statement: it fails for the zero complex whenever the weights have square roots,
because the Laurent Jacobian is then a local ring. It is invariant under isomorphism of
complexes, and together with `CompletedTorusBaseChange` it determines the cohomology of the
completed complex: the even part is the completed Jacobian and the odd part vanishes.
-/

public noncomputable section

open CategoryTheory JainFirst.EquatorJacobian
open scoped TensorProduct

namespace JainFirst.Floer

variable {k ι : Type} [Field k]

local notation "S" => Laurent ι k

/-- The two-periodic Laurent complex whose terms are zero. -/
def zeroTorusComplex (ι k : Type) [Field k] : LaurentTorusComplex ι k :=
  CochainComplex.of (fun _ ↦ ModuleCat.of (Laurent ι k) PUnit) (fun _ ↦ 0) (fun _ ↦ by simp)

/-- A periodic complex with zero even term has zero even cohomology. -/
theorem subsingleton_homology_zero (C : LaurentTorusComplex ι k) [Subsingleton (C.X 0)] :
    Subsingleton (C.homology 0) :=
  ModuleCat.subsingleton_of_isZero
    (ShortComplex.isZero_homology_of_isZero_X₂ (C.sc 0) (ModuleCat.isZero_of_subsingleton (C.X 0)))

/-- The Laurent Jacobian is nonzero when every weight is a square of a unit. -/
theorem laurentJacobian_nontrivial [CharP k 2] (roots : ι → kˣ) {q : ι → k}
    (hroot : ∀ i, (roots i : k) ^ 2 = q i) : Nontrivial (LaurentJacobian q) :=
  (jacobian_isLocalRing roots hroot).toNontrivial

/-- A complex with zero even term never has the Laurent Jacobian as even cohomology. -/
theorem not_hasLaurentJacobian_of_subsingleton [CharP k 2] (roots : ι → kˣ) {q : ι → k}
    (hroot : ∀ i, (roots i : k) ^ 2 = q i) (C : LaurentTorusComplex ι k)
    [Subsingleton (C.X 0)] : ¬ HasLaurentJacobian C q := by
  rintro ⟨⟨e⟩, -⟩
  have := subsingleton_homology_zero C
  have := laurentJacobian_nontrivial roots hroot
  exact not_subsingleton (LaurentJacobian q) e.symm.toEquiv.subsingleton

/-- The card `HasLaurentJacobian` is not a universal statement about periodic complexes. -/
theorem not_forall_hasLaurentJacobian [CharP k 2] (roots : ι → kˣ) {q : ι → k}
    (hroot : ∀ i, (roots i : k) ^ 2 = q i) :
    ¬ ∀ C : LaurentTorusComplex ι k, HasLaurentJacobian C q := fun h ↦ by
  have : Subsingleton ((zeroTorusComplex ι k).X 0) :=
    inferInstanceAs (Subsingleton PUnit)
  exact not_hasLaurentJacobian_of_subsingleton roots hroot (zeroTorusComplex ι k) (h _)

/-- The Laurent Jacobian property is invariant under isomorphism of complexes. -/
theorem HasLaurentJacobian.of_iso {C D : LaurentTorusComplex ι k} {q : ι → k}
    (h : HasLaurentJacobian C q) (e : C ≅ D) : HasLaurentJacobian D q := by
  obtain ⟨⟨j⟩, h₁⟩ := h
  let e₀ := ((HomologicalComplex.homologyFunctor _ _ 0).mapIso e).toLinearEquiv
  let e₁ := ((HomologicalComplex.homologyFunctor _ _ 1).mapIso e).toLinearEquiv
  exact ⟨⟨e₀.symm.trans j⟩, @Equiv.subsingleton _ _ e₁.symm.toEquiv h₁⟩

/-- The canonical completed complex satisfies the completed base-change card. -/
theorem completedTorusBaseChange_canonical [Finite ι] (roots : ι → kˣ)
    (C : LaurentTorusComplex ι k) :
    CompletedTorusBaseChange roots C
      ((JainFirst.periodicBaseChange (Laurent ι k) (Completion roots)).obj C) :=
  ⟨Iso.refl _⟩

/-- The two algebraic cards determine the cohomology of the completed complex. Its even
cohomology is the completed Jacobian and its odd cohomology vanishes. -/
theorem completedCohomology_of_cards [Finite ι] (roots : ι → kˣ) {q : ι → k}
    (C : LaurentTorusComplex ι k)
    (completed : CochainComplex (ModuleCat (Completion roots)) (ZMod 2))
    (hJac : HasLaurentJacobian C q) (hBC : CompletedTorusBaseChange roots C completed) :
    Nonempty (completed.homology 0 ≃ₗ[Completion roots] CompletedJacobian roots q) ∧
      Subsingleton (completed.homology 1) := by
  obtain ⟨⟨j⟩, h₁⟩ := hJac
  obtain ⟨e⟩ := hBC
  let f (p : ZMod 2) := ((HomologicalComplex.homologyFunctor _ _ p).mapIso e).toLinearEquiv
  let g (p : ZMod 2) := (completedPeriodicCohomologyIso roots C p).toLinearEquiv
  refine ⟨⟨(f 0).symm.trans ((g 0).symm.trans
    ((j.baseChange S (Completion roots) _ _).trans (jacobianTensorEquiv roots q)))⟩, ?_⟩
  have : Subsingleton (Completion roots ⊗[S] C.homology 1) := by
    refine ⟨fun x y ↦ ?_⟩
    have hz (t : Completion roots ⊗[S] C.homology 1) : t = 0 := by
      induction t using TensorProduct.inductionOn with
      | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hz x, hz y]
  exact @Equiv.subsingleton _ _ ((f 1).symm.trans (g 1).symm).toEquiv this

end JainFirst.Floer
