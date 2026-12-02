module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.PairingSign
public import JainFirst.Native.StripAnalysis.StripOrientedPairing
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity

/-!
# The pairing degree of two oriented Lagrangian planes (node `cap-degree`, package C, C7/C8)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, (11.20), and §12a: the degree of an intersection point is
the sign of the ordered symplectic pairing of oriented bases of the two Lagrangian planes. For bases `e` of `Λ₀` and
`f` of `Λ₁` we write `pairDegree Ω e f := orientedIntersectionDegree (det [Ω(e_i, f_j)])` (`0` for a positive
determinant, `1` otherwise).

* `basisFrame e`: the frame `ℝ^ι → V` of a basis of a submodule;
* `pairDegree_congr`: `pairDegree Ω e f` depends on `e`, `f` only through their orientations;
* **`pairingDet_pos_iff_of_equiv`**: the sign of the pairing of two frames for a form `Ω₀` tamed by `J₀` on `W` is the
  sign of the pairing of their images under a linear isomorphism `T : W ≃ V` for any form `Ω` on `V` tamed by the
  transported structure, when the second plane is isotropic for both forms and the two planes span (Seidel's convention
  is independent of the tamed form: the forms `Ω` and `T_*Ω₀` are joined by the segment of tamed forms,
  `pairingDet_pos_iff_of_tames`).
-/

public noncomputable section

open Function Matrix Module Set TauCeti

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Native.StripAnalysis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- The frame `ℝ^ι → V` of a basis of a submodule. -/
@[expose] def basisFrame {Λ : Submodule ℝ V} (e : Basis ι ℝ Λ) : (ι → ℝ) →ₗ[ℝ] V :=
  Λ.subtype ∘ₗ e.equivFun.symm.toLinearMap

omit [DecidableEq ι] in
theorem basisFrame_injective {Λ : Submodule ℝ V} (e : Basis ι ℝ Λ) : Injective (basisFrame e) :=
  Λ.injective_subtype.comp e.equivFun.symm.injective

omit [DecidableEq ι] in
theorem range_basisFrame {Λ : Submodule ℝ V} (e : Basis ι ℝ Λ) : LinearMap.range (basisFrame e) = Λ := by
  rw [basisFrame, LinearMap.range_comp, LinearMap.range_eq_top.mpr e.equivFun.symm.surjective,
    Submodule.map_top, Submodule.range_subtype]

/-- **The pairing degree** of oriented bases `e` of `Λ₀` and `f` of `Λ₁`: `0` if the ordered pairing determinant
`det [Ω(e_i, f_j)]` is positive, `1` otherwise. -/
@[expose] def pairDegree (Ω : SymplecticForm V) {Λ₀ Λ₁ : Submodule ℝ V} (e : Basis ι ℝ Λ₀) (f : Basis ι ℝ Λ₁) :
    ZMod 2 :=
  orientedIntersectionDegree (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame f)).det

theorem orientedIntersectionDegree_congr {a b : ℝ} (h : 0 < a ↔ 0 < b) :
    orientedIntersectionDegree a = orientedIntersectionDegree b := by
  unfold orientedIntersectionDegree
  simp only [h]

/-- **The pairing degree depends only on the orientations of the two bases.** -/
theorem pairDegree_congr (Ω : SymplecticForm V) {Λ₀ Λ₁ : Submodule ℝ V} {e e' : Basis ι ℝ Λ₀}
    {f f' : Basis ι ℝ Λ₁} (he : e.orientation = e'.orientation) (hf : f.orientation = f'.orientation) :
    pairDegree Ω e f = pairDegree Ω e' f' := by
  obtain ⟨a, ha, h⟩ := exists_pos_mul_det_symplecticBoundaryPairingMatrix_of_orientedBases Ω
    Λ₀.subtype Λ₁.subtype (Equiv.refl ι) e f e' f'
    (by rw [Equiv.refl_symm, Basis.reindex_refl, he]) (by rw [Equiv.refl_symm, Basis.reindex_refl, hf])
  unfold pairDegree basisFrame
  rw [h]
  exact orientedIntersectionDegree_congr (mul_pos_iff_of_pos_left ha).symm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

omit [Fintype ι] in
/-- The pairing of two frames for `Ω₀` is the pairing of their images for the transported form. -/
theorem symplecticBoundaryPairingMatrix_transport (Ω₀ : SymplecticForm W) (T : W ≃ₗ[ℝ] V)
    (A B : (ι → ℝ) →ₗ[ℝ] W) :
    symplecticBoundaryPairingMatrix (Ω₀.transport T) (T.toLinearMap ∘ₗ A) (T.toLinearMap ∘ₗ B) =
      symplecticBoundaryPairingMatrix Ω₀ A B := by
  ext i j
  exact SymplecticForm.transport_apply_apply Ω₀ T _ _

/-- **The sign of the pairing is read in any chart.** For a form `Ω₀` on `W` tamed by `J₀`, a linear isomorphism
`T : W ≃ V` intertwining `J₀` with a structure `J` tamed by a form `Ω` on `V`, and frames `A`, `B` of `W` whose images
span `V`, with `B` injective and the second plane isotropic for `Ω₀` and for `Ω` after `T`: the pairing determinants of
`(A, B)` for `Ω₀` and of `(T A, T B)` for `Ω` have the same sign. -/
theorem pairingDet_pos_iff_of_equiv (Ω₀ : SymplecticForm W) (J₀ : AlmostComplexStructure W) (h₀ : Ω₀.Tames J₀)
    (T : W ≃ₗ[ℝ] V) (Ω : SymplecticForm V) (J : AlmostComplexStructure V) (h : Ω.Tames J)
    (hT : ∀ w, T (J₀ w) = J (T w)) (A B : (ι → ℝ) →ₗ[ℝ] W)
    (hB : Injective (T.toLinearMap ∘ₗ B))
    (hsup : LinearMap.range (T.toLinearMap ∘ₗ A) ⊔ LinearMap.range (T.toLinearMap ∘ₗ B) = ⊤)
    (hiso₀ : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Ω₀ x y = 0)
    (hiso : ∀ x ∈ LinearMap.range (T.toLinearMap ∘ₗ B), ∀ y ∈ LinearMap.range (T.toLinearMap ∘ₗ B),
      Ω x y = 0) :
    0 < (symplecticBoundaryPairingMatrix Ω₀ A B).det ↔
      0 < (symplecticBoundaryPairingMatrix Ω (T.toLinearMap ∘ₗ A) (T.toLinearMap ∘ₗ B)).det := by
  have hJ : J = J₀.transport T := AlmostComplexStructure.ext fun v ↦ by
    rw [AlmostComplexStructure.transport_apply, hT, LinearEquiv.apply_symm_apply]
  have h₁ : (Ω₀.transport T).Tames J := hJ ▸ h₀.transport T
  rw [← symplecticBoundaryPairingMatrix_transport Ω₀ T A B]
  refine pairingDet_pos_iff_of_tames h₁ h _ _ hB hsup ?_ hiso
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact (SymplecticForm.transport_apply_apply Ω₀ T _ _).trans (hiso₀ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩)

end JainFirst.Unconditional.Polygon.Caps.Degree
