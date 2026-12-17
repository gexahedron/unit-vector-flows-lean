module

public import JainFirst.CliffordDivisorCounts
public import JainFirst.CliffordClosedOpenCompletion
import all JainFirst.CliffordClosedOpenCompletion
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.EquatorDisc
import all JainFirst.EquatorTorusWeights

/-!
# The Clifford normalization in the Smith comparison premises

The algebraic map into the Jacobian is now computed and bijective. For the geometric map,
the count formula, multiplicativity under the supplied cohomology identification, and
that identification itself are the remaining explicit inputs. For the completed Smith
square the only additional input about its length-zero side is its identification with
the normalized completed algebraic map; injectivity of that side is proved here.

The actual mixed complexes, filtered comparison, associated graded bijectivity on EVERY
piece, and the completed square remain the open inputs of the earlier SMC card. This file
does not construct Theta or prove its gluing identities.
-/

public noncomputable section

open CategoryTheory LinearMap JainFirst.EquatorJacobian JainFirst.Floer
open scoped TensorProduct

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {n : ℕ}

private theorem sphereEquator_iff_round_coordinate_zero (x : OnePoint ℂ) :
    x ∈ sphereEquator ↔ (OnePoint.homeomorphSphere x : Vec3) 2 = 0 := by
  rw [OnePoint.coe_homeomorphSphere]
  change x ∈ sphereEquator ↔ OnePoint.sphereCoords x 2 = 0
  induction x using OnePoint.rec with
  | infty => simp [sphereEquator, OnePoint.sphereCoords_infty]
  | coe z =>
    have hnorm : (z : OnePoint ℂ) ∈ sphereEquator ↔ ‖z‖ = 1 := by
      constructor
      · rintro ⟨w, hw⟩
        rw [← OnePoint.coe_injective hw]
        simp
      · intro h
        exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩
    rw [hnorm, OnePoint.sphereCoords_coe]
    change ‖z‖ = 1 ↔ (1 + Complex.normSq z)⁻¹ * (Complex.normSq z - 1) = 0
    have hden : (1 + Complex.normSq z)⁻¹ ≠ 0 :=
      inv_ne_zero (by linarith [Complex.normSq_nonneg z])
    rw [mul_eq_zero, or_iff_right hden, sub_eq_zero, Complex.normSq_eq_norm_sq]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg z) zero_le_one).symm

/-- The torus whose hemisphere discs were counted is exactly the project's round Clifford
torus under the existing sphere-coordinate homeomorphism used for the background weights. -/
theorem equatorRoundProduct_mem_cliffordTorus_iff (x : Fin n → OnePoint ℂ) :
    equatorRoundProduct n x ∈ cliffordTorus (Fin n) ↔ x ∈ equatorTorus n := by
  rw [mem_equatorTorus_iff]
  change (∀ i, (OnePoint.homeomorphSphere (x i) : Vec3) 2 = 0) ↔
    ∀ i, x i ∈ sphereEquator
  exact forall_congr' fun i ↦ (sphereEquator_iff_round_coordinate_zero (x i)).symm

/-- The actual uncompleted geometric map is bijective from the precise divisor-count
formula and its algebra compatibility under the given cohomology identification. -/
theorem geometricLengthZero_bijective_of_divisorCounts (q : Fin n → K)
    (hq : ∀ i, q i ≠ 0) (p : Fin n → Circle)
    (C : LaurentTorusComplex (Fin n) K)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[Laurent (Fin n) K] LaurentJacobian q)
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hcount : DivisorDiscFormula q p (identify ∘ co)) : Function.Bijective co :=
  lengthZero_bijective_of_normalization hq C co identify COJac hAlg
    (cliffordLengthZeroNormalization_of_divisorDiscFormula q p C co identify hcount)

/-- The same geometric inputs and vanishing odd cohomology discharge both older cards
needed for bijectivity of the actual scalar-extension closed-open map. -/
theorem geometricCompletedLengthZero_bijective_of_divisorCounts [CharP K 2]
    (roots : Fin n → Kˣ) {q : Fin n → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (p : Fin n → Circle)
    (C : LaurentTorusComplex (Fin n) K)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[Laurent (Fin n) K] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hcount : DivisorDiscFormula q p (identify ∘ co)) :
    Function.Bijective (completedClosedOpen roots C co) :=
  completed_lengthZero_bijective_of_normalization roots hroot C co identify hOdd COJac hAlg
    (cliffordLengthZeroNormalization_of_divisorDiscFormula q p C co identify hcount)

section CompletedIdentification

variable {ι : Type} [Fintype ι] [CharP K 2] {q : ι → K}

local notation "S" => Laurent ι K

/-- The completed cohomology identification induced by an actual uncompleted S-linear
Jacobian identification. This uses the canonical flat base-change and tensor quotient maps. -/
def completedEvenIdentification (roots : ι → Kˣ) (C : LaurentTorusComplex ι K)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q) :
    ((JainFirst.periodicBaseChange S (Completion roots)).obj C).homology 0
      ≃ₗ[Completion roots] CompletedJacobian roots q :=
  (completedPeriodicCohomologyIso roots C 0).toLinearEquiv.symm ≪≫ₗ
    identify.baseChange S (Completion roots) ≪≫ₗ jacobianTensorEquiv roots q

/-- The actual scalar-extension closed-open map agrees with the canonical completed
Jacobian map under the induced identification. No new compatibility hypothesis is needed. -/
theorem completedEvenIdentification_completedClosedOpen (roots : ι → Kˣ)
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (C : LaurentTorusComplex ι K)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q) (a : SphereQuantumPresentation q) :
    completedEvenIdentification roots C identify (completedClosedOpen roots C co a) =
      jacobianBaseChangeEquiv roots hroot (identify (co a)) := by
  let eC := (completedPeriodicCohomologyIso roots C 0).toLinearEquiv
  change jacobianTensorEquiv roots q (identify.baseChange S (Completion roots) _ _
    (eC.symm (eC (1 ⊗ₜ[S] co a)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]
  exact jacobianTensorEquiv_one_tmul_eq roots hroot (identify (co a))

/-- Under the explicit geometric algebra law and divisor normalization, the ACTUAL
completed map becomes `completedQuantumJacobianEquiv`. This supplies the periodic
version of the normalized-map premise in the adic Smith square below. -/
theorem completedEvenIdentification_normalized (roots : ι → Kˣ)
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (C : LaurentTorusComplex ι K)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify) (a : SphereQuantumPresentation q) :
    completedEvenIdentification roots C identify (completedClosedOpen roots C co a) =
      completedQuantumJacobianEquiv roots hroot a := by
  rw [completedEvenIdentification_completedClosedOpen roots hroot]
  have he : COJac = quantumToJacobian q := closedOpen_eq_quantumToJacobian COJac
    (fun i ↦ (hAlg _).symm.trans (hNorm i))
  rw [hAlg, he]
  rfl

end CompletedIdentification

section AdicSquare

variable {ι : Type} [Fintype ι] [CharP K 2]
  {A M N HH : Type*} [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
  [AddCommGroup HH] [Module K HH]

/-- Smith's adic injectivity transfer with the length-zero injectivity premise
discharged by the computed Clifford algebra. All remaining comparison hypotheses are
the actual differentials, chain map, graded quasi-isomorphisms, square, and the explicit
identification of the actual completed length-zero map with the normalized map.
The source is the polynomial quantum algebra over `K`, with no extra tensor over `K`. -/
theorem closedOpen_injective_of_normalized_adic_square (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i)
    (I : Ideal A) [IsAdicComplete I M] [IsAdicComplete I N]
    (d : Module.End A M) (e : Module.End A N) (Theta : M →ₗ[A] N)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hTheta : Theta ∘ₗ d = e ∘ₗ Theta)
    (hgr : ∀ r, Function.Bijective
      (homologyMap
        (SmithComparison.gradedMap (SmithComparison.adicFiltration I M)
          (SmithComparison.adicFiltration I N) Theta
          (SmithComparison.preserves_adicFiltration I Theta) r)
        (SmithComparison.gradedMap_square _ d hd
          (SmithComparison.preserves_adicFiltration I d) r)
        (SmithComparison.gradedMap_square _ e he
          (SmithComparison.preserves_adicFiltration I e) r)
        (SmithComparison.gradedMap_comm _ _ d e Theta hTheta
          (SmithComparison.preserves_adicFiltration I d)
          (SmithComparison.preserves_adicFiltration I e)
          (SmithComparison.preserves_adicFiltration I Theta) r)))
    (completedCOZero : SphereQuantumPresentation q →ₗ[K] d.homology hd)
    (target : CompletedJacobian roots q ≃ₗ[K] d.homology hd)
    (hModel : completedCOZero = target.toLinearMap ∘ₗ
      (completedQuantumJacobianEquiv roots hroot).toLinearMap)
    (CO : SphereQuantumPresentation q →ₗ[K] HH) (Phi : HH →ₗ[K] e.homology he)
    (hSquare : (homologyMap Theta hd he hTheta).restrictScalars K ∘ₗ completedCOZero =
      Phi ∘ₗ CO) : Function.Injective CO := by
  apply SmithComparison.closedOpen_injective_of_adic_comparison I d e Theta hd he hTheta
    hgr completedCOZero CO Phi ?_ hSquare
  rw [hModel]
  exact target.injective.comp (completedQuantumJacobianEquiv roots hroot).injective

end AdicSquare

end JainFirst.CliffordClosedOpen
