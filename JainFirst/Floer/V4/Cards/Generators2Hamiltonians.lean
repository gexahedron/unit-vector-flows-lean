module

public import JainFirst.Floer.V4.Cards.Generators2Tangents
public import JainFirst.Floer.V4.Cards.GeneratorsSelection
public import TauCeti.Geometry.Symplectic.Cotangent.ExactGraphTranslation
public import TauCeti.Geometry.Symplectic.Cotangent.Intersection
import all JainFirst.Floer.V4.Cards.Generators2Tangents
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Retaining the reference structure and the self-pair cotangent model

Changing only the Hamiltonian of a strip datum retains its reference complex structure
literally. The actual chord flow and its endpoint nondegeneracy depend only on that
Hamiltonian. Thus local nondegenerate Hamiltonian existence never requires changing J.
For an already transverse pair the zero Hamiltonian suffices.

The exact cotangent translation supplies the self-pair endpoint calculation: endpoints
on the zero section are exactly critical points, and the linearized endpoint equation
is injective when the Hessian is invertible. These are local cotangent assertions.
A neighbourhood realization and a global cutoff preserving all relevant trajectories
are still required to obtain a Hamiltonian on the compact ambient manifold.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Use a candidate Hamiltonian with exactly the reference almost complex structure. -/
def withReferenceStructure (reference candidate : StripData form) : StripData form :=
  { reference with hamiltonian := candidate.hamiltonian }

/-- The reference structure is retained at every real strip time. -/
theorem withReferenceStructure_complexStructure (reference candidate : StripData form) :
    (withReferenceStructure reference candidate).complexStructure = reference.complexStructure := by
  rfl

/-- Equality of Hamiltonians gives equality of the actual flows at all real times. -/
theorem chordFlow_congr_hamiltonian (P Q : StripData form)
    (hH : P.hamiltonian = Q.hamiltonian) (s t : ℝ) (x : M) :
    chordFlow P s t x = chordFlow Q s t x := by
  unfold chordFlow chordVectorField
  rw [hH]

/-- Retaining the reference structure changes none of the candidate's actual flow. -/
theorem withReferenceStructure_chordFlow (reference candidate : StripData form)
    (s t : ℝ) (x : M) :
    chordFlow (withReferenceStructure reference candidate) s t x =
      chordFlow candidate s t x :=
  chordFlow_congr_hamiltonian _ _ rfl s t x

variable {E₀ E₁ H₀ H₁ A B : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₀] [TopologicalSpace H₁]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace H₀ A] [ChartedSpace H₁ B]

/-- Actual endpoint nondegeneracy depends only on the Hamiltonian, with no condition on J. -/
theorem nondegenerateChordEndpoints_congr_hamiltonian (P Q : StripData form)
    (hH : P.hamiltonian = Q.hamiltonian) (i₀ : A → M) (i₁ : B → M) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁ ↔
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) Q i₀ i₁ := by
  have hf : chordFlow P = chordFlow Q := by
    funext s t x
    exact chordFlow_congr_hamiltonian P Q hH s t x
  simp only [NondegenerateChordEndpoints, chordEndpointPairs, chordEndpointDifference, hf]

/-- Local existence with the fixed reference J is equivalent to Hamiltonian existence
without a J restriction. This applies to self-pairs as well as distinct pairs. -/
theorem exists_nondegenerate_with_reference_iff (reference : StripData form)
    (i₀ : A → M) (i₁ : B → M) :
    (∃ P : StripData form, P.complexStructure = reference.complexStructure ∧
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁) ↔
      ∃ P : StripData form, NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁ := by
  constructor
  · rintro ⟨P, _hJ, hnd⟩
    exact ⟨P, hnd⟩
  · rintro ⟨P, hnd⟩
    exact ⟨withReferenceStructure reference P, rfl,
      (nondegenerateChordEndpoints_congr_hamiltonian _ P rfl i₀ i₁).mpr hnd⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]

/-- The actual flow of a globally zero Hamiltonian is the identity. -/
theorem chordFlow_of_zero (P : StripData form) (hform : form.IsNondegenerate)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (s t : ℝ) (x : M) :
    chordFlow P s t x = x := by
  apply timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((chordVectorField_smooth P hform).of_le (by simp))
  intro u
  have he : (fun y ↦ P.hamiltonian (u, y)) = fun _ ↦ (0 : ℝ) := funext (hH u)
  simp only [chordVectorField, he, SmoothTwoForm.hamiltonianVectorField_const]

/-- On a transverse pair the zero Hamiltonian is nondegenerate and retains the reference J. -/
theorem zeroStripHamiltonian_nondegenerate (P : StripData form)
    (hform : form.IsNondegenerate) (i₀ : A → M) (i₁ : B → M)
    (h₀ : MDifferentiable I₀ I i₀) (h₁ : MDifferentiable I₁ I i₁)
    (hinj₀ : ∀ a, Injective (mfderiv I₀ I i₀ a))
    (hinj₁ : ∀ b, Injective (mfderiv I₁ I i₁ b))
    (htrans : ∀ a b, i₀ a = i₁ b →
      Disjoint (LinearMap.range (mfderiv I₀ I i₀ a).toLinearMap)
        (LinearMap.range (chordTerminalTangentMap (I := I) (I₁ := I₁) i₁ b).toLinearMap)) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁)
      (zeroStripHamiltonian P) i₀ i₁ := by
  have hf : chordFlow (zeroStripHamiltonian P) 0 1 = id :=
    funext fun x ↦ chordFlow_of_zero _ hform (fun _ _ ↦ rfl) 0 1 x
  apply (nondegenerateChordEndpoints_iff_disjoint _ hform i₀ i₁ h₀ h₁ hinj₀ hinj₁).mpr
  intro p hp
  have he : i₀ p.1 = i₁ p.2 := by
    simpa only [chordEndpointPairs, mem_setOf_eq, hf, id_eq] using hp
  simpa only [chordTransportedTangentMap, hf, mfderiv_id,
    ContinuousLinearMap.id_comp] using htrans p.1 p.2 he

section Cotangent

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Hamiltonian `ε f ∘ π` generates the vertical field of the exact translation. -/
theorem cotangentBaseHamiltonian_vectorField [FiniteDimensional ℝ W]
    {f : W → ℝ} (ε : ℝ) (x : W × StrongDual ℝ W)
    (hf : DifferentiableAt ℝ f x.1) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (fun q : W × StrongDual ℝ W ↦ ε * f q.1) x =
        (0, (-ε) • fderiv ℝ f x.1) := by
  apply Eq.symm
  apply (SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).mpr
  intro v
  rw [strongDualCotangentSymplecticForm_apply,
    ((hf.hasFDerivAt.comp x hasFDerivAt_fst).const_mul ε).fderiv]
  simp

/-- The explicit translation is an actual integral curve of `ε f ∘ π`, for all real times. -/
theorem hasDerivAt_cotangentBaseHamiltonian_flow [FiniteDimensional ℝ W]
    {f : W → ℝ} (ε t : ℝ) (x : W × StrongDual ℝ W)
    (hf : DifferentiableAt ℝ f x.1) :
    HasDerivAt (fun s ↦ cotangentExactGraphTranslation f (s * ε) x)
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun q : W × StrongDual ℝ W ↦ ε * f q.1)
        (cotangentExactGraphTranslation f (t * ε) x)) t := by
  have he : (fun s ↦ cotangentExactGraphTranslation f (s * ε) x) =
      fun s : ℝ ↦ (x.1, x.2 - (s * ε) • fderiv ℝ f x.1) := by
    funext s
    ext v <;> simp
  rw [cotangentBaseHamiltonian_vectorField ε _ (by simpa using hf), he]
  simpa using (hasDerivAt_const t x.1).prodMk
    ((hasDerivAt_const t x.2).sub
      (((hasDerivAt_id t).mul_const ε).smul_const (fderiv ℝ f x.1)))

/-- The actual coincidence equation for translating a cotangent zero section by `ε df`. -/
def cotangentSelfEndpoint (f : W → ℝ) (ε : ℝ) (p : W × W) : W × StrongDual ℝ W :=
  cotangentExactGraphTranslation f ε (p.1, 0) - (p.2, 0)

/-- Exact coordinate formula, including the sign of the vertical cotangent translation. -/
theorem cotangentSelfEndpoint_apply (f : W → ℝ) (ε : ℝ) (p : W × W) :
    cotangentSelfEndpoint f ε p = (p.1 - p.2, (-ε) • fderiv ℝ f p.1) := by
  ext v
  · simp [cotangentSelfEndpoint]
  · simp [cotangentSelfEndpoint, neg_mul]

/-- At any nonzero scale, self-pair endpoints are exactly diagonal critical points. -/
theorem cotangentSelfEndpoint_eq_zero_iff (f : W → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (p : W × W) :
    cotangentSelfEndpoint f ε p = 0 ↔ p.1 = p.2 ∧ fderiv ℝ f p.1 = 0 := by
  rw [cotangentSelfEndpoint_apply, Prod.mk_eq_zero, sub_eq_zero,
    smul_eq_zero, or_iff_right (neg_ne_zero.mpr hε)]

/-- An invertible Hessian gives zero kernel of the actual cotangent self-endpoint derivative. -/
theorem injective_fderiv_cotangentSelfEndpoint {f : W → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (p : W × W) (hdf : DifferentiableAt ℝ (fderiv ℝ f) p.1)
    (hess : Injective (fderiv ℝ (fderiv ℝ f) p.1)) :
    Injective (fderiv ℝ (cotangentSelfEndpoint f ε) p) := by
  have he : cotangentSelfEndpoint f ε =
      fun q : W × W ↦ (q.1 - q.2, (-ε) • fderiv ℝ f q.1) :=
    funext (cotangentSelfEndpoint_apply f ε)
  rw [he, ((hasFDerivAt_fst.sub hasFDerivAt_snd).prodMk
    ((hdf.hasFDerivAt.comp p hasFDerivAt_fst).const_smul (-ε))).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv₂ : (-ε) • fderiv ℝ (fderiv ℝ f) p.1 v.1 = 0 := congrArg Prod.snd hv
  have hv₁ : v.1 - v.2 = 0 := congrArg Prod.fst hv
  have hh : fderiv ℝ (fderiv ℝ f) p.1 v.1 = 0 :=
    (smul_eq_zero.mp hv₂).resolve_left (neg_ne_zero.mpr hε)
  have h₁ : v.1 = 0 := hess (by simpa using hh)
  exact Prod.ext h₁ (by simpa [h₁] using hv₁.symm)

/-- Morse nondegeneracy proves self-endpoint nondegeneracy at every actual solution
of the cotangent model. No hypothesis asserts the desired derivative injectivity. -/
theorem cotangentSelfEndpoint_nondegenerate {f : W → ℝ}
    (hf : ∀ x, fderiv ℝ f x = 0 → IsNondegenerateCriticalPoint f x)
    {ε : ℝ} (hε : ε ≠ 0) (p : W × W) (hp : cotangentSelfEndpoint f ε p = 0) :
    Injective (fderiv ℝ (cotangentSelfEndpoint f ε) p) := by
  have hc := hf p.1 ((cotangentSelfEndpoint_eq_zero_iff f hε p).mp hp).2
  exact injective_fderiv_cotangentSelfEndpoint hε p
    (hc.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt hc.isInvertible.injective

end Cotangent

end JainFirst.Floer.V4
