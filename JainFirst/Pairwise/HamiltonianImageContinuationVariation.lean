module

public import JainFirst.Floer.ContinuationCore
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Manifold
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Tactic.Abel
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual Hamiltonian parameter directions of native continuation data

Changing the Hamiltonian by a smooth variation supported in the interior
source window preserves the underlying brane labels and the exact cylindrical
end equations. The corresponding change of the *native nonlinear* residual
is affine. At any source point, an arbitrarily localized such variation
realizes any tangent direction, including for a stationary solution.
-/

@[expose] public noncomputable section

open Bundle Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A smooth native Hamiltonian direction, in the same model as the continuation datum. -/
abbrev ContinuationHamiltonian (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] := C^∞⟮(S).prod I, (ℝ × ℝ) × M; 𝓘(ℝ), ℝ⟯

/-- Subtracting the parameter Hamiltonian makes the infinitesimal residual
`J X_K`. Tameness and invariance depend only on the unmodified structure. -/
def ContinuationData.perturbHamiltonian (D : ContinuationData form)
    (K : ContinuationHamiltonian I M) (r : ℝ) : ContinuationData form where
  hamiltonian := ⟨fun p ↦ D.hamiltonian p - r • K p,
    D.hamiltonian.contMDiff.sub ((contDiff_id.const_smul r :
      ContDiff ℝ ∞ (fun x : ℝ ↦ r • x)).contMDiff.comp K.contMDiff)⟩
  complexStructure := D.complexStructure
  tame := D.tame
  invariant := D.invariant

@[simp] theorem ContinuationData.perturbHamiltonian_apply (D : ContinuationData form)
    (K : ContinuationHamiltonian I M) (r : ℝ) (z : ℝ × ℝ) (x : M) :
    (D.perturbHamiltonian K r).hamiltonian (z, x) = D.hamiltonian (z, x) - r • K (z, x) := rfl

/-- A variation supported over `W` leaves the entire original Hamiltonian
slice literally unchanged at each source point outside `W`. -/
theorem ContinuationData.perturbHamiltonian_eq_of_notMem (D : ContinuationData form)
    (K : ContinuationHamiltonian I M) (r : ℝ) {W : Set (ℝ × ℝ)}
    (hK : tsupport (K : (ℝ × ℝ) × M → ℝ) ⊆ W ×ˢ univ) {z : ℝ × ℝ} (hz : z ∉ W)
    (x : M) : (D.perturbHamiltonian K r).hamiltonian (z, x) = D.hamiltonian (z, x) := by
  have h0 : K (z, x) = 0 := image_eq_zero_of_notMem_tsupport (f := K)
    (fun h ↦ hz (hK h).1)
  simp [h0]

/-- The actual native continuation residual, in the tangent fibre at the map
at this source point, without requiring the map itself to be a solution. -/
def continuationNativeResidual (D : ContinuationData form) (u : C(Q, M))
    (z : ℝ × ℝ) : TangentSpace I (stripMap u z) :=
  mfderiv S I (stripMap u) z (1, 0) +
    D.complexStructure.tangentEndomorphism (z, stripMap u z) (continuationTimeDerivative D u z)

/-- The true Hamiltonian direction of the native residual at its unmodified map. -/
def continuationHamiltonianDirection (D : ContinuationData form) (u : C(Q, M))
    (K : ContinuationHamiltonian I M) (z : ℝ × ℝ) : TangentSpace I (stripMap u z) :=
  D.complexStructure.tangentEndomorphism (z, stripMap u z)
    (form.hamiltonianVectorField (fun x ↦ K (z, x)) (stripMap u z))

/-- At every source point the actual nonlinear residual changes by exactly
the given scalar multiple of its geometric Hamiltonian direction. -/
theorem continuationNativeResidual_perturbHamiltonian (D : ContinuationData form)
    (u : C(Q, M)) (K : ContinuationHamiltonian I M) (z : ℝ × ℝ) (r : ℝ) :
    continuationNativeResidual (D.perturbHamiltonian K r) u z =
      continuationNativeResidual D u z + r • continuationHamiltonianDirection D u K z := by
  let x := stripMap u z
  have h₀ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ D.hamiltonian (z, y)) x :=
    ((D.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)).mdifferentiableAt
  have h₁ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ K (z, y)) x :=
    ((K.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)).mdifferentiableAt
  have hX : form.hamiltonianVectorField (fun y ↦ (D.perturbHamiltonian K r).hamiltonian (z, y)) x =
      form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) x -
      r • form.hamiltonianVectorField (fun y ↦ K (z, y)) x := by
    change form.hamiltonianVectorField ((fun y ↦ D.hamiltonian (z, y)) -
      r • (fun y ↦ K (z, y))) x = _
    rw [form.hamiltonianVectorField_sub h₀ (h₁.const_smul r), form.hamiltonianVectorField_const_smul]
  unfold continuationNativeResidual continuationTimeDerivative continuationHamiltonianDirection
  change _ + D.complexStructure.tangentEndomorphism (z, x) (_ - _) = _
  rw [hX]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, map_add, map_neg, map_smul]
  abel

/-- The exact nonlinear affine identity determines the derivative at every
value of the real perturbation parameter, in the actual tangent fibre. -/
theorem hasDerivAt_continuationNativeResidual_perturbHamiltonian (D : ContinuationData form)
    (u : C(Q, M)) (K : ContinuationHamiltonian I M) (z : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (continuationNativeResidual (D.perturbHamiltonian K t) u z : E))
      (continuationHamiltonianDirection D u K z : E) r := by
  let w : E := continuationNativeResidual D u z
  let v : E := continuationHamiltonianDirection D u K z
  have heq : (fun t : ℝ ↦ (continuationNativeResidual (D.perturbHamiltonian K t) u z : E)) =
      fun t ↦ w + t • v := funext fun t ↦ continuationNativeResidual_perturbHamiltonian D u K z t
  rw [heq]
  simpa only [one_smul, id_eq] using ((hasDerivAt_id r).smul_const v).const_add w

/-- Multiplication of a smooth Hamiltonian direction by a source cutoff. -/
def continuationHamiltonianCutoff (b : C^∞⟮S, ℝ × ℝ; 𝓘(ℝ), ℝ⟯)
    (K : ContinuationHamiltonian I M) : ContinuationHamiltonian I M :=
  ⟨fun p ↦ b p.1 • K p, (b.contMDiff.comp contMDiff_fst).smul K.contMDiff⟩

omit [IsManifold I ∞ M] in
/-- The new perturbation inherits compact support in the original window. -/
theorem continuationHamiltonianCutoff_tsupport_subset (b : C^∞⟮S, ℝ × ℝ; 𝓘(ℝ), ℝ⟯)
    (K : ContinuationHamiltonian I M) :
    tsupport (continuationHamiltonianCutoff b K : (ℝ × ℝ) × M → ℝ) ⊆ tsupport (K : (ℝ × ℝ) × M → ℝ) :=
  tsupport_smul_subset_right (fun p : (ℝ × ℝ) × M ↦ b p.1) (K : (ℝ × ℝ) × M → ℝ)

/-- The pointwise residual direction is linear under such source cutoffs. -/
theorem continuationHamiltonianDirection_cutoff (D : ContinuationData form) (u : C(Q, M))
    (b : C^∞⟮S, ℝ × ℝ; 𝓘(ℝ), ℝ⟯) (K : ContinuationHamiltonian I M) (z : ℝ × ℝ) :
    continuationHamiltonianDirection D u (continuationHamiltonianCutoff b K) z =
      b z • continuationHamiltonianDirection D u K z := by
  unfold continuationHamiltonianDirection
  change D.complexStructure.tangentEndomorphism (z, stripMap u z)
    (form.hamiltonianVectorField (b z • fun x ↦ K (z, x)) (stripMap u z)) = _
  rw [form.hamiltonianVectorField_const_smul, map_smul]

variable [FiniteDimensional ℝ E]

/-- The actual Hamiltonian parameter direction is continuous along the
compactified map as a section of the intrinsic tangent bundle. -/
theorem continuous_continuationHamiltonianDirection (hω : form.IsNondegenerate)
    (D : ContinuationData form) (u : C(Q, M)) (K : ContinuationHamiltonian I M)
    (hu : Continuous (stripMap u)) :
    Continuous (fun z ↦ (⟨stripMap u z, continuationHamiltonianDirection D u K z⟩ : TangentBundle I M)) := by
  have hJ := D.complexStructure.contMDiff_tangentEndomorphism.continuous.comp
    (continuous_id.prodMk hu)
  have hK : ContMDiff ((S).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun z x ↦ K (z, x))) := K.contMDiff.of_le (by simp)
  have hX := (hω.contMDiff_hamiltonianVectorField_uncurry (J := S) (n := 0)
    (by simp) hK).continuous.comp (continuous_id.prodMk hu)
  exact hJ.clm_bundle_apply hX

/-- At any source/target point, localized perturbations realize every
residual direction. In particular no condition on the derivative of the map
or injectivity of its time slices is needed. -/
theorem exists_continuationHamiltonianDirection_eq [T2Space M] (hω : form.IsNondegenerate)
    (D : ContinuationData form) (u : C(Q, M)) (z : ℝ × ℝ)
    (v : TangentSpace I (stripMap u z)) {W : Set ((ℝ × ℝ) × M)} (hW : W ∈ 𝓝 (z, stripMap u z)) :
    ∃ K : ContinuationHamiltonian I M, HasCompactSupport (K : (ℝ × ℝ) × M → ℝ) ∧
      tsupport (K : (ℝ × ℝ) × M → ℝ) ⊆ W ∧ continuationHamiltonianDirection D u K z = v := by
  let x := stripMap u z
  let J := D.complexStructure.tangentEndomorphism (z, x)
  obtain ⟨K, hK, hc, hKW, -, hX⟩ := SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq
    (J := S) z x (hω.isInvertible_flat x) (-J v) hW
  refine ⟨⟨uncurry K, hK⟩, hc, hKW, ?_⟩
  change J (form.hamiltonianVectorField (K z) x) = v
  rw [hX, map_neg]
  change -D.complexStructure.tangentEndomorphism (z, x)
    (D.complexStructure.tangentEndomorphism (z, x) v) = v
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]

end JainFirst.Floer
