module

public import JainFirst.Floer.V4.Cards.Generators2Branes
public import JainFirst.Floer.V4.PairExistence.SpherePairRotation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.SphereIntersection
import all TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Common infinitesimal rotations of actual trine tangents

The differential of the regular-level inclusion takes values in the kernel
of the moment map differential. Since this kernel is Lagrangian, it is
exactly the tangent to the diagonal rotation orbit.
-/

public noncomputable section

open Function Manifold Matrix Metric WithLp LieAlgebra.Orthogonal TauCeti
open scoped ContDiff Manifold BigOperators RealInnerProductSpace

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem contMDiff_trineLevel_val :
    ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
  isLagrangianEmbedding_trineLevel.isImmersion.contMDiff

/-- The differential of the actual level inclusion takes values in the
moment-map kernel. -/
theorem trineLevel_differential_mem_momentKernel (p : TrineLevel) (v : TangentSpace Iₜ p) :
    mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v ∈
      LinearMap.ker (isMomentMap_trineMoment.differential p.val) := by
  rw [LinearMap.mem_ker]
  apply trineRotationBasis.ext
  intro i
  rw [SmoothTwoForm.IsMomentMap.differential_apply, mvfderiv_apply_eq_mfderiv_apply,
    LinearMap.zero_apply]
  let f : TrineProduct → ℝ := fun q ↦ trineMoment q (trineRotationBasis i)
  have hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f :=
    isMomentMap_trineMoment.contMDiff (trineRotationBasis i)
  change mfderiv I₃ (𝓘(ℝ, ℝ)) f p.val
    (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v) = 0
  rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp p
    (hf.mdifferentiableAt (by simp)) (contMDiff_trineLevel_val.mdifferentiableAt (by simp))]
  have hconst : f ∘ (Subtype.val : TrineLevel → TrineProduct) = fun _ ↦ 0 := by
    funext q
    exact congrFun q.property i
  rw [hconst, mfderiv_const]
  rfl

/-- A single infinitesimal diagonal rotation realizes each actual trine
tangent in the three sphere factors. -/
theorem exists_trineLevel_infinitesimalRotation (p : TrineLevel) (v : TangentSpace Iₜ p) :
    ∃ a : Fin 3 → ℝ,
      trineRotationAction (soThreeEquiv ℝ a) p.val =
        mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v := by
  have hz : trineMoment p.val = 0 := (trineMomentCoordinates_eq_zero_iff p.val).1 p.property
  have hLag := trineMoment_ker_isLagrangian p.val hz
  have horbit := isMomentMap_trineMoment.symplecticFormAt_orthogonal_ker_differential
    isSymplectic_trineProductForm.isNondegenerate (x := p.val)
  unfold SymplecticForm.IsLagrangian at hLag
  rw [hLag] at horbit
  have hw := trineLevel_differential_mem_momentKernel p v
  rw [horbit] at hw
  obtain ⟨A, hA⟩ := (trineRotationAction.mem_orbitTangent_iff p.val).1 hw
  obtain ⟨a, rfl⟩ := (soThreeEquiv ℝ).surjective A
  exact ⟨a, hA⟩

/-- The raw physical velocity of a sphere component of a native trine tangent. -/
def trineLevelRawVelocity (p : TrineLevel) (v : TangentSpace Iₜ p) (i : Fin 3) :
    Fin 3 → ℝ :=
  ofLp (mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) (trineLevelCoordinate p i)
    (mfderiv Iₜ (𝓡 2) (fun q ↦ trineLevelCoordinate q i) p v))

private theorem trineLevelCoordinate_mfderiv_eq_rotation
    (p : TrineLevel) (v : TangentSpace Iₜ p) (a : Fin 3 → ℝ)
    (ha : trineRotationAction (soThreeEquiv ℝ a) p.val =
        mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v) (i : Fin 3) :
    mfderiv Iₜ (𝓡 2) (fun q ↦ trineLevelCoordinate q i) p v =
      sphereRotationAction (soThreeEquiv ℝ a) (trineLevelCoordinate p i) := by
  have hp := contMDiff_trineLevel_val.mdifferentiableAt (x := p) (by simp)
  have hfst : MDifferentiableAt I₃ (𝓡 2) (fun q : TrineProduct ↦ q.1) p.val :=
    mdifferentiableAt_fst
  have hsnd : MDifferentiableAt I₃ ((𝓡 2).prod (𝓡 2)) (fun q : TrineProduct ↦ q.2) p.val :=
    mdifferentiableAt_snd
  have hsndfst : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 2)
      (fun q : UnitSphere × UnitSphere ↦ q.1) p.val.2 := mdifferentiableAt_fst
  have hsndsnd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 2)
      (fun q : UnitSphere × UnitSphere ↦ q.2) p.val.2 := mdifferentiableAt_snd
  fin_cases i
  · change mfderiv Iₜ (𝓡 2) (Prod.fst ∘ (Subtype.val : TrineLevel → TrineProduct)) p v =
      sphereRotationAction (soThreeEquiv ℝ a) p.val.1
    rw [mfderiv_comp p hfst hp, mfderiv_fst]
    change (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v).1 = _
    simpa only [trineRotationAction, InfinitesimalAction.prod_apply, Manifold.prodVectorField_fst]
      using (congrArg Prod.fst ha).symm
  · change mfderiv Iₜ (𝓡 2)
      ((Prod.fst ∘ Prod.snd) ∘ (Subtype.val : TrineLevel → TrineProduct)) p v =
      sphereRotationAction (soThreeEquiv ℝ a) p.val.2.1
    rw [mfderiv_comp p (hsndfst.comp p.val hsnd) hp, mfderiv_comp p.val hsndfst hsnd,
      mfderiv_fst, mfderiv_snd]
    change (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v).2.1 = _
    simpa only [trineRotationAction, InfinitesimalAction.prod_apply, Manifold.prodVectorField_snd,
      Manifold.prodVectorField_fst] using (congrArg (fun w ↦ w.2.1) ha).symm
  · change mfderiv Iₜ (𝓡 2)
      ((Prod.snd ∘ Prod.snd) ∘ (Subtype.val : TrineLevel → TrineProduct)) p v =
      sphereRotationAction (soThreeEquiv ℝ a) p.val.2.2
    rw [mfderiv_comp p (hsndsnd.comp p.val hsnd) hp, mfderiv_comp p.val hsndsnd hsnd,
      mfderiv_snd, mfderiv_snd]
    change (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v).2.2 = _
    simpa only [trineRotationAction, InfinitesimalAction.prod_apply, Manifold.prodVectorField_snd]
      using (congrArg (fun w ↦ w.2.2) ha).symm

/-- In ambient sphere coordinates, the same axis gives all three actual
native coordinate velocities by cross product. -/
theorem exists_trineLevel_commonRotationAxis (p : TrineLevel) (v : TangentSpace Iₜ p) :
    ∃ a : Fin 3 → ℝ, ∀ i,
      trineLevelRawVelocity p v i = a ⨯₃ ofLp (trineLevelCoordinate p i : Vec3) := by
  obtain ⟨a, ha⟩ := exists_trineLevel_infinitesimalRotation p v
  refine ⟨a, fun i ↦ ?_⟩
  rw [trineLevelRawVelocity, trineLevelCoordinate_mfderiv_eq_rotation p v a ha,
    mvfderiv_sphereRotationAction_apply, coe_soThreeEquiv, crossProductMatrix_mulVec, ofLp_toLp]

/-- The sum and Gram relations hold for the actual regular-level points
used in the graph vertex parametrization. -/
theorem trineLevel_raw_coordinates (p : TrineLevel) :
    let x (i : Fin 3) := ofLp (trineLevelCoordinate p i : Vec3)
    (∀ i, x i ⬝ᵥ x i = 1) ∧
      (∀ i j, i ≠ j → x i ⬝ᵥ x j = -(1 / 2 : ℝ)) ∧ ∑ i, x i = 0 := by
  let y (i : Fin 3) : Vec3 := trineLevelCoordinate p i
  have hnorm (i : Fin 3) : ‖y i‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (trineLevelCoordinate p i).property
  have hsum : y 0 + y 1 + y 2 = 0 := by
    have h := (trineMomentCoordinates_eq_zero_iff_mem_trine p.val).1 p.property
    change (∑ i, y i) = 0 at h
    rwa [Fin.sum_univ_three] at h
  have h01 := inner_eq_of_unit_add_add_eq_zero (hnorm 0) (hnorm 1) (hnorm 2) hsum
  have h02 := inner_eq_of_unit_add_add_eq_zero (hnorm 0) (hnorm 2) (hnorm 1)
    (show y 0 + y 2 + y 1 = 0 by simpa only [add_right_comm] using hsum)
  have h12 := inner_eq_of_unit_add_add_eq_zero (hnorm 1) (hnorm 2) (hnorm 0)
    (show y 1 + y 2 + y 0 = 0 by simpa only [add_comm (y 1 + y 2) (y 0), ← add_assoc] using hsum)
  change (∀ i, ofLp (y i) ⬝ᵥ ofLp (y i) = 1) ∧
    (∀ i j, i ≠ j → ofLp (y i) ⬝ᵥ ofLp (y j) = -(1 / 2 : ℝ)) ∧ ∑ i, ofLp (y i) = 0
  refine ⟨fun i ↦ unitSphere_dotProduct_self (trineLevelCoordinate p i), ?_, ?_⟩
  · have h10 : ⟪y 1, y 0⟫ = -(1 / 2) := (real_inner_comm (y 0) (y 1)).trans h01
    have h20 : ⟪y 2, y 0⟫ = -(1 / 2) := (real_inner_comm (y 0) (y 2)).trans h02
    have h21 : ⟪y 2, y 1⟫ = -(1 / 2) := (real_inner_comm (y 1) (y 2)).trans h12
    intro i j hij
    have hread (i j : Fin 3) : ofLp (y i) ⬝ᵥ ofLp (y j) = ⟪y i, y j⟫ := by
      simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hread]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [Fin.sum_univ_three, ← ofLp_add, ← ofLp_add, hsum, ofLp_zero]

end JainFirst.Floer.V4
