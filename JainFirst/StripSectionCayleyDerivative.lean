module

public import JainFirst.StripSectionConstraints
import all JainFirst.StripSectionCalculus
import all JainFirst.StripSectionCayley
import all JainFirst.StripSectionConstraints
import all TauCeti.Geometry.Symplectic.Cayley.Basic
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# The derivative of the normed section Cayley chart

The inverse chart has derivative `C ↦ 2 J C` at zero in the actual supported
`Cᵏ` norm. This is a bounded linear automorphism of the closed compatible
boundary-value coordinate space. Every admissible infinitesimal variation is
therefore realized by the derivative of this chart, with the exact boundary
condition preserved.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {k : ℕ} {K : Compacts X}

local notation "E" => NormedContDiffMapSupportedIn X R k K

/-- The inverse increment has exactly the derivative `2 A` at the origin in the
supported section norm, for any `Cᵏ` base field in a real Banach algebra. -/
theorem hasFDerivAt_sectionInverseCayley_zero {A : X → R} (hA : ContDiff ℝ k A) :
    HasFDerivAt (sectionInverseCayley (K := K) hA)
      ((2 : ℝ) • supportedBaseMul hA) 0 := by
  have hi : HasFDerivAt (supportedInverseIncrement : E → E)
      (fderiv ℝ supportedInverseIncrement 0) 0 :=
    (contDiffAt_supportedInverseIncrement (n := 1) (f := (0 : E))
      (fun x ↦ by simp)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hzero : supportedInverseIncrement (0 : E) = 0 := by
    simp [supportedInverseIncrement]
  have hm := ((supportedLeftMul : E →L[ℝ] E →L[ℝ] E).hasFDerivAt).clm_apply hi
  simp [hzero] at hm
  have hinner : HasFDerivAt
      (fun C : E ↦ C + supportedLeftMul C (supportedInverseIncrement C))
      (ContinuousLinearMap.id ℝ E) 0 := by
    simpa only [Pi.add_def, id_eq, add_zero] using (hasFDerivAt_id (0 : E)).add hm
  have hd := ((supportedBaseMul hA).hasFDerivAt.comp 0 hinner).const_smul (2 : ℝ)
  simp only [ContinuousLinearMap.comp_id] at hd
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun C ↦ by
    ext x
    simp only [sectionInverseCayley, Pi.smul_apply,
      NormedContDiffMapSupportedIn.coe_smul, Function.comp_apply]

section Compatible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (σ : X → SymplecticForm V) (J : X → AlmostComplexStructure V) (S : Set X)

local notation "Q" => NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K
local notation "A" => fun x ↦ LinearMap.toContinuousLinearMap
  (AlmostComplexStructure.toLinearMap (J x))
local notation "P" => cayleySectionDirections (k := k) (K := K) σ J S

private theorem mul_mem_directions (hJ : ∀ x, (σ x).Invariant (J x))
    (hA : ContDiff ℝ k A) (C : P) : supportedBaseMul hA C.val ∈ P := by
  have hC := (mem_cayleySectionDirections σ J S C.val).1 C.property
  rw [mem_cayleySectionDirections]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [supportedBaseMul_apply]
    have ht : (C.val x).toLinearMap ∈ (σ x).compatibleTangentSpace (J x) :=
      ((σ x).mem_compatibleTangentSpace_iff_isSelfAdjoint (hC.1 x).1).2 (hC.1 x).2
    exact (hJ x).mul_mem_tangentSpace_and_isSelfAdjoint ht
  · simp only [supportedBaseMul_apply, hC.2 hx, Pi.zero_apply, mul_zero]

private def directionBaseMul (hJ : ∀ x, (σ x).Invariant (J x)) (hA : ContDiff ℝ k A) :
    P →L[ℝ] P :=
  ((supportedBaseMul hA).comp (P).subtypeL).codRestrict P
    (fun C ↦ mul_mem_directions σ J S hJ hA C)

private theorem directionBaseMul_square
    (hJ : ∀ x, (σ x).Invariant (J x)) (hA : ContDiff ℝ k A) (C : P) :
    directionBaseMul σ J S hJ hA (directionBaseMul σ J S hJ hA C) = -C := by
  apply Subtype.ext
  ext x v
  change supportedBaseMul hA (supportedBaseMul hA C.val) x v = -(C.val x v)
  rw [supportedBaseMul_apply, supportedBaseMul_apply]
  exact (J x).apply_apply _

/-- The inverse Cayley velocity `C ↦ 2 J C` is a continuous linear equivalence
of the actual closed compatible coordinate space with exact boundary values. -/
def sectionCayleyVelocityEquiv (hJ : ∀ x, (σ x).Invariant (J x))
    (hA : ContDiff ℝ k A) : P ≃L[ℝ] P where
  toLinearMap := ((2 : ℝ) • directionBaseMul σ J S hJ hA).toLinearMap
  invFun C := (- (2⁻¹ : ℝ)) • directionBaseMul σ J S hJ hA C
  left_inv C := by
    simp [directionBaseMul_square, smul_smul]
  right_inv C := by
    change (2 : ℝ) • directionBaseMul σ J S hJ hA
      (-(2⁻¹ : ℝ) • directionBaseMul σ J S hJ hA C) = C
    simp [directionBaseMul_square, smul_smul]
  continuous_toFun := ((2 : ℝ) • directionBaseMul σ J S hJ hA).continuous
  continuous_invFun := (directionBaseMul σ J S hJ hA).continuous.const_smul (-(2⁻¹ : ℝ))

/-- The section-space velocity equivalence is the actual fibre derivative. -/
@[simp]
theorem sectionCayleyVelocityEquiv_apply (hJ : ∀ x, (σ x).Invariant (J x))
    (hA : ContDiff ℝ k A) (C : P) (x : X) :
    (sectionCayleyVelocityEquiv σ J S hJ hA C).val x = (2 : ℝ) • (A x * C.val x) := by
  change ((2 : ℝ) • supportedBaseMul hA C.val) x = _
  simp only [NormedContDiffMapSupportedIn.coe_smul, Pi.smul_apply, supportedBaseMul_apply]

/-- In the closed compatible coordinate model, the derivative of the actual
inverse chart is its velocity equivalence followed by the ambient inclusion. -/
theorem hasFDerivAt_sectionInverseCayley_directions_zero
    (hJ : ∀ x, (σ x).Invariant (J x)) (hA : ContDiff ℝ k A) :
    HasFDerivAt (fun C : P ↦ sectionInverseCayley hA C.val)
      ((P).subtypeL.comp (sectionCayleyVelocityEquiv σ J S hJ hA).toContinuousLinearMap) 0 := by
  convert (hasFDerivAt_sectionInverseCayley_zero (K := K) hA).comp (0 : P)
    (P).subtypeL.hasFDerivAt using 1
  all_goals ext C x v; rfl

/-- The actual almost complex field reconstructed from section coordinates is
jointly `Cⁿ` in the parameter and evaluation point for every `n ≤ k`. -/
theorem contDiffAt_sectionCayleyField (hA : ContDiff ℝ k A)
    {C : P} {x : X} {n : WithTop ℕ∞} (hn : n ≤ k)
    (hC : ∀ y, IsUnit (1 - C.val y)) :
    ContDiffAt ℝ n (fun q : P × X ↦
      A q.2 + sectionInverseCayley hA q.1.val q.2) (C, x) := by
  have hs : ContDiffAt ℝ n (sectionInverseCayley hA : Q → Q) C.val :=
    contDiffAt_sectionInverseCayley hA hC
  have hsub : ContDiffAt ℝ n (fun q : P × X ↦ q.1.val) (C, x) :=
    (P).subtypeL.contDiff.contDiffAt.comp (C, x) contDiffAt_fst
  have hp : ContDiffAt ℝ n (fun q : P × X ↦ sectionInverseCayley hA q.1.val) (C, x) :=
    hs.comp (f := fun q : P × X ↦ q.1.val) (C, x) hsub
  have he := (contDiff_supportedEval (X := X) (F := V →L[ℝ] V) (k := k) (K := K)).of_le hn
  exact ((hA.of_le hn).contDiffAt.comp (C, x) contDiffAt_snd).add
    (he.contDiffAt.comp (C, x) (hp.prodMk contDiffAt_snd))

end Compatible

end JainFirst.UREG
