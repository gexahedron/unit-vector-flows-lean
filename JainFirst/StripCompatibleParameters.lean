module

public import TauCeti.Analysis.Distribution.TestFunction.Banach
public import TauCeti.Analysis.Calculus.ContDiff.OperatorFamily
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Banach spaces of supported compatible almost-complex directions

The pinned `NormedContDiffMapSupportedIn` supplies the actual finite-order norm,
completeness and second countability. The compatible tangent equations define a
closed linear subspace of it. Evaluation is jointly `Cᵏ`, using its uniform bounds
on derivatives through order `k`. Exponential conjugation realizes the directions
by jointly `Cᵏ` compatible structures which equal the base structure off the chosen
compact support. These are Banach parameter families; a local inverse for a full
atlas is not asserted here.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {K : Compacts X}

/-- Evaluation at a point, as a bounded linear map on compactly supported `Cᵏ` fields. -/
@[expose]
def supportedEval (x : X) : NormedContDiffMapSupportedIn X F k K →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun f := f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 fun f ↦ by
        change ‖f x‖ ≤ 1 * ‖f‖
        simpa only [one_mul, norm_iteratedFDeriv_zero] using
          f.norm_iteratedFDeriv_le_norm (Nat.zero_le k) x

/-- Pointwise evaluation formula. -/
@[simp]
theorem supportedEval_apply (x : X) (f : NormedContDiffMapSupportedIn X F k K) :
    supportedEval x f = f x := rfl

/-- The joint evaluation map of the supported `Cᵏ` Banach space is `Cᵏ`. -/
theorem contDiff_supportedEval :
    ContDiff ℝ k (fun p : NormedContDiffMapSupportedIn X F k K × X ↦ p.1 p.2) := by
  have h := contDiffOn_apply_of_forall_norm_iteratedFDeriv_le
    (Φ := supportedEval (F := F) (k := k) (K := K)) isOpen_univ
    (fun f ↦ f.contDiff.contDiffOn) (fun m hm _ _ ↦ ⟨1,
      Filter.Eventually.of_forall fun z f ↦ by
        simpa only [supportedEval_apply, one_mul] using f.norm_iteratedFDeriv_le_norm hm z⟩)
  simpa only [supportedEval_apply, univ_prod_univ, contDiffOn_univ] using h

section Compatible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (σ : SymplecticForm V) (J : X → AlmostComplexStructure V)

private def endForget : (V →L[ℝ] V) →ₗ[ℝ] Module.End ℝ V where
  toFun A := A.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tangentFiber (x : X) : Submodule ℝ (V →L[ℝ] V) :=
  (σ.compatibleTangentSpace (J x)).comap endForget

/-- Compactly supported `Cᵏ` fields tangent to the compatible structures at every point. -/
def compatibleDirections : Submodule ℝ (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :=
  ⨅ x, (tangentFiber σ J x).comap (supportedEval x).toLinearMap

omit [FiniteDimensional ℝ V] in
/-- Membership in the Banach parameter subspace is exactly the pointwise compatible
linearized condition. The support and differentiability are carried by its ambient space. -/
@[simp]
theorem mem_compatibleDirections (Y : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :
    Y ∈ compatibleDirections σ J ↔
      ∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x) := by
  simp only [compatibleDirections, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, supportedEval_apply]
  rfl

/-- The compatible tangent equations cut out a closed linear subspace of the supported
`Cᵏ` Banach space. No uniform positivity hypothesis is needed for this linear conclusion. -/
theorem isClosed_compatibleDirections :
    IsClosed (compatibleDirections (k := k) (K := K) σ J :
      Set (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)) := by
  have heq : (compatibleDirections (k := k) (K := K) σ J :
      Set (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)) =
      ⋂ x, (supportedEval x) ⁻¹' (tangentFiber σ J x : Set (V →L[ℝ] V)) := by
    simp only [compatibleDirections, Submodule.coe_iInf]
    rfl
  rw [heq]
  exact isClosed_iInter fun x ↦ (tangentFiber σ J x).isClosed_of_finiteDimensional.preimage
    (supportedEval x).continuous

/-- Closedness makes the supported compatible parameter space complete. -/
instance instCompleteSpaceCompatibleDirections :
    CompleteSpace (compatibleDirections (k := k) (K := K) σ J) :=
  (isClosed_compatibleDirections σ J).completeSpace_coe

/-- The supported compatible Banach parameter space is second countable. -/
theorem secondCountable_compatibleDirections :
    SecondCountableTopology (compatibleDirections (k := k) (K := K) σ J) :=
  inferInstance

/-- The actual compatible deformation parametrized by the supported Banach directions.
Its construction makes sense globally in the parameter; local invertibility is separate. -/
def supportedCompatibleFamily
    (Y : compatibleDirections (k := k) (K := K) σ J) (x : X) :
    AlmostComplexStructure V :=
  (J x).tangentPath (Y.val x) 1

/-- Every parameter gives a compatible almost complex structure. -/
theorem compatible_supportedCompatibleFamily (hJ : ∀ x, σ.Compatible (J x))
    (Y : compatibleDirections (k := k) (K := K) σ J) (x : X) :
    σ.Compatible (supportedCompatibleFamily σ J Y x) :=
  (hJ x).tangentPath ((mem_compatibleDirections σ J Y.val).1 Y.property x) 1

private theorem tangentPath_zero_direction (J₀ : AlmostComplexStructure V) (t : ℝ) :
    J₀.tangentPath 0 t = J₀ := by
  apply AlmostComplexStructure.ext
  intro v
  have h := congrArg (fun A : V →L[ℝ] V ↦ A v)
    (J₀.toContinuousLinearMap_tangentPath 0 t)
  simpa using h

/-- The origin of the Banach parameter family is the prescribed base structure. -/
@[simp]
theorem supportedCompatibleFamily_zero (x : X) :
    supportedCompatibleFamily (k := k) (K := K) σ J 0 x = J x := by
  exact tangentPath_zero_direction (J x) 1

/-- Off the prescribed compact support every parameter equals the base structure;
choosing the support disjoint from boundary collars therefore fixes `J₀` on those collars. -/
theorem supportedCompatibleFamily_eq_of_notMem
    (Y : compatibleDirections (k := k) (K := K) σ J) {x : X} (hx : x ∉ K) :
    supportedCompatibleFamily σ J Y x = J x := by
  have hzero : Y.val x = 0 := Y.val.zero_on_compl hx
  change (J x).tangentPath (Y.val x) 1 = J x
  rw [hzero, tangentPath_zero_direction]

/-- Joint `Cᵏ` regularity in the Banach parameter and the target-time point. -/
theorem contDiff_supportedCompatibleFamily
    (hJ : ContDiff ℝ k fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) :
    ContDiff ℝ k (fun p : compatibleDirections (k := k) (K := K) σ J × X ↦
      LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J p.1 p.2).toLinearMap) := by
  have heval : ContDiff ℝ k (fun p : compatibleDirections (k := k) (K := K) σ J × X ↦
      p.1.val p.2) :=
    contDiff_supportedEval.comp
      (((compatibleDirections σ J).subtypeL.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  apply contMDiff_iff_contDiff.1
  intro p
  exact AlmostComplexStructure.contMDiffAt_tangentPath
    ((hJ.comp contDiff_snd).contMDiff p) (heval.contMDiff p) (contMDiff_const p)

/-- A Banach direction is the exact velocity of a compatible path, without a density
or finite-dimensional spanning assumption. -/
theorem hasDerivAt_supportedCompatibleDirection
    (Y : compatibleDirections (k := k) (K := K) σ J) (x : X) :
    HasDerivAt (fun t ↦ LinearMap.toContinuousLinearMap
      ((J x).tangentPath (Y.val x) t).toLinearMap) (Y.val x) 0 :=
  AlmostComplexStructure.hasDerivAt_tangentPath
    (SymplecticForm.compatibleTangentSpace_le_tangentSpace
      ((mem_compatibleDirections σ J Y.val).1 Y.property x))

/-- Scaling a Banach parameter is precisely the native compatible tangent path. -/
theorem supportedCompatibleFamily_smul
    (Y : compatibleDirections (k := k) (K := K) σ J) (t : ℝ) (x : X) :
    supportedCompatibleFamily σ J (t • Y) x = (J x).tangentPath (Y.val x) t := by
  apply AlmostComplexStructure.ext
  intro v
  have heq : LinearMap.toContinuousLinearMap
      (supportedCompatibleFamily σ J (t • Y) x).toLinearMap =
      LinearMap.toContinuousLinearMap ((J x).tangentPath (Y.val x) t).toLinearMap := by
    simp only [supportedCompatibleFamily, AlmostComplexStructure.toContinuousLinearMap_tangentPath]
    have hgen : (2⁻¹ : ℝ) •
        (LinearMap.toContinuousLinearMap (J x).toLinearMap * (t • Y.val x)) =
        t • (2⁻¹ : ℝ) • (LinearMap.toContinuousLinearMap (J x).toLinearMap * Y.val x) := by
      simp only [mul_smul_comm, smul_smul]
      rw [mul_comm]
    simp only [SetLike.val_smul, NormedContDiffMapSupportedIn.coe_smul,
      Pi.smul_apply, one_smul, hgen]
  exact congrArg (fun A : V →L[ℝ] V ↦ A v) heq

/-- The velocity along a line in the actual Banach parameter family is evaluation
of that parameter. -/
theorem hasDerivAt_supportedCompatibleFamily_smul
    (Y : compatibleDirections (k := k) (K := K) σ J) (x : X) :
    HasDerivAt (fun t : ℝ ↦ LinearMap.toContinuousLinearMap
      (supportedCompatibleFamily σ J (t • Y) x).toLinearMap) (Y.val x) 0 := by
  simpa only [supportedCompatibleFamily_smul] using
    hasDerivAt_supportedCompatibleDirection σ J Y x

/-- At the origin the Fréchet derivative of the actual Banach parameter family,
evaluated at a point, is the bounded evaluation map. -/
theorem hasFDerivAt_supportedCompatibleFamily
    (hk : 1 ≤ k)
    (hJ : ContDiff ℝ k fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) (x : X) :
    HasFDerivAt (fun Y : compatibleDirections (k := k) (K := K) σ J ↦
      LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y x).toLinearMap)
      ((supportedEval x).comp (compatibleDirections σ J).subtypeL) 0 := by
  let g := fun Y : compatibleDirections (k := k) (K := K) σ J ↦
    LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y x).toLinearMap
  have hgk : ContDiff ℝ k g :=
    (contDiff_supportedCompatibleFamily σ J hJ).comp
      (contDiff_id.prodMk (contDiff_const : ContDiff ℝ k
        (fun _ : compatibleDirections (k := k) (K := K) σ J ↦ x)))
  have hg : DifferentiableAt ℝ g 0 := (hgk.differentiable
    (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hk)).differentiableAt
  have hd : fderiv ℝ g 0 = (supportedEval x).comp (compatibleDirections σ J).subtypeL := by
    apply ContinuousLinearMap.ext
    intro Y
    have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hg' : HasFDerivAt g (fderiv ℝ g 0) ((fun t : ℝ ↦ t • Y) 0) := by
      simpa only [zero_smul] using hg.hasFDerivAt
    have hcomp := hg'.comp_hasDerivAt 0 hline
    have hvel := hasDerivAt_supportedCompatibleFamily_smul σ J Y x
    exact hcomp.unique hvel
  exact hd ▸ hg.hasFDerivAt

end Compatible

end JainFirst.UREG
