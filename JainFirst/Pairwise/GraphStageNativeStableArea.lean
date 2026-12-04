module

public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Floer.GraphStageDiscStableReduction
import all JainFirst.J0TriangleSphereArea
import all JainFirst.RelativeAreaValues
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport

/-!
# Physical energy of the original graph-stage disc-and-sphere tree

The sphere calculation uses exactly the oriented sphere class in the
existing `StableDiscComponent.relClass`, with its existing sphere map and
relative projection. Consequently summing the original components gives
the physical energy of the same original total relative class. Its actual
determinant winding computes that energy without a numerical premise.
-/

public noncomputable section

open CategoryTheory Filter Function HomologicalComplex Set TauCeti
open scoped BigOperators Classical ContDiff Manifold Simplicial Topology TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeGraphStage

open Floer Floer.V4 GraphCoefficients
open GraphCoefficients.NativeStageArea GraphCoefficients.NativeStageSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

variable {E : Type} [Fintype E] [DecidableEq E]
  {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

/-- Physical integration of the same actual sphere computes exactly its
original stable-component class, including the original oriented source
fundamental class and the actual ambient-to-stage relative projection. -/
theorem sphere_area_eq_relativeArea (s : Finset E) (u : HolomorphicSphere J) :
    u.area (sphereProductForm (Dart E)) =
      nativeStageSupportArea s (StableDiscComponent.sphere (L := edgeStage s) u).relClass := by
  let := nativeStageSupportCharts s
  let := nativeStageSupport_isManifold s
  let := nativeStageSupport_sigmaCompactSpace s
  obtain ⟨z, hzclass, hzarea⟩ := exists_smoothSphereCycle_area
  have hf : ContMDiff (𝓡 2) Iℂ ∞ roundRiemannSphere.symm :=
    roundRiemannSphere.symm.contMDiff.of_le (by simp)
  let F := SSet.chainComplexMap (smoothSingularSubcomplexMap roundRiemannSphere.symm hf) Zₘ
  let w := cyclesMap F 2 z
  have hinv : mpullback (𝓡 2) Iℂ roundRiemannSphere.symm
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val) = sphereAreaForm.val := by
    rw [← SmoothForm.smul_toRoughForm, ← mpullback_roundRiemannSphere_sphereAreaForm,
      ← mpullback_comp (roundRiemannSphere.symm.mdifferentiable (by simp))
        (roundRiemannSphere.mdifferentiable (by simp)),
      show (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘ roundRiemannSphere.symm = _root_.id
        from funext roundRiemannSphere.apply_symm_apply, mpullback_id]
  have hw : integrationIntCochain OnePoint.fubiniStudyForm.val
      ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 w) = 1 := by
    apply mul_left_cancel₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity)
    rw [mul_one, ← SphereAreaComparison.integration_smul]
    change integrationIntCochain ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)
      ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 (cyclesMap F 2 z)) = _
    rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply,
      integrationIntCochain_naturality hf, hinv]
    exact hzarea
  let f : C(UnitSphere, Dart E → UnitSphere) := ⟨u.val ∘ roundRiemannSphere.symm,
    (u.property.1.comp hf).continuous⟩
  let a := ContinuousMap.singularHomologyMap ℤ 2 f orientedSphereClass
  have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
    (support_inclusion_smooth s) Topology.IsEmbedding.subtypeVal (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero s) (u.property.1.comp hf) z
  rw [hzclass] at hperiod
  change nativeStageSupportArea s ((stagePair s).singularHomologyπ Zₘ 2 a) = _ at hperiod
  have hf' : (⟨fun x ↦ u.val (OnePoint.homeomorphSphere.symm x),
        u.property.1.continuous.comp OnePoint.homeomorphSphere.symm.continuous⟩ :
        C(UnitSphere, Dart E → UnitSphere)) = f := by
    apply ContinuousMap.ext
    intro x
    exact (congrArg u.val (roundRiemannSphere_symm_apply x)).symm
  have hfclass : nativeStageSupportArea s
      (StableDiscComponent.sphere (L := edgeStage s) u).relClass =
      integrationIntCochain (mpullback (𝓡 2) (sphereProductModel (Dart E))
        (u.val ∘ roundRiemannSphere.symm) (sphereProductForm (Dart E)).val)
        ((Cₘ (𝓡 2) UnitSphere).iCycles 2 z) := by
    change nativeStageSupportArea s ((stagePair s).singularHomologyπ Zₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨_, _⟩ orientedSphereClass)) = _
    rw [hf']
    exact hperiod
  let ψ := SmoothForm.mpullback u.val u.property.1 (sphereProductForm (Dart E))
  have hψ : ψ.val = mpullback Iℂ (sphereProductModel (Dart E)) u.val
      (sphereProductForm (Dart E)).val := SmoothForm.coe_mpullback _ _ _
  rw [HolomorphicSphere.area, ← SphereAreaComparison.integral_eq_affine_area
    (sphereProductForm (Dart E)) u.property.1, ← hψ, SphereAreaComparison.integral_eq_cycle w hw,
    hfclass, hψ]
  change integrationIntCochain (mpullback Iℂ (sphereProductModel (Dart E)) u.val
    (sphereProductForm (Dart E)).val)
    ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 (cyclesMap F 2 z)) = _
  rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply,
    integrationIntCochain_naturality hf,
    ← mpullback_comp (hf.mdifferentiable (by simp)) (u.property.1.mdifferentiable (by simp))]

/-- Every original disc or sphere component has physical area given by
the physical support pairing of its same original full class. -/
theorem component_area_eq_relativeArea (s : Finset E)
    (c : StableDiscComponent (edgeStage s) J) :
    c.area (sphereProductForm (Dart E)) = nativeStageSupportArea s c.relClass := by
  cases c with
  | disc d =>
    change d.val.area (sphereProductForm (Dart E)) = nativeStageSupportArea s d.val.relClass
    rw [graphStageDisc_area, nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees]
  | sphere u => exact sphere_area_eq_relativeArea s u

/-- The native tree's physical energy sum pairs its native total class,
without an assumed conservation or representative-comparison identity. -/
theorem tree_energy_eq_relativeArea (s : Finset E) (T : MarkedDiscTree (edgeStage s) J) :
    T.energy (sphereProductForm (Dart E)) = nativeStageSupportArea s T.relClass := by
  rw [MarkedDiscTree.energy, MarkedDiscTree.relClass, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ component_area_eq_relativeArea s (T.component v)

variable {V : Type} [Fintype V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every original stage tree has physical energy π times the actual
determinant Maslov of its original total relative class. -/
theorem tree_energy_eq_pi_mul_maslov (s : Finset E) (T : MarkedDiscTree (edgeStage s) J) :
    T.energy (sphereProductForm (Dart E)) =
      Real.pi * (mixedStageDiscMaslov G φ (some s) T.relClass : ℝ) := by
  exact (tree_energy_eq_relativeArea s T).trans
    (relativeArea_eq_pi_mul_maslov G φ s T.relClass)

/-- For the original total class of the original tree, determinant
Maslov two is equivalent to physical total energy two π. -/
theorem tree_maslov_two_iff_energy_two_pi (s : Finset E)
    (T : MarkedDiscTree (edgeStage s) J) :
    mixedStageDiscMaslov G φ (some s) T.relClass = 2 ↔
      T.energy (sphereProductForm (Dart E)) = 2 * Real.pi := by
  rw [tree_energy_eq_pi_mul_maslov G φ]
  constructor
  · intro h
    rw [h]
    push_cast
    ring
  · intro h
    have hm : (mixedStageDiscMaslov G φ (some s) T.relClass : ℝ) = 2 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hm

end JainFirst.Pairwise.NativeGraphStage
