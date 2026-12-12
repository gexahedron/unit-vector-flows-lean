module

public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
import all JainFirst.Pairwise.SphereEndHamiltonianFlows
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# The outgoing rotation and inverse shear on the whole graph

The Hamiltonian lift reads the two ordered darts of one edge. The
calculation below identifies its actual ambient flow on every dart.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 Floer.V4.UpperTransport NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "M₀" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)


variable (e : E) (P : StripData (sphereProductForm (Dart E))) {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H)

/-- Use the given ordinary structure to package a Hamiltonian supported
in the two coordinates of the chosen edge. -/
@[expose] def edgeLift : StripData σ where
  hamiltonian := ⟨fun q ↦ H (nativeEndPairRead e q.2), by
    exact hH.comp ((contMDiff_nativeEndPairRead e).comp
      (show ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞ (@Prod.snd ℝ (D → UnitSphere)) from contMDiff_snd))⟩
  complexStructure := by exact StripData.complexStructure P
  tame := by exact StripData.tame P
  invariant := by exact StripData.invariant P

private def insertField (H : N → ℝ) (x : M₀) : TangentSpace Iₛ x := fun d ↦
  if d.1 = e then
    if d.2 then (edgeHamiltonianField H (nativeEndPairRead e x)).2
    else (edgeHamiltonianField H (nativeEndPairRead e x)).1
  else 0

include hH in
private theorem insertField_eq :
    insertField e H = (σ).hamiltonianVectorField (H ∘ nativeEndPairRead e) := by
  apply (hσ).isNondegenerate.isHamiltonianVectorField_iff_eq.mp
  intro x v
  have hh := (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  rw [mvfderiv_comp_apply x ((hH _).mdifferentiableAt (by simp))
    (((contMDiff_nativeEndPairRead e) x).mdifferentiableAt (by simp)),
    ← hh.eval₂_hamiltonianVectorField, mfderiv_nativeEndPairRead,
    SmoothTwoForm.eval₂_prod, sphereProductForm_eval, Fintype.sum_prod_type,
    Finset.sum_eq_single e]
  · rw [Fintype.sum_bool]
    simp only [insertField, Bool.false_eq_true, ite_false, ite_true]
    exact add_comm _ _
  · intro f _ hf
    apply Finset.sum_eq_zero
    intro b _
    simp only [insertField, ite_eq_right hf]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim

private theorem projected_field (f : E) (t : ℝ) (x : M₀) :
    mfderiv Iₛ I₂ (nativeEndPairRead f) x (chordVectorField (edgeLift e P hH) t x) =
      edgeHamiltonianField (if f = e then H else fun _ ↦ 0) (nativeEndPairRead f x) := by
  rw [mfderiv_nativeEndPairRead]
  change ((σ).hamiltonianVectorField (H ∘ nativeEndPairRead e) x (f, false),
      (σ).hamiltonianVectorField (H ∘ nativeEndPairRead e) x (f, true)) = _
  rw [← insertField_eq e hH]
  by_cases hf : f = e
  · subst f
    simp [insertField]
  · simp [insertField, hf, edgeHamiltonianField]

/-- Every solution of the ambient lift projects to the prescribed flow on
the selected edge and to the stationary flow everywhere else. -/
theorem edgeLift_project (f : E) (t : ℝ) (x : M₀) :
    nativeEndPairRead f (chordFlow (edgeLift e P hH) 0 t x) =
      if f = e then edgeHamiltonianFlow H t (nativeEndPairRead f x)
      else nativeEndPairRead f x := by
  let G : N → ℝ := if f = e then H else fun _ ↦ 0
  have hG : ContMDiff I₂ 𝓘(ℝ) ∞ G := by
    unfold G
    split
    · exact hH
    · exact contMDiff_const
  let c (r : ℝ) := chordFlow (edgeLift e P hH) 0 r x
  let γ (r : ℝ) := nativeEndPairRead f (c r)
  have hc : IsMIntegralCurve γ (edgeHamiltonianField G) := by
    intro r
    have hu := ((contMDiff_nativeEndPairRead f (c r)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp r
      (chordFlow_hasMFDerivAt (edgeLift e P hH) (hσ).isNondegenerate 0 r x)
    refine hu.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv Iₛ I₂ (nativeEndPairRead f) (c r)
      (a • chordVectorField (edgeLift e P hH) r (c r)) =
      a • edgeHamiltonianField G (γ r)
    rw [map_smul, projected_field]
  have hp : edgeHamiltonianFlow G t (γ 0) = γ t :=
    flowOf_eq_of_isMIntegralCurve ((contMDiff_edgeHamiltonianField hG).of_le (by simp)) hc t
  have h₀ : γ 0 = nativeEndPairRead f x := by simp [γ, c]
  rw [h₀] at hp
  refine hp.symm.trans ?_
  by_cases hf : f = e
  · simp only [G, ite_eq_left hf]
  · simp only [G, ite_eq_right hf]
    exact edgeHamiltonianFlow_eq_self contMDiff_const (by simp [edgeHamiltonianField]) t

include hH in
private theorem negative_edge_flow (t : ℝ) (p : N) :
    edgeHamiltonianFlow (-H) t p = edgeHamiltonianFlow H (-t) p := by
  let γ (r : ℝ) := edgeHamiltonianFlow H (-r) p
  have h : IsMIntegralCurve γ (edgeHamiltonianField (-H)) := by
    intro r
    have hn : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ -u) r (-(1 : ℝ →L[ℝ] ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_id r).neg
    refine ((isMIntegralCurve_edgeHamiltonianFlow hH p (-r)).comp r hn).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change (-a) • edgeHamiltonianField H (γ r) = a • edgeHamiltonianField (-H) (γ r)
    simp [edgeHamiltonianField]
  have hneg : ContMDiff I₂ 𝓘(ℝ) ∞ (-H) := hH.neg
  have he : edgeHamiltonianFlow (-H) t (γ 0) = γ t :=
    flowOf_eq_of_isMIntegralCurve ((contMDiff_edgeHamiltonianField hneg).of_le (by simp)) h t
  simpa only [γ, neg_zero, edgeHamiltonianFlow_zero] using he

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)

local notation "S₀" => nativeTraceSphereEndData hR hsmall

def rotationLift : StripData σ :=
  edgeLift e P (contMDiff_nativeSphereEndRotationHamiltonian S₀)

def inverseShearLift : StripData σ :=
  edgeLift e P (H := -(nativeSphereEndShearHamiltonian (S₀).angularParameter (S₀).scale))
    (contMDiff_nativeSphereEndShearHamiltonian (S₀).parameter_gt_one (S₀).scale).neg

/-- This is the actual graph homeomorphism used for the outgoing
coefficient brane, including the two poles and every other edge at every time. -/
theorem edgeLift_homotopy (t : unitInterval) (x : M₀) :
    chordFlow (inverseShearLift e P hR hsmall) 0 t.val
      (chordFlow (rotationLift e P hR hsmall) 0 t.val x) =
    nativeTraceEdgeEndHomotopy hR hsmall e (t,x) := by
  have hpair (f : E) :
      nativeEndPairRead f (chordFlow (inverseShearLift e P hR hsmall) 0 t.val
        (chordFlow (rotationLift e P hR hsmall) 0 t.val x)) =
        nativeEndPairRead f (nativeTraceEdgeEndHomotopy hR hsmall e (t,x)) := by
    unfold inverseShearLift rotationLift
    rw [edgeLift_project, edgeLift_project]
    by_cases hf : f = e
    · subst f
      simp only [ite_true, negative_edge_flow
        (contMDiff_nativeSphereEndShearHamiltonian (S₀).parameter_gt_one (S₀).scale)]
      exact (nativeTraceEdgeEndHomotopy_at_edge hR hsmall e t x).symm
    · simp only [ite_eq_right hf]
      exact Prod.ext (nativeTraceEdgeEndHomotopy_away hR hsmall e t x (f,false) hf).symm
        (nativeTraceEdgeEndHomotopy_away hR hsmall e t x (f,true) hf).symm
  funext d
  obtain ⟨f, _ | _⟩ := d
  · exact congrArg Prod.fst (hpair f)
  · exact congrArg Prod.snd (hpair f)

end JainFirst.Pairwise.GraphCoefficients
