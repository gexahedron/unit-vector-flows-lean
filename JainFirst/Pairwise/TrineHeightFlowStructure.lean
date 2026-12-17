module

public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The first-sphere height flow preserves the round structure

Coordinate regrouping carries the actual Hamiltonian flow to the already
constructed product of round rotations. Its differential commutes with the
round product complex structure. Consequently the moving-frame equation
for the round height datum has a time-independent complex structure.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)

/-- Coordinate regrouping commutes with the actual two-time Hamiltonian flow. -/
theorem toTuple_chordFlow (D : StripData trineProductForm) (s t : ℝ)
    (x : Fin 3 → UnitSphere) :
    TrineReindex.toTuple (chordFlow (TrineReindex.piData D) s t x) =
      chordFlow D s t (TrineReindex.toTuple x) := by
  let P := TrineReindex.piData D
  let γ : ℝ → TrineProduct := fun r ↦ TrineReindex.toTuple (chordFlow P s r x)
  have hγ (r : ℝ) : HasMFDerivAt 𝓘(ℝ) I₃ γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField D r (γ r))) := by
    have hcurve := chordFlow_hasMFDerivAt P
      (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate s r x
    have hd : MDifferentiableAt 𝓘(ℝ) I₃ γ r :=
      (TrineReindex.contMDiff_toTuple.mdifferentiableAt (by simp)).comp r hcurve.mdifferentiableAt
    have he : mfderiv 𝓘(ℝ) I₃ γ r =
        (1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField D r (γ r)) := by
      apply ContinuousLinearMap.ext_ring
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      have h := mfderiv_comp_apply r
        (TrineReindex.contMDiff_toTuple.mdifferentiableAt (by simp)) hcurve.mdifferentiableAt (1 : ℝ)
      have hc : mfderiv 𝓘(ℝ) Iπ (fun u ↦ chordFlow P s u x) r (1 : ℝ) =
          chordVectorField P r (chordFlow P s r x) := by
        rw [hcurve.mfderiv, ContinuousLinearMap.smulRight_apply]
        change (1 : ℝ) • chordVectorField P r (chordFlow P s r x) = _
        exact one_smul ℝ _
      rw [hc] at h
      exact h.trans (TrineReindex.piData_hamiltonianVectorField D r _)
    rw [← he]
    exact hd.hasMFDerivAt
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt
    ((chordVectorField_smooth D ambientForm_nondegenerate).of_le (by simp))
    (s := s) (t := t) (γ := γ) (a := min s t - 1) (b := max s t + 1)
    (fun r _ ↦ hγ r) ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have hzero : γ s = TrineReindex.toTuple x := by simp [γ]
  rw [hzero] at h
  exact h.symm

private def heightTupleRotation (ε s t : ℝ) : TrineProduct → TrineProduct :=
  Prod.map (TiltedTorus.sphereRotation (sphereHeightRotation (heightAxes ε 0) (t - s)))
    (Prod.map (TiltedTorus.sphereRotation (sphereHeightRotation (heightAxes ε 1) (t - s)))
      (TiltedTorus.sphereRotation (sphereHeightRotation (heightAxes ε 2) (t - s))))

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)

include hH

private theorem prescribedHeight_chordFlow_eq_rotations (s t : ℝ) :
    chordFlow D s t = heightTupleRotation ε s t := by
  funext p
  rw [← TrineReindex.toTuple_toPi p, ← toTuple_chordFlow,
    chordFlow_eq_productRotation_of_height (TrineReindex.piData D) (heightAxes ε)
      (piData_height_field D ε hH)]
  rfl

/-- The actual first-sphere height flow commutes with the round product structure. -/
theorem prescribedHeight_chordFlow_roundStructure (s t : ℝ) (p : TrineProduct)
    (v : TangentSpace I₃ p) :
    triangleProductStructure (chordFlow D s t p)
      (mfderiv I₃ I₃ (chordFlow D s t) p v) =
      mfderiv I₃ I₃ (chordFlow D s t) p (triangleProductStructure p v) := by
  let r (i : Fin 3) := TiltedTorus.sphereRotation (sphereHeightRotation (heightAxes ε i) (t - s))
  have hr (i : Fin 3) (q : UnitSphere) (w : TangentSpace (𝓡 2) q) :
      roundSphereStructure (r i q) (mfderiv (𝓡 2) (𝓡 2) (r i) q w) =
        mfderiv (𝓡 2) (𝓡 2) (r i) q (roundSphereStructure q w) := by
    exact (SmoothAlmostComplexStructure.eq_pullback_iff (r i)
      TiltedTorus.sphereStructure).mp
      (TiltedTorus.pullback_sphereRotation_structure
        (sphereHeightRotation (heightAxes ε i) (t - s))).symm q w |>.symm
  rw [prescribedHeight_chordFlow_eq_rotations D ε hH]
  change triangleProductStructure (Prod.map (r 0) (Prod.map (r 1) (r 2)) p)
    (mfderiv I₃ I₃ (Prod.map (r 0) (Prod.map (r 1) (r 2))) p v) =
      mfderiv I₃ I₃ (Prod.map (r 0) (Prod.map (r 1) (r 2))) p (triangleProductStructure p v)
  rw [mfderiv_prodMap ((r 0).mdifferentiable (by simp) _)
      (((r 1).mdifferentiable (by simp) _).prodMap ((r 2).mdifferentiable (by simp) _)),
    mfderiv_prodMap ((r 1).mdifferentiable (by simp) _) ((r 2).mdifferentiable (by simp) _),
    triangleProductStructure_round_apply, triangleProductStructure_round_apply]
  exact Prod.ext (hr 0 p.1 v.1) (Prod.ext (hr 1 p.2.1 v.2.1) (hr 2 p.2.2 v.2.2))

/-- The pulled family is exactly round for any prescribed round height datum. -/
theorem prescribedHeight_pulledStructure
    (hJ : ∀ t p (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, p) v = triangleProductStructure p v)
    (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p) :
    chordFlowPulledStructure D ambientForm_nondegenerate p t v =
      triangleProductStructure.toEndomorphism p v := by
  let e := chordFlowTangentTransport D ambientForm_nondegenerate p t
  change e.symm (D.complexStructure.tangentEndomorphism (t, chordFlow D 0 t p) (e v)) = _
  rw [hJ]
  change e.symm (triangleProductStructure (chordFlow D 0 t p) (e v)) =
    triangleProductStructure p v
  rw [← e.symm_apply_apply (triangleProductStructure p v)]
  apply congrArg e.symm
  change triangleProductStructure (chordFlow D 0 t p) (e v) = e (triangleProductStructure p v)
  have hE (w : TangentSpace I₃ p) : e w = mfderiv I₃ I₃ (chordFlow D 0 t) p w :=
    chordFlowTangentTransport_apply D ambientForm_nondegenerate p t w
  rw [hE, hE]
  exact prescribedHeight_chordFlow_roundStructure D ε hH 0 t p v

omit hH in
/-- Exact untwisting for the concrete round height datum. -/
theorem heightData_pulledStructure (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p) :
    chordFlowPulledStructure (heightData ε) ambientForm_nondegenerate p t v =
      triangleProductStructure.toEndomorphism p v :=
  prescribedHeight_pulledStructure (heightData ε) ε (heightData_hamiltonian ε)
    (heightData_structure ε) t p v

end JainFirst.Pairwise.TrineAmbient
