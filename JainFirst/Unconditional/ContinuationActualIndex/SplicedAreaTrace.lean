module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearArea

/-! The real trace after the exact physical splice is Lagrangian in the
same common form. The pullback is the literal trace on the certified
completed source, not an independent choice of boundary planes. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))


/-- The exact actual contour planes after the named fibre map, on both
closed edges. The map is the identity on the lower trace but the true
pulled-back upper tangent on the other edge. -/
theorem continuationIndexSplicedShear_normalized_traceLagrangian
    (hω : (ωE).IsNondegenerate) (p : Target)
    (P : Bool → ℝ → Submodule ℝ Fibre)
    (hP : ∀ b s, (hω.symplecticFormAt p).IsLagrangian (P b s))
    (am ap : ℝ) (b : Bool) (s : ℝ) :
    (hω.symplecticFormAt p).IsLagrangian (continuationIndexNormalizedPlanes P am ap b s) := by
  let t : ℝ := if b = true then 1 else 0
  let z := (s,t)
  let k := z.2 * ((1 - Real.smoothTransition z.1) * am + Real.smoothTransition z.1 * ap)
  let A := continuationIndexFibreShearEquiv (D := D) k
  let σ := hω.symplecticFormAt p
  have hA (x : Fibre) : A x = continuationIndexSplicedShear am ap z x := by
    change A.toContinuousLinearMap x = continuationIndexFibreShear k x
    rw [continuationIndexFibreShearEquiv_toContinuousLinearMap]
  have hσ : σ.transport A.symm.toLinearEquiv = σ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (σ.transport A.symm.toLinearEquiv) x y = σ x y
    rw [SymplecticForm.transport_apply]
    change hω.symplecticFormAt p (A x) (A y) = hω.symplecticFormAt p x y
    erw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,hA x,hA y]
    exact continuationIndexSplicedShear_preserves_native_pairing p am ap z x y
  have hPlane : continuationIndexNormalizedPlanes P am ap b s =
      (P b s).map A.symm.toLinearEquiv.toLinearMap := by
    apply Submodule.ext
    intro v
    change A v ∈ P b s ↔ v ∈ (P b s).map A.symm.toLinearEquiv.toLinearMap
    constructor
    · intro hv
      exact ⟨A v,hv,A.symm_apply_apply v⟩
    · rintro ⟨x,hx,he⟩
      change A.symm x = v at he
      rw [← he,A.apply_symm_apply]
      exact hx
  have hh := (hP b s).map_transport (e := A.symm.toLinearEquiv)
  rw [hσ] at hh
  rwa [hPlane]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_normalized_traceLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_normalized_traceLagrangian
