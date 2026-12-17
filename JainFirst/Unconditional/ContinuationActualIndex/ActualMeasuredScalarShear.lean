module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearArea
public import JainFirst.Unconditional.ContinuationActualIndex.FrozenShearEnd

/-! The actual constant scalar planar shear preserves the measured
midpoint form of the original cylindrical state. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- In the Euclidean model of the same midpoint form, the actual
scalar planar splice is a symplectic real-linear equivalence. -/
theorem embeddedNativeIndexShear_map_lagrangian
    (Ω : SymplecticForm V) (e : Fibre ≃L[ℝ] V) (p : Target)
    (hΩe : ∀ x y, Ω (e x) (e y) = (ωE).eval₂ p x y)
    (a : ℝ) (Q : Submodule ℝ V) (hQ : Ω.IsLagrangian Q) :
    Ω.IsLagrangian (Q.map ((e.symm.trans (continuationIndexFibreShearEquiv a)).trans e).toLinearMap) := by
  let S := (e.symm.trans (continuationIndexFibreShearEquiv (D := D) a)).trans e
  have hArea (x y : V) : Ω (S x) (S y) = Ω x y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    change Ω (e ((continuationIndexFibreShearEquiv a) (e.symm (e x))))
      (e ((continuationIndexFibreShearEquiv a) (e.symm (e y)))) = _
    rw [e.symm_apply_apply,e.symm_apply_apply,hΩe,hΩe]
    change (ωE).eval₂ p (continuationIndexFibreShear a x)
      (continuationIndexFibreShear a y) = _
    have h := continuationIndexSplicedShear_preserves_native_pairing p a a ((0 : ℝ),1) x y
    rw [continuationIndexSplicedShear_constGain,one_mul] at h
    exact h
  have hTransport : Ω.transport S.toLinearEquiv = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := S.surjective x
    obtain ⟨y,rfl⟩ := S.surjective y
    change (Ω.transport S.toLinearEquiv) (S x) (S y) = Ω (S x) (S y)
    exact (SymplecticForm.transport_apply_apply Ω S.toLinearEquiv x y).trans (hArea x y).symm
  simpa only [hTransport] using hQ.map_transport (e := S.toLinearEquiv)

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.embeddedNativeIndexShear_map_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms embeddedNativeIndexShear_map_lagrangian

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

