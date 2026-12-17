module

public import JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea

/-! The original moving-cylinder fibre map preserves the single
symplectic form of the selected physical rotation frame, at the literal
tapered source clock. This gives the fixed symplectic form for the later
compatible principal homotopy. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2900000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "mid" => stripTransportMidpoint

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- The real shear in the chart's actual moving-boundary displacement is
applied to the *same* product rotation tangent vectors. The resulting
physical form is the constant midpoint pairing of that frame. -/
theorem selectedPhysicalRotation_taperedGauge_area
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (c : C(Square, ℂ)) (v₀ v₁ : C(Square, UnitSphere)) (v : C(Square, D → UnitSphere))
    (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁)
    (T : StripProductTransport v) (q : Square) (x y : Fibre) :
    let u := (c.prodMk (v₀.prodMk v₁)).prodMk v
    let F := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ v T₀ T₁ T
    let r := taperedGaugeClock forward q
    let g := planarGaugeMotion W r
    (ωE).eval₂ (g (u q)) (mfderiv I I g (u q) (F.frame q x))
      (mfderiv I I g (u q) (F.frame q y)) =
      (ωE).eval₂ (u (mid,mid)) x y := by
  dsimp only
  rw [planarGaugeMotion_preserves_native_form]
  exact mixedStageCobordismRelativeProductRotationFrame_area D c v₀ v₁ v T₀ T₁ T q x y

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedPhysicalRotation_taperedGauge_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedPhysicalRotation_taperedGauge_area
