module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea

/-! The exact normalizing time path at a stationary physical cylindrical
chord is the derivative of the complementary (positive) portion of the
same tapered planar shear. It is the identity at time zero, preserves
the original two-form, and precisely cancels the chart's frozen motion. -/

@[expose] public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- At one actual frozen physical point, the literal time-normalizing
correction moves exactly the pulled-back chord's start to its time-t
point. The chain rule identifies the resulting complete vertical
derivative with its start value, without changing the physical point. -/
theorem selectedFrozenEnd_taperedGauge_derivative_constant
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (s t : ChordInterval) (x : Target) (a b : Fibre) :
    let κ := movingBoundaryClock forward s
    let τ := taperedGaugeClock forward (s,t)
    let x₀ := planarGaugeMotion W (-κ) x
    let xt := planarGaugeMotion W (-τ) x
    let g := planarGaugeMotion W ((t : ℝ) * κ)
    g x₀ = xt ∧
      mfderiv I I (planarGaugeMotion W τ) xt (mfderiv I I g x₀ a) =
        mfderiv I I (planarGaugeMotion W κ) x₀ a ∧
      (ωE).eval₂ xt (mfderiv I I g x₀ a) (mfderiv I I g x₀ b) =
        (ωE).eval₂ x₀ a b := by
  dsimp only
  let κ := movingBoundaryClock forward s
  let τ := taperedGaugeClock forward (s,t)
  let r := (t : ℝ) * κ
  let x₀ := planarGaugeMotion W (-κ) x
  let xt := planarGaugeMotion W (-τ) x
  let f := planarGaugeMotion (D := D) W τ
  let g := planarGaugeMotion (D := D) W r
  change g x₀ = xt ∧
    mfderiv I I f xt (mfderiv I I g x₀ a) = mfderiv I I (planarGaugeMotion W κ) x₀ a ∧
    (ωE).eval₂ xt (mfderiv I I g x₀ a) (mfderiv I I g x₀ b) = (ωE).eval₂ x₀ a b
  have h₁ : r + (-κ) = -τ := by
    dsimp [r, τ, taperedGaugeClock]
    ring
  have h₂ : τ + r = κ := by
    dsimp [r, τ, taperedGaugeClock]
    ring
  have hPoint : g x₀ = xt := by
    dsimp only [g,x₀,xt]
    rw [planarGaugeMotion_add, h₁]
  have hComp : f ∘ g = planarGaugeMotion W κ := by
    funext p
    change planarGaugeMotion W τ (planarGaugeMotion W r p) = _
    rw [planarGaugeMotion_add, h₂]
  have hf : MDifferentiableAt I I f (g x₀) :=
    (planarGaugeDiffeomorph (D := D) W τ).contMDiff.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I g x₀ :=
    (planarGaugeDiffeomorph (D := D) W r).contMDiff.mdifferentiableAt (by simp)
  refine ⟨hPoint, ?_, ?_⟩
  · rw [← hPoint, ← mfderiv_comp_apply x₀ hf hg, hComp]
  · rw [← hPoint]
    exact planarGaugeMotion_preserves_native_form W r x₀ a b

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenEnd_taperedGauge_derivative_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenEnd_taperedGauge_derivative_constant
