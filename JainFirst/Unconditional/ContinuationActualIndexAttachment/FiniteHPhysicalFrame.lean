module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame

/-!
# The physical vertical frame of the original moving cylindrical chart

Differentiate the original tapered action in its target variable and
compose with the same selected raw rotation frame. This does not choose a
new tube, coefficient datum, frame or source clock.
-/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 _root_.JainFirst.Pairwise GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1700000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)

/-- The selected physical vertical frame in the actual weighted chart. -/
def finiteHPhysicalVerticalFrame
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T u))
    (q : Square) : Fibre ≃L[ℝ] TangentSpace I (u q) :=
  let m := planarGaugeDiffeomorph (D := D) W (((1-(q.2 : ℝ))*compactClock forward T q.1))
  ((F.frame q).trans (m.mfderivToContinuousLinearEquiv (by simp)
    (finiteHTaperedCenter W forward T u q)) : Fibre ≃L[ℝ] Fibre)

/-- Apply the literal original tapered target differential to the very same
raw frame. The only domain readback is the actual pulled-back centre. -/
theorem finiteHPhysicalVerticalFrame_apply
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T u))
    (q : Square) (x : Fibre) :
    finiteHPhysicalVerticalFrame W forward T u F q x =
      mfderiv I I (planarGaugeMotion W (((1-(q.2 : ℝ))*compactClock forward T q.1)))
        (finiteHTaperedCenter W forward T u q) (F.frame q x) := by
  let m := planarGaugeDiffeomorph (D := D) W (((1-(q.2 : ℝ))*compactClock forward T q.1))
  change (m.mfderivToContinuousLinearEquiv (by simp)
    (finiteHTaperedCenter W forward T u q)) (F.frame q x) = _
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe m (by simp)
    (x := finiteHTaperedCenter W forward T u q)) (F.frame q x)

end JainFirst.Unconditional.ContinuationActualIndexAttachment

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHPhysicalVerticalFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHPhysicalVerticalFrame_apply
