module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingArea
public import JainFirst.Pairwise.NativeCylindricalFactorDiscArea
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Actual even area periods of the unchanged remaining stage

The integer character is explicitly twice the sum of the original full
stage's degrees after the physical frozen-edge inclusion. Relative
integration naturality and the actual smooth-disc integration comparison
give the precise `FactorEvenPeriods` interface used by the bubble budget.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open GraphCoefficients GraphCoefficients.NativeStageArea
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => RemainingDart edge

/-- Twice the sum of the original graph-stage degrees, evaluated on the
same full relative class after inserting a fixed selected antidiagonal. -/
def remainingFactorAreaCharacter (s : Finset E) (p : UnitSphere) :
    DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s)) →+ ℤ where
  toFun b := 2 * ∑ e : E, stageDegrees (insert edge s)
    (TopPair.singularHomologyMap (remainingStageSlicePairMap edge s p) Zₘ 2 b) e
  map_zero' := by
    simp only [map_zero]
    change 2 * ∑ _ : E, (0 : ℤ) = 0
    simp
  map_add' b c := by simp [Finset.sum_add_distrib, mul_add]

theorem remainingFactorAreaCharacter_even (s : Finset E) (p : UnitSphere)
    (b : DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s))) :
    Even (remainingFactorAreaCharacter edge s p b) := by
  refine ⟨∑ e : E, stageDegrees (insert edge s)
    (TopPair.singularHomologyMap (remainingStageSlicePairMap edge s p) Zₘ 2 b) e, ?_⟩
  dsimp only [remainingFactorAreaCharacter, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

/-- The literal original degree character computes all remaining relative
areas, without a smooth-disc representative or a generation hypothesis. -/
theorem remaining_factorArea_eq_character (s : Finset E) (p : UnitSphere)
    (b : DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s))) :
    factorArea (sphereProductForm RD)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic RD).isClosed)
      (remainingEmbedding edge s)
      (remainingEmbedding_pullback_zero edge s) b =
        Real.pi * (remainingFactorAreaCharacter edge s p b : ℝ) := by
  rw [← remainingStageSlice_area edge s p b,
    nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees]
  change (2 * Real.pi) * ((_ : ℤ) : ℝ) = Real.pi * ((2 * (_ : ℤ) : ℤ) : ℝ)
  push_cast
  ring

/-- The precise remaining-factor premise of the actual cylindrical bubble
mass budget, now proved for its original physical smooth discs and classes. -/
theorem remaining_factorEvenPeriods (s : Finset E) :
    ∃ μ : DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s)) →+ ℤ,
      (∀ b, Even (μ b)) ∧
      ∀ u : Disc (sphereProductModel RD) (range (remainingEmbedding edge s)),
        u.area (sphereProductForm RD) = Real.pi * (μ u.relClass : ℝ) := by
  let p : UnitSphere := equatorBraneParam 1
  refine ⟨remainingFactorAreaCharacter edge s p,
    remainingFactorAreaCharacter_even edge s p, ?_⟩
  intro u
  have hv := remainingEmbedding_pullback_zero edge s
  exact (factor_disc_area_eq (remainingEmbedding edge s) (sphereProductForm RD)
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic RD).isClosed) hv u).trans
      (remaining_factorArea_eq_character edge s p u.relClass)

end JainFirst.Pairwise.NativeCylindricalFactor
