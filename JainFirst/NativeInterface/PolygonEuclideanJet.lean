module

public import JainFirst.NativeInterface.PolygonSourceFrame
public import JainFirst.StripGluingWeak
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.StripGluingWeak

/-! Euclidean value and derivative on a physical coordinate window are
obtained from the literal weighted polygon jet by its actual frame inverse. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface

open StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "EulerJet" => (V × (ℂ →L[ℝ] V))

/-- The ordinary Euclidean jet coefficient in the original polygon's physical coordinates. -/
def polygonEuclideanJetCoefficient (S : SobolevData) (w : ℂ) : Jet →L[ℝ] EulerJet :=
  (S.weight w)⁻¹ • (ContinuousLinearMap.fst ℝ V (V × V)).prod
    (((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip (S.sourceFrame w).inverse).comp
      (jetDerivativeL (V := V)))

theorem polygonEuclideanJetCoefficient_apply (S : SobolevData) (w : ℂ) (a : Jet) :
    polygonEuclideanJetCoefficient S w a =
      (S.weight w)⁻¹ • (a.1, (jetDerivativeL a).comp (S.sourceFrame w).inverse) := rfl

variable {n : ℕ} {d : Domain n} {S : SobolevData}

theorem contDiffOn_polygonEuclideanJetCoefficient [FiniteDimensional ℝ V] (hS : S.Valid d) :
    ContDiffOn ℝ ∞ (polygonEuclideanJetCoefficient (V := V) S) d.surface := by
  have hw : ContDiffOn ℝ ∞ (fun w ↦ (S.weight w)⁻¹) d.surface :=
    hS.2.2.1.inv (fun w hw ↦ (hS.2.2.2.2.2 w hw).1.ne')
  have ht : ContDiffOn ℝ ∞ (fun w ↦ (S.sourceFrame w).inverse) d.surface :=
    (S.contDiffOn_sourceFrame hS).clm_inverse (fun w hw ↦ S.sourceFrame_isInvertible hS hw)
  apply contDiffOn_clm_apply.2
  intro q
  have h := ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V) (jetDerivativeL q)).contDiff
    |>.comp_contDiffOn ht
  exact hw.smul (contDiffOn_const.prodMk h)

theorem polygonEuclideanJetCoefficient_weightedJet (hS : S.Valid d) (ξ : ℂ → V)
    {w : ℂ} (hw : w ∈ d.surface) :
    polygonEuclideanJetCoefficient S w (weightedJet S d ξ w) =
      (ξ w, fderivWithin ℝ ξ d.surface w) := by
  let D := fderivWithin ℝ ξ d.surface w
  have hz := (hS.2.2.2.2.2 w hw).1.ne'
  rw [weightedJet, map_smul, polygonEuclideanJetCoefficient_apply, smul_smul, mul_inv_cancel₀ hz,
    one_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  have hh := (S.sourceFrame_isInvertible hS hw).self_apply_inverse v
  rw [SobolevData.sourceFrame_apply] at hh
  change (jetDerivativeL ((ξ w), D (S.first w), D (S.second w)))
    ((S.sourceFrame w).inverse v) = D v
  rw [jetDerivativeL_apply, ← D.map_smul, ← D.map_smul, ← D.map_add, hh]

end JainFirst.NativeInterface
