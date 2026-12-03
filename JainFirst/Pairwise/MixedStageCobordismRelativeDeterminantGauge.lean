module

public import JainFirst.Floer.V4.PairExistence.StripSphereTransport
public import JainFirst.LabelledSquareDenseMaslovEvaluation
public import Mathlib.Analysis.Complex.Convex
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# An exact axial determinant gauge for the common constant faces

A scalar on the actual planar complex coordinate matches the *whole*
squared determinant frames, not just their phases, at both constant end
faces. Only an invertible complex scalar needs to be interpolated. The
first-strip lower and upper phase factors cancel this same axial gauge,
so the original signed relative loop is left unchanged.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 95000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Fₘ" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "mid" => stripTransportMidpoint
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)

/-- Scaling only the literal plane coordinate has determinant exactly the
scale, independent of how many remaining spherical factors there are. -/
@[expose] def mixedStageCobordismRelativePlanarGauge (z : ℂˣ) : Fₘ ≃L[ℂ] Fₘ :=
  (((LinearEquiv.smulOfUnit (M := ℂ) z).prodCongr
    (LinearEquiv.refl ℂ (ℂ × ℂ))).prodCongr
    (LinearEquiv.refl ℂ (D → ℂ))).toContinuousLinearEquiv

theorem mixedStageCobordismRelativePlanarGauge_apply (z : ℂˣ) (x : Fₘ) :
    mixedStageCobordismRelativePlanarGauge D z x = (((z : ℂ) * x.1.1, x.1.2), x.2) :=
  rfl

theorem mixedStageCobordismRelativePlanarGauge_det (z : ℂˣ) :
    LinearMap.det (mixedStageCobordismRelativePlanarGauge D z).toLinearMap = (z : ℂ) := by
  change LinearMap.det (((LinearEquiv.smulOfUnit (M := ℂ) z).toLinearMap.prodMap
    (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))).prodMap
    (LinearMap.id : (D → ℂ) →ₗ[ℂ] (D → ℂ))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id,
    mul_one, mul_one, LinearMap.det_ring]
  change (z : ℂ) * 1 = (z : ℂ)
  exact mul_one _

private theorem continuous_mixedStageCobordismRelativePlanarGauge_apply
    (p : ChordInterval → ℂˣ) (hp : Continuous p) :
    Continuous (fun z : Square × Fₘ ↦
      mixedStageCobordismRelativePlanarGauge D (p z.1.1) z.2) := by
  have hc : Continuous (fun z : Square × Fₘ ↦ ((p z.1.1 : ℂˣ) : ℂ)) :=
    (Units.continuous_val.comp hp).comp continuous_fst.fst
  exact ((hc.mul continuous_snd.fst.fst).prodMk continuous_snd.fst.snd).prodMk
    continuous_snd.snd

/-- An axial complex change of frame cancels between the first strip's two
horizontal boundary phases. Its determinant need not have unit modulus. -/
theorem mixedStageCobordismRelativePhase_axial
    (A B : Bool → ChordInterval → Fₘ ≃L[ℂ] Fₘ)
    (Q : ChordInterval → Fₘ ≃L[ℂ] Fₘ) (s : ChordInterval) :
    relativeComplexFramePhase (fun b t ↦ (A b t).trans (Q t)) B s =
      relativeComplexFramePhase A B s := by
  simp only [relativeComplexFramePhase, complexFrameSquaredPhase_trans, _root_.mul_inv_rev]
  let c := complexFrameSquaredPhase (Q s)
  let a₀ := complexFrameSquaredPhase (A false s)
  let a₁ := complexFrameSquaredPhase (A true s)
  let b₀ := complexFrameSquaredPhase (B false s)
  let b₁ := complexFrameSquaredPhase (B true s)
  change a₀ * c * (c⁻¹ * a₁⁻¹) * b₀⁻¹ * b₁ = a₀ * a₁⁻¹ * b₀⁻¹ * b₁
  calc
    _ = (c * c⁻¹) * (a₀ * a₁⁻¹ * b₀⁻¹ * b₁) := by ac_rfl
    _ = _ := by simp

/-- Continuous complex frames which are constant on the same two true end
faces can be aligned in the squared determinant bundle by a single axial
gauge. No comparison map between hypothetical boundary models is input. -/
theorem exists_mixedStageCobordismRelativeDeterminantGauge
    (Φ Ψ : Square → Fₘ ≃L[ℂ] Fₘ)
    (hΦend : ∀ (d : Bool) t, Φ (edge d, t) = Φ (edge d, mid))
    (hΨend : ∀ (d : Bool) t, Ψ (edge d, t) = Ψ (edge d, mid)) :
    ∃ (Q : ChordInterval → Fₘ ≃L[ℂ] Fₘ),
      Continuous (fun z : Square × Fₘ ↦ (Q z.1.1) z.2) ∧
      ∀ (d : Bool) t, LinearMap.det (((Q (edge d)).trans (Φ (edge d, t))).toLinearMap) =
        LinearMap.det (Ψ (edge d, t)).toLinearMap := by
  let a (d : Bool) := LinearMap.det (Φ (edge d, mid)).toLinearMap
  let b (d : Bool) := LinearMap.det (Ψ (edge d, mid)).toLinearMap
  have ha (d : Bool) : a d ≠ 0 := (Φ (edge d, mid)).toLinearEquiv.isUnit_det'.ne_zero
  have hb (d : Bool) : b d ≠ 0 := (Ψ (edge d, mid)).toLinearEquiv.isUnit_det'.ne_zero
  let z (d : Bool) : ℂˣ := Units.mk0 (b d / a d) (div_ne_zero (hb d) (ha d))
  let p : Path (z false) (z true) := PathConnectedSpace.somePath _ _
  let Q (s : ChordInterval) := mixedStageCobordismRelativePlanarGauge D (p s)
  refine ⟨Q, continuous_mixedStageCobordismRelativePlanarGauge_apply D p p.continuous, ?_⟩
  intro d t
  have hp : p (edge d) = z d := by
    cases d
    · exact p.source
    · exact p.target
  change LinearMap.det (((mixedStageCobordismRelativePlanarGauge D (p (edge d))).trans
    (Φ (edge d, t))).toLinearMap) = _
  rw [hp, hΦend, hΨend]
  change LinearMap.det ((Φ (edge d, mid)).toLinearMap.comp
    (mixedStageCobordismRelativePlanarGauge D (z d)).toLinearMap) = _
  rw [LinearMap.det_comp, mixedStageCobordismRelativePlanarGauge_det]
  change a d * (b d / a d) = b d
  rw [mul_comm, div_mul_cancel₀ _ (ha d)]

end JainFirst.Pairwise
