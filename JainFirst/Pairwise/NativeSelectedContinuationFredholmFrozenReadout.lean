module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCovariantDerivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import JainFirst.Analysis.SmoothHilbertParameterBall
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! Evaluate the literal original physical readout at the limiting full
feature and its tangent jet. There is no longitudinal derivative in the
frozen feature, but both the changing physical frame and the persistent
Hamiltonian potential remain in the transverse derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {V A X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

def frozenFeatureJet (χ : ℝ → X) (t : ℝ) : X × (Point →L[ℝ] X) :=
  (χ t, (fderiv ℝ χ t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem frozenReadout_zeroth_derivative
    (q : X × V → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (J : Point × A → A →L[ℝ] A) (H : (Λ × Point) × A → A)
    (a : Λ) (χ : ℝ → X) (t : ℝ) (hχ : ContDiffAt ℝ ∞ χ t)
    (hJ : DifferentiableAt ℝ (fun y ↦ J (clock (χ t), y)) (q (χ t,0)))
    (hH : DifferentiableAt ℝ (fun y ↦ H ((a, clock (χ t)), y)) (q (χ t,0)))
    (hIn : Injective (vertical q (χ t, (0 : V))))
    (hODE : chartBaseFDeriv (fun p : ℝ × V ↦ q (χ p.1,p.2)) t 0 1 =
      H ((a, clock (χ t)), q (χ t,0))) :
    let F (u : ℝ) := vertical q (χ u, (0 : V))
    let J₀ := J (clock (χ t), q (χ t,0))
    let H₀ := fun y ↦ H ((a, clock (χ t)), y)
    ∀ v : V,
      fderiv ℝ (fun x : V ↦ zeroth q clock J H (a, frozenFeatureJet χ t, x)) 0 v =
        cobordismFixedBoundary_smoothLeftInverse (F t)
          (J₀ (fderiv ℝ F t 1 v - fderiv ℝ H₀ (q (χ t,0)) (F t v))) := by
  let Φ (p : ℝ × V) := q (χ p.1, p.2)
  let h (p : ℝ × V) := vertical q (χ p.1, p.2)
  let K (p : ℝ × V) := cobordismFixedBoundary_smoothLeftInverse (h p)
  let J₀ (p : ℝ × A) := J (clock (χ t), p.2)
  let V₀ (p : ℝ × A) := H ((a, clock (χ t)), p.2)
  have hΦ : ContDiffAt ℝ ∞ Φ (t, (0 : V)) :=
    hq.contDiffAt.comp (t,0) ((hχ.comp (t,0) contDiffAt_fst).prodMk contDiffAt_snd)
  have hh : ContDiffAt ℝ ∞ (fun x : V ↦ h (t,x)) 0 := by
    change ContDiffAt ℝ ∞ (fun x : V ↦ vertical q (χ t,x)) 0
    have hp : ContDiffAt ℝ ∞ (fun x : V ↦ (χ t,x)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (contDiff_vertical q hq).contDiffAt.comp 0 hp
  have hI : IsOpen {L : V →L[ℝ] A | Injective L} :=
    isOpen_cobordismFixedBoundary_injectiveOperator
  have hK0 : DifferentiableAt ℝ (fun l : V →L[ℝ] A ↦ cobordismFixedBoundary_smoothLeftInverse l) (h (t,0)) :=
    ((contDiffOn_cobordismFixedBoundary_smoothLeftInverse _ hIn).contDiffAt
      (hI.mem_nhds hIn)).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (fun x : V ↦ K (t,x)) 0 := by
    change DifferentiableAt ℝ
      ((fun l : V →L[ℝ] A ↦ cobordismFixedBoundary_smoothLeftInverse l) ∘ (fun x : V ↦ h (t,x))) 0
    exact hK0.comp 0 (hh.differentiableAt (by simp))
  have hF (u : ℝ) (x : V) :
      chartFibreFDeriv Φ u x = vertical q (χ u, x) := by
    have h₀ : HasFDerivAt (fun y : V ↦ (χ u,y)) (ContinuousLinearMap.inr ℝ X V) x :=
      (hasFDerivAt_const (χ u) x).prodMk (hasFDerivAt_id x)
    exact ((hq.differentiable (by simp) _).hasFDerivAt.comp x h₀).fderiv
  have hB (x : V) : chartBaseFDeriv Φ t x 1 =
      horizontal q (frozenFeatureJet χ t, x) (0,1) := by
    have h₀ : HasFDerivAt (fun u : ℝ ↦ (χ u,x))
        ((fderiv ℝ χ t).prod (0 : ℝ →L[ℝ] V)) t :=
      (hχ.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const x t)
    have h₁ := ((hq.differentiable (by simp) _).hasFDerivAt.comp t h₀).fderiv
    change fderiv ℝ (q ∘ fun u : ℝ ↦ (χ u,x)) t 1 = _
    rw [h₁]
    rfl
  have hLong (x : V) : horizontal q (frozenFeatureJet χ t, x) (1,0) = 0 := by
    change fderiv ℝ q (χ t,x) ((fderiv ℝ χ t) 0, 0) = 0
    rw [map_zero]
    exact map_zero (fderiv ℝ q (χ t,x))
  have hZ (x : V) : zeroth q clock J H (a, frozenFeatureJet χ t, x) =
      K (t,x) (spatialContinuationResidual Φ J₀ V₀ 0 1 t x) := by
    change cobordismFixedBoundary_smoothLeftInverse (vertical q (χ t,x))
      (horizontal q (frozenFeatureJet χ t,x) (1,0) +
        J (clock (χ t), q (χ t,x)) (horizontal q (frozenFeatureJet χ t,x) (0,1) -
          H ((a,clock (χ t)), q (χ t,x)))) = _
    rw [hLong, zero_add, ← hB]
    simp only [K, h, spatialContinuationResidual, map_zero, zero_add]
    rfl
  have hZero : spatialContinuationResidual Φ J₀ V₀ 0 1 t 0 = 0 := by
    have he : chartBaseFDeriv Φ t 0 1 = V₀ (t, Φ (t,0)) := hODE
    rw [spatialContinuationResidual, he, sub_self, map_zero, map_zero, add_zero]
  dsimp only
  intro v
  rw [show (fun x : V ↦ zeroth q clock J H (a, frozenFeatureJet χ t, x)) =
    fun x ↦ K (t,x) (spatialContinuationResidual Φ J₀ V₀ 0 1 t x) from funext hZ]
  rw [fderiv_spatialContinuationResidual_in_frame (hΦ.of_le (by simp)) hJ hH hK 0 1 hZero]
  simp only [show chartBaseFDeriv Φ t 0 1 = V₀ (t, Φ (t,0)) from hODE,
    sub_self, map_zero, zero_apply, zero_add, hF]
  rfl

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
