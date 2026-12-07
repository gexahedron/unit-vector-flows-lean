module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenVariational
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! The exact original finite end readout undergoes Hamiltonian
normalization by its true linear variational gauge. This is the
covariant zeroth cancellation needed to invert the signed physical
limit operator at the same original weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {V A X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

theorem frozenReadout_variationalGauge_cancels
    (q : X × V → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (J : Point × A → A →L[ℝ] A) (H : (Λ × Point) × A → A)
    (a : Λ) (χ : ℝ → X) (t : ℝ) (hχ : ContDiffAt ℝ ∞ χ t)
    (hJ : DifferentiableAt ℝ (fun y ↦ J (clock (χ t), y)) (q (χ t,0)))
    (hH : DifferentiableAt ℝ (fun y ↦ H ((a, clock (χ t)), y)) (q (χ t,0)))
    (hIn : Injective (vertical q (χ t, (0 : V))))
    (Y : ℝ × V → A) (hY : ContDiffAt ℝ 2 Y (t, (0 : V)))
    (T : ℝ → V →L[ℝ] V)
    (hT : DifferentiableAt ℝ T t)
    (hCenter : (fun u ↦ q (χ u, (0 : V))) =ᶠ[𝓝 t] (fun u ↦ Y (u,0)))
    (hFlow : ∀ᶠ x in 𝓝 (0 : V), chartBaseFDeriv Y t x 1 = H ((a, clock (χ t)), Y (t,x)))
    (hFibre : ∀ᶠ u in 𝓝 t, ∀ v, vertical q (χ u, (0 : V)) (T u v) = chartFibreFDeriv Y u 0 v) :
    let J₀ := principal q clock J (a, frozenFeatureJet χ t, (0 : V))
    let Z₀ := fderiv ℝ (fun x : V ↦ zeroth q clock J H (a, frozenFeatureJet χ t, x)) 0
    ∀ v, J₀ (deriv T t v) + Z₀ (T t v) = 0 := by
  let G (u : ℝ) := vertical q (χ u, (0 : V))
  let J₀ := principal q clock J (a, frozenFeatureJet χ t, (0 : V))
  let K := cobordismFixedBoundary_smoothLeftInverse (G t)
  let X₀ := fun y ↦ H ((a, clock (χ t)), y)
  let A₀ := J (clock (χ t), q (χ t,0))
  let Φ (p : ℝ × V) := q (χ p.1,p.2)
  have hc : Φ (t,0) = Y (t,0) := hCenter.self_of_nhds
  have hD : chartBaseFDeriv Φ t 0 = chartBaseFDeriv Y t 0 := hCenter.fderiv_eq
  have hODE : chartBaseFDeriv Φ t 0 1 = X₀ (q (χ t,0)) := by
    rw [hD, hFlow.self_of_nhds]
    exact congrArg X₀ hc.symm
  have hG : DifferentiableAt ℝ G t := by
    exact ((contDiff_vertical q hq).contDiffAt.comp t
      (hχ.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hX₀ : DifferentiableAt ℝ X₀ (Y (t, 0)) := hc ▸ hH
  have hZ := frozenReadout_zeroth_derivative q hq clock J H a χ t hχ hJ hH hIn hODE
  have h := frozenHamiltonian_variational_cancellation Y G T X₀ A₀ K t hY hX₀ hG hT hFlow hFibre
  dsimp only
  intro v
  rw [hZ]
  change K (A₀ (G t (fderiv ℝ T t 1 v))) +
      K (A₀ (fderiv ℝ G t 1 (T t v) - fderiv ℝ X₀ (q (χ t,0)) (G t (T t v)))) = 0
  rw [show q (χ t,(0 : V)) = Y (t,0) from hc]
  exact h v

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
