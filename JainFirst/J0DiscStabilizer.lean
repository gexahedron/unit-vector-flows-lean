module

public import JainFirst.J0ActionFields
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Trivial effective stabilizers of Maslov-two triangle discs

The unique simple collision is fixed by every holomorphic self-reparametrization
preserving the disc. The common chart difference has a local inverse at that collision,
so the reparametrization is locally the identity. The analytic identity theorem then
gives the identity on the whole disc. No classification or disc-simplicity theorem is used.

Equality is asserted on the closed source. The global functions used to encode source
automorphisms can differ outside the disc, so equality of those encodings is not claimed.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A simple intrinsic diagonal collision has a nonzero derivative in its common
holomorphic target chart. -/
theorem deriv_diagonalDifference_ne_zero_of_multiplicity_one (u : TrineHolomorphicDisc)
    {i : Fin 3} {a : ℂ} (ha : a ∈ u.diagonalPoints i)
    (hm : u.diagonalMultiplicity i a = 1) : deriv (u.diagonalDifference i a) a ≠ 0 := by
  have hf := u.analyticAt_diagonalDifference i ha
  have htop : analyticOrderAt (u.diagonalDifference i a) a ≠ ⊤ := by
    intro h
    have hm' : analyticOrderNatAt (u.diagonalDifference i a) a = 1 := hm
    simp only [analyticOrderNatAt, h, ENat.toNat_top] at hm'
    exact Nat.zero_ne_one hm'
  have ho : analyticOrderAt (u.diagonalDifference i a) a = 1 := by
    rw [← Nat.cast_analyticOrderNatAt htop]
    exact_mod_cast hm
  have hd := analyticOrderAt_deriv_of_pos hf (n := 0) (by simpa using ho)
  exact hf.deriv.analyticOrderAt_eq_zero.1 hd

/-- A holomorphic self-map of the source preserving a Maslov-two triangle disc is
the identity on the open disc. This supplies the effective automorphism freeness
needed by the marked quotient construction. -/
theorem eqOn_id_of_preserves_maslovTwo (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmap : MapsTo φ (ball 0 1) (ball 0 1))
    (hpres : EqOn (fun z ↦ u (φ z)) u (closedBall 0 1)) :
    EqOn φ id (ball 0 1) := by
  obtain ⟨i, a, _, ha, hi, hm, _⟩ := u.maslovTwo_unique_simple_collision hμ
  have hai : a ∈ u.diagonalPoints i := hi.symm ▸ mem_singleton a
  have hφa : φ a = a := by
    have hpa : u (φ a) = u a := hpres (ball_subset_closedBall ha)
    have hfac : u.diagonalFactors i (φ a) = u.diagonalFactors i a := by
      fin_cases i <;> simp only [diagonalFactors, hpa]
    have hc : φ a ∈ u.diagonalPoints i := ⟨hmap ha, by rw [hfac]; exact hai.2⟩
    simpa only [hi, mem_singleton_iff] using hc
  let f := u.diagonalDifference i a
  have hf : AnalyticAt ℂ f a := u.analyticAt_diagonalDifference i hai
  have hdf : deriv f a ≠ 0 :=
    u.deriv_diagonalDifference_ne_zero_of_multiplicity_one hai hm
  let r := hf.hasStrictDerivAt.localInverse f (deriv f a) a hdf
  have hr : ∀ᶠ z in 𝓝 a, r (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hdf
  have hcφ : ContinuousAt φ a :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
  have hrφ : ∀ᶠ z in 𝓝 a, r (f (φ z)) = φ z := by
    have h := hcφ.tendsto
    rw [hφa] at h
    exact h.eventually hr
  have heq : φ =ᶠ[𝓝 a] id := by
    filter_upwards [hr, hrφ, isOpen_ball.mem_nhds ha] with z hz hzφ hzD
    have hp : u (φ z) = u z := hpres (ball_subset_closedBall hzD)
    have hfp : f (φ z) = f z := by
      dsimp only [f, diagonalDifference, diagonalFactors]
      rw [hp]
    exact hzφ.symm.trans ((congrArg r hfp).trans hz)
  exact (hφ.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_id (convex_ball (0 : ℂ) 1).isPreconnected ha heq

/-- Continuity up to the boundary extends the effective stabilizer statement to
the closed source used in the actual disc-moduli equivalence relation. -/
theorem eqOn_id_closed_of_preserves_maslovTwo (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hcφ : ContinuousOn φ (closedBall 0 1))
    (hmap : MapsTo φ (ball 0 1) (ball 0 1))
    (hpres : EqOn (fun z ↦ u (φ z)) u (closedBall 0 1)) :
    EqOn φ id (closedBall 0 1) :=
  (u.eqOn_id_of_preserves_maslovTwo hμ hφ hmap hpres).of_subset_closure
    hcφ continuousOn_id ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])

/-- Every actual source automorphism preserving a Maslov-two triangle disc acts
trivially on the closed disc used by `DiscModuli`. -/
theorem eqOn_id_of_discAutomorphism (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) (φ : Floer.DiscAutomorphism)
    (hpres : EqOn (fun z ↦ u (φ.toFun z)) u (closedBall 0 1)) :
    EqOn φ.toFun id (closedBall 0 1) :=
  u.eqOn_id_closed_of_preserves_maslovTwo hμ φ.holomorphic φ.continuous φ.interior hpres

end JainFirst.TrineHolomorphicDisc
