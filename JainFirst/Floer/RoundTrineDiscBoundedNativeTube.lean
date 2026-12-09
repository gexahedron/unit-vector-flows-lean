module

public import JainFirst.Floer.RoundTrineDiscNativeTube
public import JainFirst.Floer.RoundTrineDiscNativeFrameBounds
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates

/-!
# Uniform same-frame bounds on an open native jet neighbourhood

The original bounded closed-source value map is made small in supremum
norm. All actual fibre points then lie inside the compact half-radius
of the very same finite tube and the inverse vertical frame bounds
apply to the very same recorded differential.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 2400000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Restrict the actual coordinate region while retaining a dense smooth
core and two-sided absolute native bounds for exactly its vertical inverse
frame. The uniform bound is not accepted for some independently chosen frame. -/
theorem exists_roundTrineDiscBoundedNativeFrameDomain (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    {U core : Set (RoundTrineDiscAmbientGraph (q := q) i)}
    (hU : IsOpen U) (hcore₀ : 0 ∈ core) (hcore : core ⊆ U) (hdense : U ⊆ closure core)
    (map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct)
    (frame : ∀ x z, TangentSpace triangleModel (map x z) ≃L[ℝ] T)
    (hd : ∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ d.symm d.target) {r : ℝ} (hr : 0 < r)
    (hTarget : ∀ z ∈ closedDisc, ∀ s ∈ ball (0 : V) r, (z, s) ∈ d.target)
    (hmap : ∀ x ∈ U, ∀ z : K, map x z =
      roundTrineNativeFibre i g d z (representativeL hq (roundTrineDiscAmbientWeakEquiv hq i x).val z))
    (hDer : ∀ x ∈ U, ∀ z : K,
      HasMFDerivAt 𝓘(ℝ, V) triangleModel (roundTrineNativeFibre i g d z)
        (representativeL hq (roundTrineDiscAmbientWeakEquiv hq i x).val z)
        ((frame x z).symm.toContinuousLinearMap.comp roundTrineAmbientLinear.symm.toContinuousLinearMap)) :
    ∃ (W : Set (RoundTrineDiscAmbientGraph (q := q) i)) (C : ℝ),
      IsOpen W ∧ W ⊆ U ∧ 0 ∈ W ∩ core ∧ W ⊆ closure (W ∩ core) ∧ 0 < C ∧
      ∀ x ∈ W, ∀ z ∈ closedDisc, ∀ v,
        ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (map x z) v‖ ∧
        ‖tangentSpaceCastModel triangleModel (map x z) v‖ ≤ C * ‖frame x z v‖ := by
  let X := RoundTrineDiscAmbientGraph (q := q) i
  let Q : X →L[ℝ] C(K, V) := (representativeL hq).comp
    ((RoundTrineDiscWeakGraph hq i).subtypeL.comp (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap)
  let W := U ∩ Q ⁻¹' ball (0 : C(K, V)) (r / 2)
  have hW : IsOpen W := hU.inter (isOpen_ball.preimage Q.continuous)
  have hW₀ : (0 : X) ∈ W := by
    refine ⟨hcore hcore₀, ?_⟩
    change Q 0 ∈ ball 0 (r / 2)
    rw [Q.map_zero]
    exact mem_ball_self (half_pos hr)
  have hWd : W ⊆ closure (W ∩ core) := fun x hx ↦ hW.inter_closure ⟨hx, hdense hx.1⟩
  obtain ⟨C, hCpos, hBound⟩ :=
    exists_roundTrineDiscNativeUniformFrameBounds_on_tube i g d hd hC hr hTarget
  refine ⟨W, C, hW, inter_subset_left, ⟨hW₀, hcore₀⟩, hWd, hCpos, ?_⟩
  intro x hx z hz v
  let z' : K := ⟨z, hz⟩
  have hs : Q x z' ∈ closedBall (0 : V) (r / 2) := by
    apply mem_closedBall_zero_iff.2
    exact (ContinuousMap.norm_coe_le_norm (Q x) z').trans (mem_ball_zero_iff.1 hx.2).le
  have hm : map x z = roundTrineNativeFibre i g d z (Q x z') := hmap x hx.1 z'
  have H := hBound z hz (Q x z') hs (frame x z) (hDer x hx.1 z') v
  exact hm.symm ▸ H

end JainFirst.NativeInterface.V2
