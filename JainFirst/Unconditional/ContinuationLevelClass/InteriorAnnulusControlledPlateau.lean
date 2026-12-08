module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorAnnulusPinch
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorControlledAnnulusRadius
import Mathlib.Tactic.Linarith

/-!
# Retain chart control through the actual constant-band pinch

The output keeps the entire image of the transition band in the convex
chart part. Consequently a sphere cap cut from that same map, rather
than a separately chosen cap, is close to its prescribed attaching
mark on the entire transition.
-/

@[expose] public noncomputable section

open Function Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- Supported pinch through a constant plateau, with chart control on
the original, un-squeezed region and pointwise fixed complements. -/
theorem exists_controlled_interior_annulus_plateau
    {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : C(X,M)) (r : C(X,ℝ)) {a c₀ c₁ b : ℝ}
    (ha : a < c₀) (hc : c₀ ≤ c₁) (hb : c₁ < b)
    (ψ : OpenPartialHomeomorph M V) {K : Set V} (hK : Convex ℝ K)
    (hKW : K ⊆ ψ.target) {p : M} (hp : p ∈ ψ.source) (hpK : ψ p ∈ K)
    (hf : MapsTo f (r ⁻¹' Icc a b) ψ.source)
    (hChart : MapsTo (ψ ∘ f) (r ⁻¹' Icc a b) K) :
    ∃ g : C(X,M), ∃ H : f.Homotopy g,
      (∀ t x, r x ≤ a ∨ b ≤ r x → H (t,x) = f x) ∧
      (∀ x, r x ∈ Icc c₀ c₁ → g x = p) ∧
      ∀ t x, r x ∈ Icc a b → H (t,x) ∈ ψ.symm '' K := by
  let b' := b-c₁+c₀
  let R : C(X,ℝ) := ⟨fun x ↦ controlledAnnulusRadius c₀ c₁ (r x),
    (continuous_controlledAnnulusRadius c₀ c₁).comp r.continuous⟩
  have hB : c₀ < b' := by dsimp [b']; linarith
  have hRegion (x : X) : R x ∈ Icc a b' ↔ r x ∈ Icc a b :=
    controlledAnnulusRadius_region ha hc hb
  obtain ⟨g,H,hFix,hPlateau,hControl⟩ := exists_interior_annulus_pinch f R ha hB
    ψ hK hKW hp hpK (fun x hx ↦ hf ((hRegion x).1 hx))
    (fun x hx ↦ hChart ((hRegion x).1 hx))
  exact ⟨g,H,fun t x hx ↦ hFix t x (controlledAnnulusRadius_outside ha hc hb hx),
    fun x hx ↦ hPlateau x (controlledAnnulusRadius_mid hx),
    fun t x hx ↦ hControl t x ((hRegion x).2 hx)⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_controlled_interior_annulus_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_controlled_interior_annulus_plateau
