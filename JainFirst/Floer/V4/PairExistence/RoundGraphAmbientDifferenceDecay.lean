module

public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTailJets
public import JainFirst.Native.StripAnalysis.DifferenceDecay
import all JainFirst.Floer.Strip

/-! First-jet decay of the actual ambient difference of two native strips. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "L" X => V2.decoratedLabels G X
local notation "ι" => sphereProductInclusion D

omit [Fintype V] in
/-- The common chord cancels in the original ambient first jet. No norm
closeness or smallness assumption is needed for this decay statement. -/
theorem exists_roundGraphAmbientDifference_firstJet_decay
    (A : StripData (I := Iₛ) (sphereProductForm D))
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)}
    (u w : Strip A input output) (rate : ℝ)
    (huEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|))
    (hwEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap w.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|)) :
    let e := fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|) := by
  let f := ι ∘ stripMap w.map
  let g := ι ∘ stripMap u.map
  let ends (out : Bool) (z : Point) :=
    ι ((if out then output else input).val (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn w.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hends : ∀ out, ContDiffOn ℝ ∞ (ends out) closedStrip := by
    intro out
    have hc : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ ι ((if out then output else input).val (chordParameter t))) Width :=
      ((sphereProductInclusion_contMDiff D).comp_contMDiffOn
        (if out then output else input).property.2.2.1).contDiffOn
    exact hc.comp contDiffOn_snd (fun _ hz ↦ hz)
  apply exists_strip_firstJet_decay_of_jets (f - g) rate
  apply exists_stripDifference_jet_decay f g ends hf hg hends rate
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := hwEnd out k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ h z.1 z.2 hz hs⟩
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := huEnd out k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ h z.1 z.2 hz hs⟩

end JainFirst.Floer.V4
