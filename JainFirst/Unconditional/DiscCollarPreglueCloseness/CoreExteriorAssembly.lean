module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.ComparePhysicalCore
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PreglueExterior
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.WholeSquareReadback

/-! Core and exterior estimates are compared at the same physical
radius and original node; no cutoff radius or mark is reselected. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}
  {upper : Bool}

theorem nativeWholeSquareClose_of_core_and_chordExterior
    (hω : form.IsSymplectic) (d : AttachedDisc x upper) (u : ℕ → Strip D x x)
    (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hActual : TendstoLocallyUniformlyOn
      (fun n z ↦ (u n).complexMap (boundaryAffine upper s (ε n) z))
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) atTop upperHalfPlane)
    (hOutside : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      ε n * R ≤ ‖sideCoordinate upper s p‖ →
        dist (stripMap (u n).map p) (x.val (chordParameter p.2)) < η) :
    Tendsto (fun n ↦ dist (u n).map (compactifiedMap hω.isNondegenerate d s (hε n)))
      atTop (𝓝 0) := by
  apply nativeWholeSquareClose_of_originalPhysical hω.isNondegenerate d u s hε
  intro η hη
  have hh : η / 2 > 0 := by positivity
  obtain ⟨R₁,_hR₁,hOut⟩ := hOutside (η / 2) hh
  obtain ⟨R₂,_hR₂,hPreg⟩ := nativePreglueCloseToChord_outside_scaledCore hω d s (η / 2) hh
  let R := max R₁ R₂
  have hCore := nativePhysicalCoreCompare hω d u s hε hε₀ hActual R η hη
  filter_upwards [hCore,hOut] with n hnCore hnOut p hp
  by_cases h : ‖sideCoordinate upper s p‖ ≤ ε n * R
  · exact hnCore p hp h
  · have h₁ : ε n * R₁ ≤ ‖sideCoordinate upper s p‖ :=
      (mul_le_mul_of_nonneg_left (le_max_left R₁ R₂) (hε n).le).trans (lt_of_not_ge h).le
    have h₂ : ε n * R₂ ≤ ‖sideCoordinate upper s p‖ :=
      (mul_le_mul_of_nonneg_left (le_max_right R₁ R₂) (hε n).le).trans (lt_of_not_ge h).le
    have h₃ := hnOut p hp h₁
    have h₄ := hPreg (ε n) (hε n) p hp h₂
    exact (dist_triangle _ (x.val (chordParameter p.2)) _).trans_lt
      (by rw [dist_comm (x.val (chordParameter p.2))]; linarith only [h₃, h₄])

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_core_and_chordExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_core_and_chordExterior
