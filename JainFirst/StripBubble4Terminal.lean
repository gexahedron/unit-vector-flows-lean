module

public import JainFirst.StripBubble4Area
public import JainFirst.J0TriangleDiscCompactness
public import JainFirst.StripBubbleEnergy
import all JainFirst.StripBubble2Footprints
import all JainFirst.StripBubbleEnergy

/-!
# Geometric footprint steps and the boundary disc stopping bound

Removing an actual measurable footprint with its component mass constructs a
native extraction step. For product triangle discs the checked area threshold
gives the explicit stopping bound `floor (E / (2π))`. This terminal relation
concerns disc removal; it does not equate positive base-curve energy with
concentration.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- An eventually contained measurable footprint whose actual mass tends to the component
energy produces a genuine residual-region extraction step. -/
theorem footprintStep_of_contained_mass_limit
    (u : ℕ → Floer.Strip D input output)
    {J₀ : SmoothAlmostComplexStructure I M} {L : Fin 2 → Set M}
    (b : BubbleComponent D J₀ L) {S P : ℕ → Set ℂ}
    (hS : ∀ n, MeasurableSet (S n)) (hP : ∀ n, MeasurableSet (P n))
    (hPS : ∀ᶠ n in atTop, P n ⊆ S n)
    (hmass : Tendsto (fun n ↦ ∫ z in P n, (u n).complexDensity z)
      atTop (𝓝 b.energy)) :
    FootprintStep u S b (fun n ↦ S n \ P n) := by
  refine ⟨fun n ↦ (hS n).diff (hP n), fun n ↦ sdiff_subset, ?_⟩
  apply hmass.congr'
  filter_upwards [hPS] with n hn
  have heq : S n \ (S n \ P n) = P n := by
    ext z
    constructor
    · rintro ⟨hzS, hz⟩
      by_contra hzP
      exact hz ⟨hzS, hzP⟩
    · intro hz
      exact ⟨hn hz, fun h ↦ h.2 hz⟩
  rw [heq]

end JainFirst.StripCompactness

namespace JainFirst.Floer

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}

/-- An actual nonconstant triangle disc, with its boundary label, as a native component. -/
def triangleDiscBubbleComponent
    (d : Σ _b : Fin 2, {d : HolomorphicDisc triangleModel triangle triangleProductStructure //
      d.val.Nonconstant}) :
    StripCompactness.BubbleComponent D triangleProductStructure (fun _ ↦ triangle) :=
  Sum.inr d

/-- Boundary triangle-disc extraction terminates after at most `floor (E/(2π))`
actual discs, with the native residual-plus-area budget. No abstract stepwise
energy inequality is required. Sphere extraction is a separate relation. -/
theorem exists_terminal_triangle_disc_footprints
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (S : ℕ → Set ℂ) :
    ∃ (bs : List (Σ _b : Fin 2,
        {d : HolomorphicDisc triangleModel triangle triangleProductStructure //
          d.val.Nonconstant})) (T : ℕ → Set ℂ),
      StripCompactness.ExtractionChain
        (fun S d T ↦ StripCompactness.FootprintStep u S
          (triangleDiscBubbleComponent d) T) S bs T ∧
      (∀ d U, ¬ StripCompactness.FootprintStep u T
        (triangleDiscBubbleComponent d) U) ∧
      0 ≤ StripCompactness.residualEnergy u T ∧
      StripCompactness.residualEnergy u T +
        (bs.map (fun d ↦ d.2.val.val.area trineProductForm)).sum ≤
          StripCompactness.residualEnergy u S ∧
      bs.length ≤ ⌊StripCompactness.residualEnergy u S / (2 * Real.pi)⌋₊ ∧
      bs.length ≤ ⌊A / (2 * Real.pi)⌋₊ := by
  have hgap (d : Σ b : Fin 2,
      {d : HolomorphicDisc triangleModel triangle triangleProductStructure //
        d.val.Nonconstant}) : 2 * Real.pi ≤ d.2.val.val.area trineProductForm :=
    triangleProduct_two_pi_le_disc_area d.2.val d.2.property
  obtain ⟨bs, T, hc, ht, hb, hn⟩ := StripCompactness.exists_terminal_extraction_of_energy_gap
    (R := fun S d T ↦ StripCompactness.FootprintStep u S
      (triangleDiscBubbleComponent d) T)
    (by positivity : 0 < 2 * Real.pi) (StripCompactness.residualEnergy_nonneg u hA) hgap
    (fun _ _ _ hs ↦ StripCompactness.residualEnergy_step u hA hs.1 hs.2.1 hs.2.2) S
  exact ⟨bs, T, hc, ht, StripCompactness.residualEnergy_nonneg u hA T, hb, hn,
    hn.trans (Nat.floor_mono (div_le_div_of_nonneg_right
      (StripCompactness.residualEnergy_le u hA S) (by positivity)))⟩

end JainFirst.Floer
