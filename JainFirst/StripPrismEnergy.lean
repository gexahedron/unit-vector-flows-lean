module

public import JainFirst.StripPrismRelativeArea
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.PolygonArea
import Mathlib.Tactic.Linarith

/-!
# Hamiltonian energy from a smooth labelled exhaustion

The analytic improper-area normalization applies to arbitrary native strip data.
A smooth labelled exhaustion with vanishing cap area identifies its limit with
the labelled area evaluation. The existence of that exhaustion is explicit;
this module does not assert a cap construction for varying target structures.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₘ" I:max X:max => SSet.chainComplex (smoothSingularSubcomplex I X : SSet) Zₘ

variable {E H M F H' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace H' (stripLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (stripLabels L₀ L₁ j)]
  [∀ j, IsManifold I' ∞ (stripLabels L₀ L₁ j)]
  {input output : HamiltonianChord D L₀ L₁}

/-- Smooth capped representatives with vanishing area correction give the exact native
Hamiltonian energy/class identity. All cutoffs, smooth chains, and class matches are explicit. -/
theorem Strip.energy_eq_areaEvaluation_of_smooth_exhaustion
    (hω : form.IsNondegenerate) (hclosed : mextDeriv form.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : stripLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : stripLabels L₀ L₁ j → M) form.val = 0)
    (u : Strip D input output)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1)
    (s : ℕ → (Cₘ I M).X 2)
    (l : ℕ → ∀ j, (Cₘ I' (stripLabels L₀ L₁ j)).X 1)
    (hrep : ∀ n, u.polygonClass = PolygonClass.ofChains (X := TopCat.of M)
      (stripLabels L₀ L₁) ((PolygonClass.smoothChainInclusion I).f 2 (s n))
        (PolygonClass.side (X := TopCat.of M) (stripLabels L₀ L₁) false 1
          ((PolygonClass.smoothChainInclusion I').f 1 (l n false)) +
        PolygonClass.side (X := TopCat.of M) (stripLabels L₀ L₁) true 1
          ((PolygonClass.smoothChainInclusion I').f 1 (l n true))))
    (hcap : Tendsto (fun n ↦ integrationIntCochain form.val (s n) -
      ∫ z in Icc (a n, c n) (b n, d n),
        stripSymplecticAreaDensity form (stripMap u.map) z) atTop (𝓝 0)) :
    u.energy = PolygonClass.areaEvaluation (stripLabels L₀ L₁) form hclosed hSmooth hVan
      u.polygonClass + input.hamiltonianIntegral - output.hamiltonianIntegral := by
  let area := PolygonClass.areaEvaluation (stripLabels L₀ L₁) form hclosed hSmooth hVan
  have hnorm := (PolygonClass.exists_areaEvaluation (stripLabels L₀ L₁)
    form hclosed hSmooth hVan).choose_spec
  have heval (n : ℕ) : area u.polygonClass = integrationIntCochain form.val (s n) := by
    rw [hrep n]
    have hsplit := PolygonClass.ofChains_add (X := TopCat.of M) (stripLabels L₀ L₁)
      ((PolygonClass.smoothChainInclusion I).f 2 (s n)) 0
      (PolygonClass.side (X := TopCat.of M) (stripLabels L₀ L₁) false 1
        ((PolygonClass.smoothChainInclusion I').f 1 (l n false)))
      (PolygonClass.side (X := TopCat.of M) (stripLabels L₀ L₁) true 1
        ((PolygonClass.smoothChainInclusion I').f 1 (l n true)))
    rw [add_zero] at hsplit
    rw [hsplit, map_add, PolygonClass.areaEvaluation_of_smoothSide]
    change integrationIntCochain form.val (s n) +
      (PolygonClass.areaEvaluation (stripLabels L₀ L₁) form hclosed hSmooth hVan)
        (PolygonClass.ofChains (X := TopCat.of M) (stripLabels L₀ L₁) 0 _) = _
    rw [show (PolygonClass.areaEvaluation (stripLabels L₀ L₁) form hclosed hSmooth hVan)
      (PolygonClass.ofChains (X := TopCat.of M) (stripLabels L₀ L₁) 0
        (PolygonClass.side (X := TopCat.of M) (stripLabels L₀ L₁) true 1
          ((PolygonClass.smoothChainInclusion I').f 1 (l n true)))) = 0 from
      hnorm.2 true (l n true), add_zero]
  have hlim := hcap.add
    (u.tendsto_symplecticArea_rectangles hω ha hb hc hd hab hcpos hcd hdlt)
  rw [zero_add] at hlim
  have hconstant : Tendsto (fun _ : ℕ ↦ area u.polygonClass) atTop
      (𝓝 (u.energy - input.hamiltonianIntegral + output.hamiltonianIntegral)) := by
    exact hlim.congr fun n ↦ (sub_add_cancel _ _).trans (heval n).symm
  have heq := tendsto_nhds_unique hconstant tendsto_const_nhds
  change u.energy = area u.polygonClass + _ - _
  linarith

end JainFirst.Floer
