module

public import JainFirst.Native.StripAnalysis.TailC1Composition
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Geometry.Manifold.Notation

/-!
# First-jet decay of a geometric readout on a converging end

Actual coordinate decay on the full strip controls any smooth ambient
readout. The chart inverse is only used near the limiting point, including
for the two boundary derivatives within the strip.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth readout of the same actual map retains its exponential end rate
from the given centered chart, with the derivative within the closed strip. -/
theorem exists_closedStrip_tail_C1_smoothReadout
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {a : M} (ha : a ∈ ψ.source)
    (hzero : ψ a = 0) (r : M → W) (hr : ContMDiff I 𝓘(ℝ, W) ∞ r)
    {u : Point → M} (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u S)
    {ℓ : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ ℓ (𝓝 0)) {B : ℝ} (hB : 0 < B)
    (hTail : ∀ᶠ s in ℓ, ∀ t ∈ Width, u (s, t) ∈ ψ.source ∧
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ B * ρ s) :
    ∃ C > 0, ∀ᶠ s in ℓ, ∀ t ∈ Width, DifferentiableWithinAt ℝ (r ∘ u) S (s, t) ∧
      ‖r (u (s, t)) - r a‖ + ‖fderivWithin ℝ (r ∘ u) S (s, t)‖ ≤ C * ρ s := by
  let g := r ∘ ψ.symm
  have htgt : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source ha
  have hg₀ : ContDiffAt ℝ 1 g 0 :=
    (((hr.contMDiffAt.comp (0 : V)
      ((ψ.symm.contMDiffOn _ htgt).contMDiffAt (ψ.open_target.mem_nhds htgt))).contDiffAt).of_le (by simp))
  have hgzero : g 0 = r a := by
    change r (ψ.symm 0) = r a
    rw [← hzero]
    exact congrArg r (ψ.left_inv ha)
  have hCoord : ∀ᶠ s in ℓ, ∀ t ∈ Width, DifferentiableWithinAt ℝ (ψ ∘ u) S (s, t) ∧
      ‖(ψ ∘ u) (s, t) - 0‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hTail] with s hs
    intro t ht
    refine ⟨?_, by simpa only [Function.comp_apply, sub_zero] using (hs t ht).2⟩
    exact ((ψ.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt (s, t)
      (hu.mdifferentiableOn (by simp) (s, t) ht)).differentiableWithinAt
  obtain ⟨C, hC, hEst⟩ := exists_closedStrip_tail_C1_comp g hg₀ hρ hB hCoord
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTail, hEst] with s hp he
  intro t ht
  let z : Point := (s, t)
  have hSource : ∀ᶠ w in 𝓝[S] z, u w ∈ ψ.source :=
    (hu.continuousOn z ht).eventually (ψ.open_source.mem_nhds (hp t ht).1)
  have hEq : g ∘ (ψ ∘ u) =ᶠ[𝓝[S] z] r ∘ u := by
    filter_upwards [hSource] with w hw
    exact congrArg r (ψ.left_inv hw)
  have hEq₀ : g ((ψ ∘ u) z) = r (u z) := congrArg r (ψ.left_inv (hp t ht).1)
  refine ⟨((hr.comp_contMDiffOn hu).mdifferentiableOn (by simp) z ht).differentiableWithinAt, ?_⟩
  have hh := he t ht
  change ‖g ((ψ ∘ u) z) - g 0‖ + ‖fderivWithin ℝ (g ∘ (ψ ∘ u)) S z‖ ≤ C * ρ s at hh
  rwa [hEq₀, hgzero, hEq.fderivWithin_eq_of_mem ht] at hh

end JainFirst.Native.StripAnalysis
