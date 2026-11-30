module

public import JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.Strip

/-!
# Free regular regions in the original target-time coordinates

The time–target homeomorphism includes the actual chord-time clamp, so its
identity with the straightened strip holds on the entire total map. The
open testing region uses the real time on the open strip.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M}
  (A : StripData (I := I) (M := M) σ) (hσ : σ.IsNondegenerate)

/-- Height-untwisting on target-time, including the same global time clamp as
the compactified strip map. -/
def chordFlowTimeTargetHomeomorph : (ℝ × M) ≃ₜ (ℝ × M) where
  toFun p := (p.1, chordFlow A (chordParameter p.1) 0 p.2)
  invFun p := (p.1, chordFlow A 0 (chordParameter p.1) p.2)
  left_inv p := by
    dsimp only
    rw [chordFlow_trans A hσ, chordFlow_self]
  right_inv p := by
    dsimp only
    rw [chordFlow_trans A hσ, chordFlow_self]
  continuous_toFun :=
    let hc := continuous_subtype_val.comp (show Continuous chordParameter from continuous_projIcc)
    continuous_fst.prodMk ((chordFlow_contMDiff A hσ).continuous.comp
      (((hc.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd))
  continuous_invFun :=
    let hc := continuous_subtype_val.comp (show Continuous chordParameter from continuous_projIcc)
    continuous_fst.prodMk ((chordFlow_contMDiff A hσ).continuous.comp
      ((continuous_const.prodMk (hc.comp continuous_fst)).prodMk continuous_snd))

/-- The physical open set of times and points where the compatible structure
may vary, with the prescribed moving closed collars removed. -/
def chordFlowFreeTarget (U : Set M) : Set (ℝ × M) :=
  (Ioo (0 : ℝ) 1 ×ˢ univ) ∩
    (fun p : ℝ × M ↦ chordFlow A p.1 0 p.2) ⁻¹' Uᶜ

include hσ in
theorem isOpen_chordFlowFreeTarget {U : Set M} (hU : IsClosed U) :
    IsOpen (chordFlowFreeTarget A U) :=
  (isOpen_Ioo.prod isOpen_univ).inter (hU.isOpen_compl.preimage
    ((chordFlow_contMDiff A hσ).continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)))

variable {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)

private theorem chordFlowTimeTarget_strip (z : ℝ × ℝ) :
    chordFlowTimeTargetHomeomorph A hσ (z.2, stripMap u.map z) =
      (z.2, stripMap (chordFlowStraightenedMap hσ u) z) := rfl

/-- Injective preimage localization and true nonzero covariant transverse
velocity transfer from the exact straightened strip to the physical equation. -/
theorem chordFlow_physical_freeRegion {U : Set M} {W : Set (ℝ × ℝ)}
    (hW : ∀ z ∈ W, let v := stripMap (chordFlowStraightenedMap hσ u)
      z ∈ openStrip ∧ v z ∉ U ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) ≠ 0 ∧
        (𝓝 (z.2, v z)).comap (fun w ↦ (w.2, v w)) ≤ 𝓝 z) :
    ∀ z ∈ W, z ∈ openStrip ∧ (z.2, stripMap u.map z) ∈ chordFlowFreeTarget A U ∧
      stripTimeDerivative A u.map z ≠ 0 ∧
      (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z := by
  intro z hz
  obtain ⟨hzS, hzU, hzD, hzQ⟩ := hW z hz
  let F (w : ℝ × ℝ) := (w.2, stripMap u.map w)
  let H := chordFlowTimeTargetHomeomorph A hσ
  have heq : (fun w ↦ (w.2, stripMap (chordFlowStraightenedMap hσ u) w)) = H ∘ F :=
    funext fun w ↦ (chordFlowTimeTarget_strip A hσ u w).symm
  refine ⟨hzS, ⟨⟨hzS, mem_univ _⟩, ?_⟩, ?_, ?_⟩
  · change chordFlow A z.2 0 (stripMap u.map z) ∉ U
    rwa [← stripMap_chordFlowStraightenedMap hσ u (Ioo_subset_Icc_self hzS)]
  · intro h
    let v := stripMap (chordFlowStraightenedMap hσ u)
    let e := chordFlowTangentTransport A hσ (v z) z.2
    have he : (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) = 0 :=
      (chordFlowStraightenedMap_derivatives hσ u hzS).2.trans h
    exact hzD (e.injective (he.trans (e.map_zero.symm)))
  · change (𝓝 (F z)).comap F ≤ 𝓝 z
    rw [H.nhds_eq_comap (F z), Filter.comap_comap]
    rw [heq] at hzQ
    exact hzQ

end JainFirst.Floer.V4
