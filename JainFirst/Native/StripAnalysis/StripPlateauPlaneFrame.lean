module

public import JainFirst.Native.StripAnalysis.StripProjectedEndFrame
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Floer.V4.PairExistence.StripParameterInverse
import all JainFirst.Native.StripAnalysis.StripProjectedEndFrame
import all JainFirst.Floer.Strip

/-! Smooth real frames of exact moving planes that are constant along both tails. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Floer.V4 (contDiff_stripParameter_val)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth fixed-rank projection field with two eventual constant planes has a smooth
full-rank frame with exactly those ranges and with constant frames on the same two ends. -/
theorem exists_contDiff_stripPlaneFrame_of_plateau
    (P : ℝ → Submodule ℝ V) (Q : Bool → Submodule ℝ V) (n : ℕ)
    (hP : ContDiff ℝ ∞ (fun s ↦ (P s).starProjection))
    (hRank : ∀ s, Module.finrank ℝ (P s) = n)
    (hEnd : ∀ b, ∀ᶠ s in stripAxisTail b, P s = Q b) :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] V)
      (B : Bool → EuclideanSpace ℝ (Fin n) →L[ℝ] V),
      ContDiff ℝ ∞ A ∧ (∀ s, Injective (A s)) ∧ (∀ s, (A s).range = P s) ∧
        ∀ b, ∀ᶠ s in stripAxisTail b, A s = B b := by
  have hRankEnd (b : Bool) : Module.finrank ℝ (Q b) = n := by
    have hx := hEnd b
    cases b
    · rcases (eventually_atBot.mp hx) with ⟨s, hs⟩
      rw [← hs s le_rfl]
      exact hRank s
    · rcases (eventually_atTop.mp hx) with ⟨s, hs⟩
      rw [← hs s le_rfl]
      exact hRank s
  have hLim (b : Bool) : Tendsto (fun s ↦ (P s).starProjection)
      (stripAxisTail b) (𝓝 (Q b).starProjection) :=
    tendsto_const_nhds.congr' ((hEnd b).mono fun _ hs ↦
      (congrArg (fun U : Submodule ℝ V ↦ U.starProjection) hs).symm)
  obtain ⟨p, hInterior, hL, hR, hp⟩ := exists_compactified_plane_projection P (Q false) (Q true) n
    hP.continuous (hLim false) (hLim true) hRank (hRankEnd false) (hRankEnd true)
  have hS : ContDiff ℝ ∞ (p ∘ stripParameter) := by
    convert hP using 1
    exact funext hInterior
  have hCoord (b : Bool) : Tendsto stripParameter (stripAxisTail b) (𝓝 (stripAxisEndpoint b)) := by
    cases b
    · exact stripParameter_tendsto_atBot
    · exact stripParameter_tendsto_atTop
  obtain ⟨A, B, hA, hi, hRange, _, hTail⟩ := exists_contDiff_projection_frame_projected_ends
    p p.continuous (fun t ↦ (hp t).1) n (fun t ↦ (hp t).2)
    stripParameter contDiff_stripParameter_val hCoord hS
  refine ⟨A, fun b ↦ (Q b).starProjection ∘L B b, hA, hi, ?_, ?_⟩
  · intro s
    rw [hRange, hInterior]
    exact (P s).range_starProjection
  · intro b
    filter_upwards [hEnd b, hTail b] with s hs ha
    rw [ha, hInterior, hs]

end JainFirst.Native.StripAnalysis

