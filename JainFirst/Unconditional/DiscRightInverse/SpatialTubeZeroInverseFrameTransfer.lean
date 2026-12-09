module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Exact model inverse of the supplied spatial strip tube at its zero
state. Transfer only along an equality of the actual compact tube. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "W" => StripW1p δ planes 4

/-- The model-space inverse of the actual frame at zero. -/
def SpatialStripTube.zeroModelInverseFrame
    (T : SpatialStripTube I (M := M) δ planes) (p : Point) : E →L[ℝ] E :=
  (tangentSpaceCastModel I (stripMap (T.map (0 : W)) p)).toContinuousLinearMap.comp
    (T.frame (0 : W) p).symm.toContinuousLinearMap

theorem SpatialStripTube.zeroModelInverseFrame_apply
    (T : SpatialStripTube I (M := M) δ planes) (p : Point)
    (hp : p ∈ Floer.closedStrip) (v : E) :
    T.zeroModelInverseFrame p v =
      tangentSpaceCastModel I (T.tube (p,0))
        (mfderiv 𝓘(ℝ,E) I (fun a : E ↦ T.tube (p,a)) (0 : E) v) := by
  let x := T.value (0 : W) ⟨p,hp⟩
  have hx : x = 0 := by simp [x]
  have hxs : x ∈ ball (0 : E) T.radius := T.value_ball T.zero_mem_region ⟨p,hp⟩
  have hsymm : (show E from (T.frame (0 : W) p).symm v) =
      (show E from mfderiv 𝓘(ℝ,E) I (fun a : E ↦ T.tube (p,a)) x v) :=
    (congrArg (fun a : E ≃L[ℝ] E ↦ a.symm v)
      (T.frame_eq_tubeFrame T.zero_mem_region hp)).trans
      (T.tube_frame_symm p x hxs v)
  change (show E from (T.frame (0 : W) p).symm v) =
    (show E from mfderiv 𝓘(ℝ,E) I (fun a : E ↦ T.tube (p,a)) 0 v)
  exact hsymm.trans (congrArg
    (fun a ↦ (show E from mfderiv 𝓘(ℝ,E) I (fun b : E ↦ T.tube (p,b)) a v)) hx)

theorem SpatialStripTube.norm_zeroModelInverseFrame_le_of_compactTube_eq
    (T : SpatialStripTube I (M := M) δ planes)
    (F : Square × E → M) (hF : T.compactTube = F) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ q : Square, ∀ v : E,
      ‖tangentSpaceCastModel I (F (q,0))
        (mfderiv 𝓘(ℝ,E) I (fun a : E ↦ F (q,a)) (0 : E) v)‖ ≤ B * ‖v‖)
    (p : Point) (hp : p ∈ Floer.closedStrip) : ‖T.zeroModelInverseFrame p‖ ≤ B := by
  let q : Square := (stripParameter p.1,chordParameter p.2)
  have hPull : (fun a : E ↦ T.tube (p,a)) = fun a : E ↦ F (q,a) := by
    funext a
    exact (T.compactTube_pullback p a).symm.trans (congrFun hF (q,a))
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  rw [T.zeroModelInverseFrame_apply p hp v]
  change ‖(show E from mfderiv 𝓘(ℝ,E) I (fun a : E ↦ T.tube (p,a)) (0 : E) v)‖ ≤ _
  rw [hPull]
  exact hBound q v

end JainFirst.NativeInterface.V2

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.norm_zeroModelInverseFrame_le_of_compactTube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.norm_zeroModelInverseFrame_le_of_compactTube_eq
