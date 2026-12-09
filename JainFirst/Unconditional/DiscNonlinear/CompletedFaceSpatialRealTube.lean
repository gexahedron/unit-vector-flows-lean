module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.SpatialTube
import all JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube

/-! Recover the same actual real tube from a completed offset chart and
its geometric tube witness; the nonlinear section is not replaced. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ProperSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
  (c : StripSectionChart (I := I) A input output 4 δ)
  (S : SpatialStripTube I (M := M) δ c.planes)

/-- Offset and original nonlinear section charts use exactly the same
geometry. In particular the common tube's ambient vertical derivative
is the inverse frame on all closed-strip vectors at their centre. -/
theorem exists_realTube_of_completed_spatial_geometry
    (hRegion : S.region = c.region) (hCore : S.core = c.core) (hMap : S.map = c.map)
    (hFrame : ∀ (d : StripW1p δ c.planes 4) (z : Point)
      (v : TangentSpace I (stripMap (c.map d) z)), S.frame d z v = c.frame d z v) :
    ∃ R : RealTube c, R.tube = S.tube ∧ R.radius = S.radius ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (i : M → V), ContMDiff I 𝓘(ℝ,V) ∞ i →
        ∀ z ∈ closedStrip, ∀ e : E,
          vertical (R.ambient i) z 0 e =
            mfderiv I 𝓘(ℝ,V) i (stripMap (c.map 0) z) ((c.frame 0 z).symm e) := by
  classical
  let R : RealTube c :=
    { val := fun b z ↦ if hz : z ∈ closedStrip then S.value b ⟨z,hz⟩ else 0
      val_add_smul := by
        intro b v t z
        by_cases hz : z ∈ closedStrip
        · simp only [hz, dite_true, map_add, map_smul, _root_.add_apply, _root_.smul_apply]
        · simp only [hz, dite_false, smul_zero, add_zero]
      tube := S.tube
      radius := S.radius
      radius_pos := S.radius_pos
      smooth := S.tube_smooth
      map_eq := by
        intro b hb z hz
        have hbS : b ∈ S.region := hRegion.symm ▸ hb
        simp only [hz, dite_true]
        exact ⟨S.value_ball hbS _, (congrArg (fun f ↦ stripMap f z)
          (congrFun hMap b)).symm.trans (S.stripMap_eq_tube hbS hz)⟩
      val_eq := by
        intro ξ v hξ hv z hz
        simp only [hz, dite_true]
        exact S.value_smooth ξ v hξ hv ⟨z,hz⟩
      core_smooth := fun b hb ↦ S.core_realized (hCore.symm ▸ hb) }
  refine ⟨R, rfl, rfl, ?_⟩
  intro V _ _ _ i hi z hz e
  have hs : ((S.frame 0 z).symm e : E) = ((c.frame 0 z).symm e : E) := by
    apply (S.frame 0 z).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hFrame, ContinuousLinearEquiv.apply_symm_apply]
  have hp : S.tube (z, 0) = stripMap (c.map 0) z :=
    (stripMap_zero_eq_tube S z).symm.trans (congrArg (fun f ↦ stripMap f z) (congrFun hMap 0))
  rw [R.vertical_ambient_apply i hi hz (show (0 : E) ∈ ball 0 R.radius from
    mem_ball_self S.radius_pos)]
  change mfderiv I 𝓘(ℝ,V) i (S.tube (z,0))
    (mfderiv 𝓘(ℝ,E) I (fun y ↦ S.tube (z,y)) 0 e) = _
  rw [← frame_zero_symm_apply S hz e]
  exact (RealTube.mfderiv_congr_point i hp _).trans
    (congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ,V) i (stripMap (c.map 0) z) w) hs)

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_realTube_of_completed_spatial_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.exists_realTube_of_completed_spatial_geometry
