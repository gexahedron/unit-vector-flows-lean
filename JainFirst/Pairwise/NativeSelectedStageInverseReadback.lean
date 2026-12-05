module

public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous native map readback for the literal retained mixed-stage tube. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Fields" => C(Square,Fibre)
local notation "Values" => (Point →ᵇ Fibre)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D

local instance inverseReadbackExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The finite inverse reads every nearby true compactified map in the
original tube, continuously in its compact-open topology. -/
private theorem exists_compactReadback {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ (O : Set Maps) (read : Maps → Fields),
      IsOpen O ∧ u.map ∈ O ∧ ContinuousOn read O ∧ read u.map = 0 ∧
      ∀ f ∈ O, ∀ q : Square,
        read f q ∈ ball (0 : Fibre) C.tube.radius ∧ C.tube.compactTube (q,read f q) = f q := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let a := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  obtain ⟨ρ,U,Q,hρ,_,hFeat,hQ,hQ₀,hTube⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame (half_pos C.tube.radius_pos)
  let c : C(Pt,Ambient) := ⟨ι,(sphereProductInclusion_contMDiff D).continuous⟩
  let O : Set Maps := c.comp ⁻¹' ball (c.comp u.map) ρ
  have hO : IsOpen O := isOpen_ball.preimage (ContinuousMap.continuous_postcomp c)
  have h0 : u.map ∈ O := mem_ball_self hρ
  let H (p : Maps × Square) : Features × Ambient := (a p.2,ι (p.1 p.2) - ι (u.map p.2))
  have hH : Continuous H := (a.continuous.comp continuous_snd).prodMk
    (((sphereProductInclusion_contMDiff D).continuous.comp continuous_eval).sub
      (((sphereProductInclusion_contMDiff D).continuous.comp u.map.continuous).comp continuous_snd))
  have hNear (f : Maps) (hf : f ∈ O) (q : Square) : ‖ι (f q) - ι (u.map q)‖ < ρ := by
    have hh := (ContinuousMap.dist_apply_le_dist (f := c.comp f) (g := c.comp u.map) q).trans_lt
      (mem_ball.mp hf)
    change dist (ι (f q)) (ι (u.map q)) < ρ at hh
    simpa only [dist_eq_norm] using hh
  have hMaps : MapsTo H (O ×ˢ (univ : Set Square)) (U ×ˢ ball (0 : Ambient) ρ) :=
    fun p hp ↦ ⟨hFeat (mem_range_self p.2),mem_ball_zero_iff.mpr (hNear p.1 hp.1 p.2)⟩
  classical
  let read (f : Maps) : Fields := if hf : f ∈ O then
    ⟨fun q ↦ Q (H (f,q)),hQ.continuousOn.comp_continuous
      (hH.comp (continuous_const.prodMk continuous_id)) (fun q ↦ hMaps ⟨hf,mem_univ q⟩)⟩ else 0
  have hRead (f : Maps) (hf : f ∈ O) (q : Square) :
      read f q = Q (a q,ι (f q) - ι (u.map q)) := by
    simp only [read,dite_eq_left hf,H]
    rfl
  have hReadCont : ContinuousOn read O := ContinuousMap.continuousOn_of_continuousOn_uncurry read
    ((hQ.continuousOn.comp hH.continuousOn hMaps).congr (fun p hp ↦ hRead p.1 hp.1 p.2))
  refine ⟨O,read,hO,h0,hReadCont,?_,?_⟩
  · apply ContinuousMap.ext
    intro q
    change read u.map q = (0 : Fibre)
    rw [hRead u.map h0,sub_self,hQ₀]
  · intro f hf q
    rw [hRead f hf q]
    have h := hTube q (f q) (hNear f hf q)
    exact ⟨ball_subset_ball (half_le_self C.tube.radius_pos.le) h.1,
      by rw [C.compactTube_eq]; exact h.2⟩

/-- Native compactified maps near the centre have a continuous bounded
coordinate reader. On every state of the unchanged region representing
such a map, it is exactly the retained full-value reader. -/
theorem exists_continuousBoundedReadback {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ (O : Set Maps) (R : Maps → Values),
      IsOpen O ∧ u.map ∈ O ∧ ContinuousOn R O ∧ R u.map = 0 ∧
      ∀ b : StripW1p δ C.planes 4, b ∈ C.chart.region → C.chart.map b ∈ O →
        R (C.chart.map b) = C.tube.fullBoundedValue b := by
  obtain ⟨O,read,hO,h0,hReadCont,hReadZero,hRead⟩ := exists_compactReadback G φ C
  let η : C(Point,Square) := ⟨fun z ↦ (stripParameter z.1,chordParameter z.2),
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let R (f : Maps) : Values := (BoundedContinuousFunction.mkOfCompact (read f)).compContinuous η
  have hR : ContinuousOn R O := ((BoundedContinuousFunction.continuous_compContinuous η).comp
    (ContinuousMap.isometryEquivBoundedOfCompact Square Fibre).continuous).comp_continuousOn hReadCont
  refine ⟨O,R,hO,h0,hR,?_,?_⟩
  · apply BoundedContinuousFunction.ext
    intro z
    change read u.map (η z) = 0
    rw [hReadZero]
    rfl
  · intro b hb hm
    apply BoundedContinuousFunction.ext
    intro z
    let q := η z
    let x := read (C.chart.map b) q
    have hx : x ∈ ball (0 : Fibre) C.tube.radius := (hRead _ hm q).1
    have hy : C.tube.fullBoundedValue b z ∈ ball (0 : Fibre) C.tube.radius := by
      rw [C.tube.fullBoundedValue_apply]
      exact C.tube.value_ball hb _
    have hxTube : C.tube.tube (z,x) = C.chart.map b q := by
      rw [← C.tube.compactTube_pullback]
      exact (hRead _ hm q).2
    have hyTube : C.tube.tube (z,C.tube.fullBoundedValue b z) = C.chart.map b q := by
      rw [← C.tube.compactTube_pullback,C.tube.fullBoundedValue_apply,
        ← C.tube.compactValues_pullback b hb z]
      rfl
    exact C.tube.tube_injective z hx hy (hxTube.trans hyTube.symm)

end JainFirst.Pairwise.NativeSelectedStageInverse
