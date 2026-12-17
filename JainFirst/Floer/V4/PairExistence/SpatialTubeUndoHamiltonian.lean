module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeFlowComparison
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The actual native spatial tube after reversing the Hamiltonian flow

The operation preserves the source carrier, radius and section coordinate
reader, and composes the target maps with the actual reversed time map.
Its fibre frame is the actual derivative frame of that composed tube.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripChartZerothOrder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable (T : SpatialStripTube I (M := M) δ P)
  (A : PairData (form := form)) (hform : form.IsNondegenerate)

private def reversedTube (p : Point × E) : M :=
  chordFlow A (chordParameter p.1.2 : ℝ) 0 (T.tube p)

private def reversedCompactTube (p : Square × E) : M :=
  chordFlow A (p.1.2 : ℝ) 0 (T.compactTube p)

include hform

private theorem reversedTube_smooth :
    ContMDiffOn 𝓘(ℝ, Point × E) I ∞ (T.reversedTube A) (closedStrip ×ˢ ball 0 T.radius) := by
  have hs : ContDiff ℝ ∞ (fun p : Point × E ↦ p.1.2) := by fun_prop
  have ht : ContMDiff 𝓘(ℝ, Point × E) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : Point × E ↦ (p.1.2, (0 : ℝ))) :=
    hs.contMDiff.prodMk contMDiff_const
  refine ((chordFlow_contMDiff A hform).comp_contMDiffOn
    (ht.contMDiffOn.prodMk T.tube_smooth)).congr ?_
  intro p hp
  change chordFlow A (chordParameter p.1.2 : ℝ) 0 (T.tube p) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)]
  rfl

private theorem reversedCompactTube_continuous :
    ContinuousOn (T.reversedCompactTube A) (univ ×ˢ ball 0 T.radius) := by
  have ht : Continuous (fun p : Square × E ↦ ((p.1.2 : ℝ), (0 : ℝ))) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const
  exact (chordFlow_contMDiff A hform).continuous.comp_continuousOn
    (ht.continuousOn.prodMk T.compactTube_continuous)

private def reversedFrame (z : Point) (x : E) (hx : x ∈ ball 0 T.radius) :
    TangentSpace I (T.reversedTube A (z, x)) ≃L[ℝ] E :=
  (chordFlowTangentTransport A hform (T.reversedTube A (z, x)) (chordParameter z.2 : ℝ)).trans
    (T.tube_frame z x hx)

private theorem reversedFrame_symm (z : Point) (x : E) (hx : x ∈ ball 0 T.radius) (v : E) :
    (T.reversedFrame A hform z x hx).symm v =
      mfderiv 𝓘(ℝ, E) I (fun q ↦ T.reversedTube A (z, q)) x v := by
  let t : ℝ := chordParameter z.2
  let u := fun q : E ↦ T.tube (z, q)
  let flow := chordFlow A t 0
  let y := flow (u x)
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform y t
  have hy : chordFlow A 0 t y = u x := by
    unfold y flow
    rw [chordFlow_trans A hform, chordFlow_self]
  have hD (q : E) : e.symm q = mfderiv I I flow (u x) q := by
    have he : e.symm q = mfderiv I I flow (chordFlow A 0 t y) q :=
      chordFlowTangentTransport_symm_apply A hform y t q
    exact he.trans (congrArg (fun p : M ↦ (mfderiv I I flow p q : E)) hy)
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  change e.symm (F.symm v) = mfderiv 𝓘(ℝ, E) I (flow ∘ u) x v
  by_cases hu : MDifferentiableAt 𝓘(ℝ, E) I u x
  · have hflow : ContMDiff I I ∞ flow :=
      (chordFlow_contMDiff A hform).comp ((contMDiff_const (c := (t, (0 : ℝ)))).prodMk contMDiff_id)
    have hF : F.symm v = mfderiv 𝓘(ℝ, E) I u x v := T.tube_frame_symm z x hx v
    rw [hD, hF]
    exact (mfderiv_comp_apply x (hflow.mdifferentiableAt (by simp)) hu v).symm
  · have hF := T.tube_frame_symm z x hx v
    change F.symm v = mfderiv 𝓘(ℝ, E) I u x v at hF
    rw [mfderiv_zero_of_not_mdifferentiableAt hu, zero_apply] at hF
    have hzero : v = 0 := F.symm.injective (hF.trans F.symm.map_zero.symm)
    rw [hzero, F.symm.map_zero, e.symm.map_zero, _root_.map_zero]

/-- Undo the Hamiltonian time map on the actual tube, without changing
any weighted values or moving-plane data in the native source. -/
def undoHamiltonian : SpatialStripTube I (M := M) δ P where
  value := T.value
  value_smooth := T.value_smooth
  radius := T.radius
  radius_pos := T.radius_pos
  tube := T.reversedTube A
  compactTube := T.reversedCompactTube A
  compactTube_continuous := T.reversedCompactTube_continuous A hform
  compactTube_pullback := fun w x ↦ by
    unfold reversedCompactTube reversedTube
    rw [T.compactTube_pullback]
  tube_smooth := T.reversedTube_smooth A hform
  tube_injective := fun w x hx y hy hxy ↦ by
    let t : ℝ := chordParameter w.2
    have he : chordFlow A t 0 (T.tube (w, x)) = chordFlow A t 0 (T.tube (w, y)) := hxy
    have h := congrArg (chordFlow A 0 t) he
    exact T.tube_injective w hx hy (by
      simpa only [chordFlow_trans A hform, chordFlow_self] using h)
  tube_frame := T.reversedFrame A hform
  tube_frame_symm := T.reversedFrame_symm A hform

/-- On the actual cylindrical strip the undone tube is just reversed flow. -/
theorem undoHamiltonian_tube {z : Point} (hz : z ∈ closedStrip) (x : E) :
    (T.undoHamiltonian A hform).tube (z, x) = chordFlow A z.2 0 (T.tube (z, x)) := by
  change chordFlow A (chordParameter z.2 : ℝ) 0 (T.tube (z, x)) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]

/-- The exact forward-flow identity holds on a genuine neighbourhood of
every point of the open strip, for every displacement. -/
theorem forward_undoHamiltonian_tube_eventually {z : Point} (hz : z ∈ openStrip) (x : E) :
    T.tube =ᶠ[𝓝 (z, x)] fun p ↦ chordFlow A 0 p.1.2 ((T.undoHamiltonian A hform).tube p) := by
  filter_upwards [(continuous_fst.continuousAt.tendsto (x := (z, x))).eventually
    (stripClosed_mem_nhds hz)] with p hp
  change T.tube p = chordFlow A 0 p.1.2 ((T.undoHamiltonian A hform).tube (p.1, p.2))
  rw [T.undoHamiltonian_tube A hform hp, chordFlow_trans A hform, chordFlow_self]

end JainFirst.NativeInterface.V2.SpatialStripTube
