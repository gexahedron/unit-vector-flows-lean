module

public import JainFirst.Floer.V4.PairExistence.ConfinedHamiltonianStrip
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.Floer.HamiltonianStationaryStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.ContinuousMap.Compact

/-! The actual Hamiltonian chord is isolated among same-chord native
strips in the compact-open topology. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} (P : StripData form) (hω : form.IsSymplectic)
  {i₀ : N₀ → M} {i₁ : N₁ → M}
  (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
    P hω.isNondegenerate i₀ i₁ (chordFlow P 0))
  (g : HamiltonianChord P (range i₀) (range i₁))

include hnd in
/-- An actual compactified map ball about the chord contains only the
stationary strip with those same two ends. -/
theorem exists_chordStationaryStrip_native_map_ball :
    ∃ ε > (0 : ℝ), ∀ u : Strip P g g,
      dist u.map (chordStationaryStrip P g).map < ε → u = chordStationaryStrip P g := by
  obtain ⟨ψ,Q,hp,hp₀,hTrans,hQ₀,hQ₁,hL₀,hL₁,hψ⟩ := exists_chordFlow_endDarbouxChart P hω hnd g
  let p := g.val chordStart
  let V := BoundaryCoordinates (Module.finrank ℝ F₀)
  have h0 : (0 : V) ∈ ψ.target := hp₀ ▸ ψ.map_source hp
  obtain ⟨r,hr,hrψ⟩ := Metric.isOpen_iff.1 ψ.open_target (0 : V) h0
  let K := closedBall (0 : V) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKψ : K ⊆ ψ.target := (closedBall_subset_ball (half_lt_self hr)).trans hrψ
  let W := ψ.source ∩ ψ ⁻¹' ball (0 : V) (r / 2)
  have hW : IsOpen W :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hpW : p ∈ W := ⟨hp, by rw [mem_preimage, hp₀]; exact mem_ball_self (half_pos hr)⟩
  obtain ⟨a,ha,hAW⟩ := Metric.isOpen_iff.1 hW p hpW
  let F (q : ChordInterval × M) : M := chordFlow P (q.1 : ℝ) 0 q.2
  have hF : Continuous F := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
  obtain ⟨ε,hε,hClose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hF) a ha
  have hCentre (t : ChordInterval) : F (t,g.val t) = p := by
    change chordFlow P (t : ℝ) 0 (g.val t) = g.val chordStart
    rw [← chord_eq_flow P hω.isNondegenerate g t, chordFlow_trans P hω.isNondegenerate, chordFlow_self]
  refine ⟨ε,hε,fun u hNear ↦ ?_⟩
  have hImage : MapsTo (stripMap (chordFlowStraightenedStrip hω u).map) closedStrip W := by
    intro z _
    let t := chordParameter z.2
    let q := (stripParameter z.1,t)
    have hq : dist (u.map q) (g.val t) < ε :=
      (ContinuousMap.dist_apply_le_dist (f := u.map) (g := (chordStationaryStrip P g).map) q).trans_lt hNear
    have hdist : dist (t,u.map q) (t,g.val t) < ε := by simpa only [dist_prod_same_left] using hq
    apply hAW
    change dist (F (t,u.map q)) p < a
    rw [← hCentre t]
    exact hClose hdist
  have hZero := chordFlowStrip_energy_eq_zero_of_compactDarboux_image P hω u ψ hTrans hQ₀ hQ₁ hL₀ hL₁ hψ
    hK hKψ (hImage.mono_right inter_subset_left)
    (fun _ hz ↦ ball_subset_closedBall (hImage hz).2)
  exact chordStationaryStrip_unique P g u
    ((SplitProduct.stationaryStrip_iff_not_nonstationary P u).2 (u.not_nonstationary_of_energy_eq_zero hZero))

open NativeInterface.V2 in
include hnd in
/-- The stationary strip is an open singleton in the full native strip space. -/
theorem isOpen_singleton_chordStationaryStrip :
    IsOpen ({chordStationaryStrip P g} : Set (Strip P g g)) := by
  obtain ⟨ε,hε,hNear⟩ := exists_chordStationaryStrip_native_map_ball P hω hnd g
  have hMap : Continuous (fun u : Strip P g g ↦ u.map) := continuous_induced_dom
  have hEq : (fun u : Strip P g g ↦ u.map) ⁻¹' ball (chordStationaryStrip P g).map ε =
      {chordStationaryStrip P g} := by
    ext u
    exact ⟨fun hu ↦ hNear u hu,fun hu ↦ (mem_singleton_iff.1 hu) ▸ mem_ball_self hε⟩
  rw [← hEq]
  exact isOpen_ball.preimage hMap

end JainFirst.Floer.V4
