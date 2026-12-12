module

public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
import all JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Pairwise.UpperHamiltonianData
import all JainFirst.Pairwise.UpperHamiltonianChord
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Transport the old signed rates to the *actual* outgoing end, with no change of weight.
The old equation is required only on the pulled-back collar, not on the compact middle. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Validation.OriginalCompactOutgoingUpper

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.V4.UpperTransport
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic)

local notation "nd" => hω.isNondegenerate
local notation "B" => upperFrameData A P hω

open JainFirst.Pairwise JainFirst.Unconditional.ContinuationEndJets

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

/-- In final frames the two solutions differ by the fixed time-one map. -/
theorem inverse_final_on_upper (t : ℝ) (x : M) :
    chordFlow A 1 0 (chordFlow B t 1 x) = chordFlow P t 1 (chordFlow A t 0 x) := by
  let y := chordFlow P t 0 (chordFlow A t 0 x)
  have he : chordFlow B 0 t y = x := by
    unfold y
    rw [upper_flow A P hω, chordFlow_trans P nd, chordFlow_self,
      chordFlow_trans A nd, chordFlow_self]
  calc
    _ = chordFlow A 1 0 (chordFlow B t 1 (chordFlow B 0 t y)) := by rw [he]
    _ = chordFlow P 0 1 y := by
      rw [chordFlow_trans B nd, upper_flow A P hω, chordFlow_trans A nd, chordFlow_self]
    _ = _ := chordFlow_trans P nd t 0 1 _

/-- All orders, both signs, at the preselected ordinary rate. The chart used
in the zero-H estimate is the *old* chart on the old fixed branes. -/
theorem upperFrameData_endJets_of_ordinary_witness
    {D : ContinuationData form}
    {lower upper : BraneData I M}
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ U : Set M} (hU : U = chordFlow A 0 1 '' L₁)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLowLag : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hUpLag : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (out : Bool) {s₀ : ℝ}
    (hExact : D.ExactOnStripData B (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, lowerTrack (stripParameter r) = L₀)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, upperTrack (stripParameter r) = U)
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (g : HamiltonianChord P L₀ L₁)
    (g' : HamiltonianChord B L₀ U)
    (hpath : ∀ t : ChordInterval, g'.val t = chordFlow A 0 t.val (g.val t))
    (hg_end : (if out then output else input) = g'.val)
    {p : (chordFinalLowerBrane P lower).carrier} {q : upper.carrier}
    (hp : (chordFinalLowerBrane P lower).embedding p = g.val chordFinish)
    (hq : upper.embedding q = g.val chordFinish)
    (W : ZeroHEndRateWitness (finrank ℝ (chordFinalLowerBrane P lower).modelSpace)
      (chordFinalFrameData P hω) (chordFinalLowerBrane P lower).embedding upper.embedding out p q) :
    ContinuationEndJetsAt u out g'.val W.rate := by
  let hnd := hω.isNondegenerate
  let A' := chordFinalFrameData P hω
  let L₀' := chordFinalLowerBrane P lower
  let w := backward A hnd u.map
  have hw_smooth : ContMDiffOn Iₚ I ∞ (stripMap w) JainFirst.Floer.closedStrip :=
    backward_smooth A hnd u.map u.smooth
  let vMap := chordToFinalMap P hnd w
  let v := stripMap vMap
  have hv_smooth : ContMDiffOn Iₚ I ∞ v JainFirst.Floer.closedStrip := chordToFinalMap_smooth P hnd w hw_smooth
  have hu_face (t : ChordInterval) :
      u.map (if out then chordStart else chordFinish, t) = g'.val t := by
    cases out
    · simpa only [Bool.false_eq_true, ite_false, ← hg_end] using u.atInput t
    · simpa only [ite_true, ← hg_end] using u.atOutput t
  have hw_face (t : ChordInterval) :
      w (if out then chordStart else chordFinish, t) = g.val t := by
    unfold w
    rw [backward_apply, hu_face t, hpath t]
    exact (chordFlow_trans A hnd 0 t.val 0 _).trans (chordFlow_self A 0 _)
  have hv_face (t : ChordInterval) :
      vMap (if out then chordStart else chordFinish, t) = L₀'.embedding p := by
    rw [chordToFinalMap_apply, hw_face t, ← chord_eq_flow_from_final P hnd g t,
      chordFlow_trans P hnd, chordFlow_self, hp]
  have hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (L₀'.embedding p)) :=
    tendsto_stripMap_of_constant_endFace vMap out hv_face
  have hlo (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 0) ∈ range L₀'.embedding := by
    change v (s, 0) ∈ L₀'.support
    rw [chordFinalLowerBrane_support, hL₀]
    change chordFlow P (chordParameter 0).val 1 (w (stripParameter s, chordParameter 0)) ∈
      chordFlow P 0 1 '' L₀
    have h0 : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter, projIcc]
    rw [h0]
    refine ⟨w (stripParameter s, chordStart), ?_, rfl⟩
    change chordFlow A 0 0 (u.map (stripParameter s, chordStart)) ∈ L₀
    rw [chordFlow_self]
    exact hLowCollar s hs ▸ u.atLower (stripParameter s)
  have hup (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 1) ∈ range upper.embedding := by
    change v (s, 1) ∈ upper.support
    rw [hL₁]
    have h1 : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter, projIcc]
    change chordFlow P (chordParameter 1).val 1 (w (stripParameter s, chordParameter 1)) ∈ L₁
    rw [h1, show (chordFinish : ℝ) = 1 from rfl, chordFlow_self]
    have hmem : u.map (stripParameter s, chordFinish) ∈ U :=
      hUpCollar s hs ▸ u.atUpper (stripParameter s)
    rw [hU] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    change chordFlow A 1 0 (u.map (stripParameter s, chordFinish)) ∈ L₁
    rw [← he, chordFlow_trans A hnd, chordFlow_self]
    exact hy
  have hdt_eq (z : Point) (hz : z.1 ∈ cobordismFixedBoundary_endRay out s₀) :
      stripTimeDerivative B u.map z = continuationTimeDerivative D u.map z := by
    unfold stripTimeDerivative continuationTimeDerivative
    have hH : (fun y ↦ (B).hamiltonian (z.2, y)) = (fun y ↦ D.hamiltonian (z, y)) :=
      funext fun y ↦ (hExact.hamiltonian z.1 hz z.2 y).symm
    rw [hH]
  have hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A'.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0 := by
    intro z hz
    have hu_res : chordFrameResidual B u.map z = 0 := by
      unfold chordFrameResidual
      rw [hdt_eq z hz.1, ← hExact.complexStructure z.1 hz.1 z.2 (stripMap u.map z)]
      exact u.equation z hz.2
    have hw_res : chordFrameResidual P w z = 0 := by
      apply (forward_equation A P hω w hw_smooth (z := z) hz.2).mp
      simpa only [w, forward_backward] using hu_res
    have hv_res := (chordFromFinalMap_residual_eq_zero_iff P hω vMap hv_smooth (z := z) hz.2).mp
      (by simpa only [vMap, chordFromFinalMap_toFinal] using hw_res)
    unfold chordFrameResidual at hv_res
    rwa [chordFinalFrameData_timeDerivative] at hv_res
  have heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width) := by
    have hmeas_ray : MeasurableSet (cobordismFixedBoundary_endRay out s₀) := by
      cases out
      · exact measurableSet_Ici
      · exact measurableSet_Iic
    have hμ : (volume : Measure Point).restrict (cobordismFixedBoundary_endRay out s₀ ×ˢ Width) =
        volume.restrict (cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioo_eq_restrict_Icc]
    rw [IntegrableOn, hμ]
    have hsub : cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1 ⊆ openStrip := fun _ hz ↦ hz.2
    refine (u.finiteEnergy.mono_set hsub).congr ?_
    filter_upwards [ae_restrict_mem (hmeas_ray.prod measurableSet_Ioo)] with z hz
    have hS_nhds : S ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2)
        (fun _ hw ↦ ⟨mem_univ _, Ioo_subset_Icc_self hw⟩)
    have h1 := chordFromFinalMap_density P hω vMap hv_smooth hz.2
    rw [chordFromFinalMap_toFinal] at h1
    have hP : stripDensity B u.map z = stripDensity P w z := by
      simpa only [w, forward_backward] using (forward_density A P hω w hw_smooth (z := z) hz.2)
    have h2 : stripDensity B u.map z = continuationDensity D u.map z := by
      unfold stripDensity continuationDensity
      rw [hdt_eq z hz.1]
    have h3 : stripDensity A' vMap z = stripSymplecticAreaDensity form v z := by
      unfold stripDensity
      rw [chordFinalFrameData_timeDerivative, stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hS_nhds]
      exact form.eval₂_apply _ _ _
    exact (h2.symm.trans (hP.trans h1)).trans h3
  have hChart := fun k ↦ exists_zeroHTail_allOrders_of_witness hω A' (fun _ _ ↦ rfl)
    (chordFlowForward_lagrangianEmbedding P hω hLowLag) hUpLag out (hp.trans hq.symm) W
    hv_smooth hlim hlo hup hcr heInt k
  let Ψ : M ≃ₘ⟮I, I⟯ M := timeDependentFlowDiffeomorph
    (chordVectorField_complete A hnd) (by simp) (chordVectorField_smooth A hnd) 1 0
  let ψB := Ψ.toPartialDiffeomorph.trans W.ψ
  have hback : chordFlow A 1 0 (g'.val chordFinish) = L₀'.embedding p := by
    rw [hpath]
    change chordFlow A 1 0 (chordFlow A 0 1 (g.val chordFinish)) = _
    rw [chordFlow_trans A hnd, chordFlow_self, hp]
  have hψ : g'.val chordFinish ∈ ψB.source := by
    refine ⟨mem_univ _, ?_⟩
    change chordFlow A 1 0 (g'.val chordFinish) ∈ W.ψ.source
    rw [hback]
    exact W.hx
  have hψ0 : ψB (g'.val chordFinish) = 0 := by
    change W.ψ (chordFlow A 1 0 (g'.val chordFinish)) = 0
    rw [hback]
    exact W.hcenter
  have hfun : ψB ∘ stripMap (chordToFinalMap B hnd u.map) = W.ψ ∘ v := by
    funext z
    exact congrArg W.ψ (inverse_final_on_upper A P hω (chordParameter z.2).val (stripMap u.map z))
  have hChart' : ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψB ∘ stripMap (chordToFinalMap B hnd u.map)) S (s, t)‖ ≤
        C * Real.exp (-W.rate * |s|) := by
    rw [hfun]
    exact hChart
  refine ⟨?_, ?_⟩
  · intro V _ _ _ ι hι k
    obtain ⟨C, R, hC, hR, hbound⟩ := exists_finalFrameFlow_transportJets B hω
      (g := g') u.map u.smooth out (ψ := ψB)
      hu_face hψ hψ0 W.rate_pos hChart' isOpen_univ hι.contMDiffOn
      isCompact_Icc Subset.rfl (fun _ _ ↦ mem_univ _) k
    exact ⟨C, R, hC, hR, fun s t ht hs ↦ (hbound s t ht hs).2⟩
  · intro x₀ K hK hKT hgK k
    exact exists_finalFrameFlow_transportJets B hω
      (g := g') u.map u.smooth out (ψ := ψB)
      hu_face hψ hψ0 W.rate_pos hChart'
      (isOpen_extChartAt_source x₀) ((extChartAt_source I x₀).symm ▸ contMDiffOn_extChartAt (I := I) (x := x₀))
      hK hKT hgK k

/-- info: 'JainFirst.Validation.OriginalCompactOutgoingUpper.inverse_final_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_final_on_upper

/-- info: 'JainFirst.Validation.OriginalCompactOutgoingUpper.upperFrameData_endJets_of_ordinary_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperFrameData_endJets_of_ordinary_witness

end JainFirst.Validation.OriginalCompactOutgoingUpper
