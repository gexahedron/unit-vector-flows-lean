module
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-! The existing zero-H tail engine on one exact autonomous continuation
collar. This thin consumer preserves the actual native strip, the original
two seam labels, and the rate of the already chosen end witness. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "EndFilter" out => ite (out = true) (atBot : Filter ℝ) atTop


variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- General zero-Hamiltonian continuation end-jet theorem (works on BOTH compact manifolds and
noncompact manifolds like `CobordismFixedBoundaryAmbient`). -/
theorem actualZeroHContinuation_endJets_of_witness
    (hω : form.IsSymplectic) {D : ContinuationData form} {A : StripData form}
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {lower upper : BraneData I M}
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ : Set M}
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLowLag : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hUpLag : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (out : Bool) {s₀ : ℝ}
    (hExact : D.ExactOnStripData A (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, lowerTrack (stripParameter r) = L₀)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, upperTrack (stripParameter r) = L₁)
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (g : HamiltonianChord A L₀ L₁)
    (hg_end : (if out then output else input) = g.val)
    {p : lower.carrier} {q : upper.carrier}
    (hp : lower.embedding p = g.val chordStart)
    (hq : upper.embedding q = g.val chordStart)
    (W : ZeroHEndRateWitness (Module.finrank ℝ lower.modelSpace)
      A lower.embedding upper.embedding out p q) :
    ContinuationEndJetsAt u out g.val W.rate := by
  let v := stripMap u.map
  have hconst (t : ChordInterval) : g.val t = g.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g t
  have hu_face (t : ChordInterval) :
      u.map (if out then chordStart else chordFinish, t) = lower.embedding p := by
    rw [hp]
    cases out
    · change u.map (chordFinish, t) = g.val chordStart
      rw [u.atInput t]
      have h' : input = g.val := hg_end
      rw [h', hconst t]
    · change u.map (chordStart, t) = g.val chordStart
      rw [u.atOutput t]
      have h' : output = g.val := hg_end
      rw [h', hconst t]
  have hlim : Tendsto v ((EndFilter out) ×ˢ 𝓟 Width) (𝓝 (lower.embedding p)) :=
    tendsto_stripMap_of_constant_endFace u.map out hu_face
  have hlo (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 0) ∈ range lower.embedding := by
    change v (s, 0) ∈ lower.support
    rw [hL₀]
    have h0 : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter, projIcc]
    change u.map (stripParameter s, chordParameter 0) ∈ L₀
    rw [h0]
    exact hLowCollar s hs ▸ u.atLower (stripParameter s)
  have hup (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 1) ∈ range upper.embedding := by
    change v (s, 1) ∈ upper.support
    rw [hL₁]
    have h1 : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter, projIcc]
    change u.map (stripParameter s, chordParameter 1) ∈ L₁
    rw [h1]
    exact hUpCollar s hs ▸ u.atUpper (stripParameter s)
  have hdt_zero (z : Point) (hz : z.1 ∈ cobordismFixedBoundary_endRay out s₀) :
      continuationTimeDerivative D u.map z = mfderiv Iₚ I v z dt := by
    unfold continuationTimeDerivative
    have hH : (fun y ↦ D.hamiltonian (z, y)) = fun _ ↦ 0 :=
      funext fun y ↦ (hExact.hamiltonian z.1 hz z.2 y).trans (hZero z.2 y)
    rw [hH, SmoothTwoForm.hamiltonianVectorField_const]
    exact sub_zero _
  have hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0 := by
    intro z hz
    have he := u.equation z hz.2
    rw [hdt_zero z hz.1, hExact.complexStructure z.1 hz.1 z.2 (v z)] at he
    exact he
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
    unfold continuationDensity
    rw [hdt_zero z hz.1, stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hS_nhds]
    exact form.eval₂_apply _ _ _
  constructor
  · intro V _ _ _ ι hι k
    obtain ⟨B, hB, hev⟩ := exists_zeroHTail_readoutJets_of_witness hω A hZero hLowLag hUpLag out
      (hp.trans hq.symm) W u.smooth hlim hlo hup hcr heInt ι hι k
    obtain ⟨R, hR, hray⟩ := fixedBoundaryWindow_tail_eventually_exists out hev
    refine ⟨B, R, hB, hR, fun s t ht hs ↦ ?_⟩
    have hfun : (fun z : Point ↦ ι (v z) - ι (g.val (chordParameter z.2))) =
        (fun z : Point ↦ ι (v z) - ι (lower.embedding p)) := by
      funext z
      rw [hconst (chordParameter z.2), hp]
    rw [hfun]
    exact hray s (by cases out <;> exact hs) t ht
  · intro x₀ K _ hKT hgK k
    by_cases hKne : K.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hKne
      have hx₀ : lower.embedding p ∈ (extChartAt I x₀).source := by
        have h := hgK t₀ ht₀
        rwa [hconst (chordParameter t₀), ← hp] at h
      obtain ⟨C, R, hC, hR, hbound⟩ := exists_zeroHTail_extChartJets_of_witness hω A hZero
        hLowLag hUpLag out (hp.trans hq.symm) W u.smooth hlim hlo hup hcr heInt x₀ hx₀ k
      refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
      have hfun : (fun z : Point ↦ extChartAt I x₀ (v z) - extChartAt I x₀ (g.val (chordParameter z.2))) =
          (fun z : Point ↦ extChartAt I x₀ (v z) - extChartAt I x₀ (lower.embedding p)) := by
        funext z
        rw [hconst (chordParameter z.2), hp]
      rw [hfun]
      exact hbound s t (hKT ht) hs
    · refine ⟨0, 0, le_rfl, le_rfl, fun s t ht _ ↦ (hKne ⟨t, ht⟩).elim⟩

/-- info: 'JainFirst.Unconditional.ContinuationEndJets.actualZeroHContinuation_endJets_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualZeroHContinuation_endJets_of_witness

end JainFirst.Unconditional.ContinuationEndJets
