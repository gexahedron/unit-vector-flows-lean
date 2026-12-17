module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates

/-!
# Bounded first jets of zero-Hamiltonian continuation strips, weight-free (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

`exists_continuation_fderiv_bound_zeroH`: a continuation strip whose datum is EXACTLY a
zero-Hamiltonian strip datum on both collars, with Lagrangian boundary branes that are transverse at
every intersection point, has bounded ambient first jet on the closed strip, for every smooth map `ι`
into a finite-dimensional space. No compactness of the target and NO weight is used: the published
zero-Hamiltonian end-jet theorem `exists_zeroHContinuation_endJets_of_witness` (both ends) is fed with
the rate witnesses `exists_zeroHEndRateWitness` from transversality, and the resulting full end jets at
weight `0` give the bound (`global_firstJet_bound_of_continuationStripFullEndJets`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {form : SmoothTwoForm I M}

/-- **Bounded ambient first jet of a zero-Hamiltonian continuation strip, without weight.** -/
theorem exists_continuation_fderiv_bound_zeroH (hω : form.IsSymplectic)
    {Dk : ContinuationData form} {A : StripData form} (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {lowN lowP up : BraneData I M}
    [lowN.model.Boundaryless] [lowP.model.Boundaryless] [up.model.Boundaryless]
    [IsManifold lowN.model ∞ lowN.carrier] [IsManifold lowP.model ∞ lowP.carrier]
    [IsManifold up.model ∞ up.carrier]
    (hLagN : hω.isNondegenerate.IsLagrangianEmbedding lowN.model lowN.embedding)
    (hLagP : hω.isNondegenerate.IsLagrangianEmbedding lowP.model lowP.embedding)
    (hLagU : hω.isNondegenerate.IsLagrangianEmbedding up.model up.embedding)
    (htransN : ∀ p q, lowN.embedding p = up.embedding q →
      IsCompl (LinearMap.range (mfderiv lowN.model I lowN.embedding p).toLinearMap)
        (LinearMap.range (mfderiv up.model I up.embedding q).toLinearMap))
    (htransP : ∀ p q, lowP.embedding p = up.embedding q →
      IsCompl (LinearMap.range (mfderiv lowP.model I lowP.embedding p).toLinearMap)
        (LinearMap.range (mfderiv up.model I up.embedding q).toLinearMap))
    {L₀n L₀p L₁ : Set M} (hLn : lowN.support = L₀n) (hLp : lowP.support = L₀p)
    (hLu : up.support = L₁)
    {lowerTrack upperTrack : ChordInterval → Set M}
    (hExN : Dk.ExactOnStripData A (cobordismFixedBoundary_endRay true 0))
    (hExP : Dk.ExactOnStripData A (cobordismFixedBoundary_endRay false 1))
    (hLowN : ∀ r ∈ cobordismFixedBoundary_endRay true 0, lowerTrack (stripParameter r) = L₀n)
    (hUpN : ∀ r ∈ cobordismFixedBoundary_endRay true 0, upperTrack (stripParameter r) = L₁)
    (hLowP : ∀ r ∈ cobordismFixedBoundary_endRay false 1, lowerTrack (stripParameter r) = L₀p)
    (hUpP : ∀ r ∈ cobordismFixedBoundary_endRay false 1, upperTrack (stripParameter r) = L₁)
    {input output : C(ChordInterval, M)} (w : ContinuationStrip Dk lowerTrack upperTrack input output)
    (gin : HamiltonianChord A L₀p L₁) (hgin : input = gin.val)
    (gout : HamiltonianChord A L₀n L₁) (hgout : output = gout.val)
    (ι : M → Y) (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) :
    ∃ B : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ ι (stripMap w.map z)) S₀ z‖ ≤ B := by
  subst hLn hLp hLu
  -- the witness at the negative end
  have hcn := JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero gout chordFinish
  obtain ⟨pn, hpn⟩ := gout.property.1
  obtain ⟨qn, hqn⟩ : gout.val chordStart ∈ up.support := hcn ▸ gout.property.2.1
  obtain ⟨Wn⟩ := exists_zeroHEndRateWitness hω A hLagN hLagU true (hpn.trans hqn.symm)
    (htransN pn qn (hpn.trans hqn.symm))
  have jn : ContinuationEndJetsAt w true gout.val Wn.rate :=
    exists_zeroHContinuation_endJets_of_witness hω hZero rfl rfl hLagN hLagU true (s₀ := 0) hExN
      hLowN hUpN w gout (by simpa using hgout) hpn hqn Wn
  -- the witness at the positive end
  have hcp := JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero gin chordFinish
  obtain ⟨pp, hpp⟩ := gin.property.1
  obtain ⟨qp, hqp⟩ : gin.val chordStart ∈ up.support := hcp ▸ gin.property.2.1
  obtain ⟨Wp⟩ := exists_zeroHEndRateWitness hω A hLagP hLagU false (hpp.trans hqp.symm)
    (htransP pp qp (hpp.trans hqp.symm))
  have jp : ContinuationEndJetsAt w false gin.val Wp.rate :=
    exists_zeroHContinuation_endJets_of_witness hω hZero rfl rfl hLagP hLagU false (s₀ := 1) hExP
      hLowP hUpP w gin (by simpa using hgin) hpp hqp Wp
  subst hgin hgout
  have hFull : ContinuationStripFullEndJets w 0 :=
    ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, Wp.rate_pos, Wn.rate_pos, jp, jn,
      continuationGlobalClosedStripJets_of_twoEnds w gin.property.2.2.1 gout.property.2.2.1
        Wp.rate_pos Wn.rate_pos jp jn⟩
  obtain ⟨B, -, hB⟩ := global_firstJet_bound_of_continuationStripFullEndJets hFull ι hι
  exact ⟨B, hB⟩

end JainFirst.Unconditional.ContinuationBreakingFrames
