module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Branes
public import JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation
public import JainFirst.Unconditional.ContinuationBreakingFrames.EndJets
public import JainFirst.Unconditional.ContinuationChordEnds.Families
public import JainFirst.Unconditional.ContinuationChordEnds.Reading
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
public import JainFirst.Floer.StripParameterTopology

/-!
# The retained frames of a compact continuation family from nondegenerate ends (roadmap R4c)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`,
agent `cbf-c`).

The brane form of the R3 theorems (`nonempty_negative/positiveCompactFrames_branes`, Branes.lean)
still takes, per breaking, a rotation flow of the chord-flow coordinates and bounded ambient first
jets of the `K`-strip `w` and of the endpoint strip `u`. This file discharges the jet hypotheses for
every member of a compact continuation family from published facts only:

* `exists_endChords_of_levels`: the two asymptotic ends of EVERY `K`-strip are complete chords of
  the two end data, read from the published completion of limit levels (`LimitLevelsComplete`,
  action `continuation-maps--central-level-chord-ends`, applied to the strip map of `w`);
* `exists_finalFrameWitness`: at every chord of an end datum whose brane pair is nondegenerate for the
  actual Hamiltonian flow, an end-rate witness of the final-time frame
  (`exists_zeroHEndRateWitness` + `nondegeneratePair_chordFinalFrame`);
* `exists_firstJet_bound_of_nondegenerate`: a bounded ambient first jet of a continuation strip on the
  whole closed strip, from the published master end-jet theorem at both ends; the two ends may carry
  different brane presentations of the same boundary sets;
* `nondegeneratePair_chordFlow_of_zero`: for a zero Hamiltonian the identity-flow nondegeneracy is the
  actual-flow nondegeneracy;
* `NondegenerateEnd`: one end datum with two Lagrangian branes of the given supports whose pair is
  nondegenerate for the actual Hamiltonian flow;
* `compactFamilyBreakingFrames`: `CompactBreakingFramesOf` (the structured admissible families of the
  compact class, hence `BreakingFramesOf`) for one member of a `CompactContinuationFamily`, every
  negative and positive breaking, from two nondegenerate ends, a pair of frame branes, the limit
  level completion of the member and rotation flows of the coordinates at every chord.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip
local notation "Λ" => HilbertParameters

/-! ## The ends of a `K`-strip are chords -/

section Chords

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- **The two ends of a `K`-strip are complete chords.** If every limit level of `K` with the tracks
`lower`, `upper` completes at complete chords of `ANeg`, `APos` (the published
`LimitLevelsComplete`), then the output of every `K`-strip is a chord of `ANeg` and its input a
chord of `APos` (the strip map of `w` is such a limit level; the limits are its end values). -/
theorem exists_endChords_of_levels [CompactSpace M] {K : ContinuationData form}
    {lower upper : ChordInterval → Set M} {ANeg APos : StripData form} {L0N L1N L0P L1P : Set M}
    (hL : ContinuationChordEnds.LimitLevelsComplete K lower upper ANeg APos L0N L1N L0P L1P)
    {input output : C(ChordInterval, M)} (w : ContinuationStrip K lower upper input output) :
    ∃ (xNeg : HamiltonianChord ANeg L0N L1N) (xPos : HamiltonianChord APos L0P L1P),
      output = xNeg.val ∧ input = xPos.val := by
  have h0 : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter, projIcc]
  have h1 : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter, projIcc]
  have hden : ContinuationChordEnds.continuationRawDensity K (stripMap w.map) =
      continuationDensity K w.map :=
    funext fun z ↦
      (ContinuationChordEnds.continuationDensity_eq_continuationRawDensity K w.map z).symm
  obtain ⟨xNeg, xPos, -, hNeg, hPos, -⟩ := hL (stripMap w.map) w.smooth
    (fun z hz ↦ (ContinuationChordEnds.continuationEquationAt_iff K _ z).2 (w.equation z hz))
    (fun z _ hz ↦ by
      change w.map (stripParameter z.1, chordParameter z.2) ∈ lower (stripParameter z.1)
      rw [hz, h0]
      exact w.atLower _)
    (fun z _ hz ↦ by
      change w.map (stripParameter z.1, chordParameter z.2) ∈ upper (stripParameter z.1)
      rw [hz, h1]
      exact w.atUpper _)
    isClosed_closure.isCompact
    (by rw [hden]; exact w.finiteEnergy)
  refine ⟨xNeg, xPos, ?_, ?_⟩
  · ext c
    have hc : (c : ℝ) ∈ Icc (0 : ℝ) 1 := c.2
    have hl : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atBot
        (𝓝 (xNeg.val (chordParameter (c : ℝ)))) := hNeg.tendsto_at hc
    have hw : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atBot
        (𝓝 (w.map (chordStart, chordParameter (c : ℝ)))) :=
      (w.map.continuous.tendsto _).comp
        (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique hw hl
    have hcp : chordParameter (c : ℝ) = c := projIcc_val zero_le_one c
    rw [hcp, w.atOutput] at he
    exact he
  · ext c
    have hc : (c : ℝ) ∈ Icc (0 : ℝ) 1 := c.2
    have hl : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atTop
        (𝓝 (xPos.val (chordParameter (c : ℝ)))) := hPos.tendsto_at hc
    have hw : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atTop
        (𝓝 (w.map (chordFinish, chordParameter (c : ℝ)))) :=
      (w.map.continuous.tendsto _).comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique hw hl
    have hcp : chordParameter (c : ℝ) = c := projIcc_val zero_le_one c
    rw [hcp, w.atInput] at he
    exact he

end Chords

/-! ## End-rate witnesses and first jets from nondegenerate ends -/

section Jets

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M}

/-- **Zero Hamiltonian: identity-flow nondegeneracy is actual-flow nondegeneracy.** -/
theorem nondegeneratePair_chordFlow_of_zero (hω : form.IsSymplectic) (P : StripData form)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {lower upper : BraneData I M}
    (h : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model) P hω.isNondegenerate
      lower.embedding upper.embedding (fun _ x ↦ x)) :
    NondegeneratePair (I₀ := lower.model) (I₁ := upper.model) P hω.isNondegenerate
      lower.embedding upper.embedding (chordFlow P 0) := by
  have hF := hamiltonianFlow_chordFlow P hω.isNondegenerate
  have h1 : chordFlow P 0 1 = (fun _ x ↦ x : ℝ → M → M) 1 :=
    funext fun x ↦ hF.eq_id_of_zero P hH ⟨zero_le_one, le_rfl⟩ x
  refine ⟨h.1, h.2.1, hF, fun a b hab ↦ ?_⟩
  rw [h1] at hab ⊢
  exact h.2.2.2 a b hab

/-- **An end-rate witness at every chord of a nondegenerate end.** If the brane pair of `P` is
nondegenerate for the actual Hamiltonian flow, every chord `g` of `P` between the supports has, at
its final point, a pre-chosen `ZeroHEndRateWitness` of the final-time frame, at either end
direction. -/
theorem exists_finalFrameWitness (hω : form.IsSymplectic) (P : StripData form)
    (lower upper : BraneData I M) [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ : Set M} (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model) P hω.isNondegenerate
      lower.embedding upper.embedding (chordFlow P 0))
    (g : HamiltonianChord P L₀ L₁) (out : Bool) :
    ∃ (p : (chordFinalLowerBrane P lower).carrier) (q : upper.carrier)
      (_ : (chordFinalLowerBrane P lower).embedding p = g.val chordFinish)
      (_ : upper.embedding q = g.val chordFinish),
      Nonempty (ZeroHEndRateWitness (finrank ℝ (chordFinalLowerBrane P lower).modelSpace)
        (chordFinalFrameData P hω) (chordFinalLowerBrane P lower).embedding upper.embedding out
        p q) := by
  have : (chordFinalLowerBrane P lower).model.Boundaryless :=
    inferInstanceAs lower.model.Boundaryless
  have : IsManifold (chordFinalLowerBrane P lower).model ∞ (chordFinalLowerBrane P lower).carrier :=
    inferInstanceAs (IsManifold lower.model ∞ lower.carrier)
  have hnd' := nondegeneratePair_chordFinalFrame P hω lower upper hnd
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range lower.embedding := by
    change g.val chordStart ∈ lower.support
    rw [hL₀]
    exact g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range upper.embedding := by
    change g.val chordFinish ∈ upper.support
    rw [hL₁]
    exact g.property.2.1
  have hp : (chordFinalLowerBrane P lower).embedding a = g.val chordFinish := by
    change chordFlow P 0 1 (lower.embedding a) = g.val chordFinish
    rw [ha]
    exact chord_eq_flow P hω.isNondegenerate g chordFinish
  have hab : (chordFinalLowerBrane P lower).embedding a = upper.embedding b := hp.trans hb.symm
  obtain ⟨W⟩ := exists_zeroHEndRateWitness hω (chordFinalFrameData P hω) hnd'.1 hnd'.2.1 out hab
    (transverse_of_nondegeneratePair_zero hnd' a b hab)
  exact ⟨a, b, hp, hb, ⟨W⟩⟩

/-- **Bounded ambient first jet from two nondegenerate ends.** A continuation strip whose datum is
exact on both end rays (`Pout` at the output end, `Pin` at the input end) and whose two ends are
chords has bounded ambient first jet on the whole closed strip, for every smooth finite-dimensional
readout, as soon as each end datum carries a brane pair (with the boundary sets as supports) that is
nondegenerate for its actual Hamiltonian flow. The two ends may use different brane presentations. -/
theorem exists_firstJet_bound_of_nondegenerate (hω : form.IsSymplectic)
    {D : ContinuationData form} {Pout Pin : StripData form}
    {lowO upO lowI upI : BraneData I M}
    [lowO.model.Boundaryless] [upO.model.Boundaryless]
    [lowI.model.Boundaryless] [upI.model.Boundaryless]
    [IsManifold lowO.model ∞ lowO.carrier] [IsManifold upO.model ∞ upO.carrier]
    [IsManifold lowI.model ∞ lowI.carrier] [IsManifold upI.model ∞ upI.carrier]
    {L₀ L₁ : Set M} (hLO : lowO.support = L₀) (hUO : upO.support = L₁)
    (hLI : lowI.support = L₀) (hUI : upI.support = L₁)
    (hndO : NondegeneratePair (I₀ := lowO.model) (I₁ := upO.model) Pout hω.isNondegenerate
      lowO.embedding upO.embedding (chordFlow Pout 0))
    (hndI : NondegeneratePair (I₀ := lowI.model) (I₁ := upI.model) Pin hω.isNondegenerate
      lowI.embedding upI.embedding (chordFlow Pin 0))
    {sOut sIn : ℝ}
    (hExOut : D.ExactOnStripData Pout (cobordismFixedBoundary_endRay true sOut))
    (hExIn : D.ExactOnStripData Pin (cobordismFixedBoundary_endRay false sIn))
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (hLowOut : ∀ r ∈ cobordismFixedBoundary_endRay true sOut, lowerTrack (stripParameter r) = L₀)
    (hUpOut : ∀ r ∈ cobordismFixedBoundary_endRay true sOut, upperTrack (stripParameter r) = L₁)
    (hLowIn : ∀ r ∈ cobordismFixedBoundary_endRay false sIn, lowerTrack (stripParameter r) = L₀)
    (hUpIn : ∀ r ∈ cobordismFixedBoundary_endRay false sIn, upperTrack (stripParameter r) = L₁)
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (gOut : HamiltonianChord Pout L₀ L₁) (hgOut : output = gOut.val)
    (gIn : HamiltonianChord Pin L₀ L₁) (hgIn : input = gIn.val)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : M → V) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    ∃ B : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (ι ∘ stripMap u.map) S₀ z‖ ≤ B := by
  have : (chordFinalLowerBrane Pout lowO).model.Boundaryless :=
    inferInstanceAs lowO.model.Boundaryless
  have : IsManifold (chordFinalLowerBrane Pout lowO).model ∞
      (chordFinalLowerBrane Pout lowO).carrier :=
    inferInstanceAs (IsManifold lowO.model ∞ lowO.carrier)
  have : (chordFinalLowerBrane Pin lowI).model.Boundaryless :=
    inferInstanceAs lowI.model.Boundaryless
  have : IsManifold (chordFinalLowerBrane Pin lowI).model ∞
      (chordFinalLowerBrane Pin lowI).carrier :=
    inferInstanceAs (IsManifold lowI.model ∞ lowI.carrier)
  obtain ⟨pO, qO, hpO, hqO, ⟨WOut⟩⟩ :=
    exists_finalFrameWitness hω Pout lowO upO hLO hUO hndO gOut true
  obtain ⟨pI, qI, hpI, hqI, ⟨WIn⟩⟩ :=
    exists_finalFrameWitness hω Pin lowI upI hLI hUI hndI gIn false
  have hOut := (exists_compactContinuation_endJets_of_witness hω hLO hUO hndO.1 hndO.2.1 true
    hExOut hLowOut hUpOut u gOut (by simpa using hgOut) hpO hqO WOut).2.1 ι hι 1
  have hIn := (exists_compactContinuation_endJets_of_witness hω hLI hUI hndI.1 hndI.2.1 false
    hExIn hLowIn hUpIn u gIn (by simpa using hgIn) hpI hqI WIn).2.1 ι hι 1
  obtain ⟨LOut, hLOut⟩ := exists_tail_fderiv_bound u.smooth gOut.val gOut.property.2.2.1 ι hι true
    WOut.rate_pos.le hOut
  obtain ⟨LIn, hLIn⟩ := exists_tail_fderiv_bound u.smooth gIn.val gIn.property.2.2.1 ι hι false
    WIn.rate_pos.le hIn
  obtain ⟨B, -, hB⟩ := JainFirst.Native.StripAnalysis.exists_closedStrip_fderivWithin_bound_of_tails
    (((hι.comp_contMDiffOn u.smooth).contDiffOn).of_le (by simp)) ⟨LOut, by simpa using hLOut⟩
    ⟨LIn, by simpa using hLIn⟩
  exact ⟨B, hB⟩

end Jets

/-! ## One member of a compact continuation family -/

section Family

variable {E : Type} [Fintype E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures
    (Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → Vec3))))

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance classGenericJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- **A nondegenerate end.** One end datum `P` of the dart sphere product with boundary sets `L₀`,
`L₁`, presented by two branes with supports `L₀`, `L₁` whose pair is nondegenerate for the actual
Hamiltonian flow of `P` (in particular both are Lagrangian embeddings). -/
structure NondegenerateEnd (P : StripData σ) (L₀ L₁ : Set Mₛ) where
  /-- The lower brane. -/
  low : BraneData Iₛ Mₛ
  /-- The upper brane. -/
  high : BraneData Iₛ Mₛ
  low_boundaryless : low.model.Boundaryless
  high_boundaryless : high.model.Boundaryless
  low_manifold : IsManifold low.model ∞ low.carrier
  high_manifold : IsManifold high.model ∞ high.carrier
  low_support : low.support = L₀
  high_support : high.support = L₁
  /-- Nondegeneracy for the actual Hamiltonian flow `chordFlow P 0`. -/
  nondegenerate : NondegeneratePair (I₀ := low.model) (I₁ := high.model) P (hσ).isNondegenerate
    low.embedding high.embedding (chordFlow P 0)

/-- The ambient sphere-product inclusion is smooth. -/
theorem contMDiff_cobordismFixedBoundary_sphereProductInclusion :
    ContMDiff Iₛ 𝓘(ℝ, Amb) ∞ (cobordismFixedBoundary_sphereProductInclusion (Dart E)) := by
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion (Dart E)) =
      sphereProductInclusion (Dart E) := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  exact sphereProductInclusion_contMDiff (Dart E)

/-- **Bounded ambient first jet of a `K`-strip.** For a member of a compact continuation family
with nondegenerate ends, every `K`-strip has bounded ambient first jet on the closed strip (its two
ends are chords by the limit-level completion). -/
theorem exists_kStrip_firstJet_bound {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) {L₀ L₁ : Set Mₛ} (endM : NondegenerateEnd Pm L₀ L₁) (endP : NondegenerateEnd Pp L₀ L₁)
    (hLev : ContinuationChordEnds.LimitLevelsComplete (K.family.data b) (fun _ ↦ L₀)
      (fun _ ↦ L₁) Pm Pp L₀ L₁ L₀ L₁)
    {input output : C(ChordInterval, Mₛ)}
    (w : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion (Dart E) (stripMap w.map z))
        Floer.closedStrip z‖ ≤ B := by
  have := endM.low_boundaryless
  have := endM.high_boundaryless
  have := endM.low_manifold
  have := endM.high_manifold
  have := endP.low_boundaryless
  have := endP.high_boundaryless
  have := endP.low_manifold
  have := endP.high_manifold
  obtain ⟨xNeg, xPos, hout, hin⟩ := exists_endChords_of_levels hLev w
  exact exists_firstJet_bound_of_nondegenerate hσ endM.low_support endM.high_support
    endP.low_support endP.high_support endM.nondegenerate endP.nondegenerate
    (sOut := 0) (sIn := 1) (K.family.exact_negative b) (K.family.exact_positive b)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w xNeg hout xPos hin
    (⇑(cobordismFixedBoundary_sphereProductInclusion (Dart E)))
    contMDiff_cobordismFixedBoundary_sphereProductInclusion

/-- **Bounded ambient first jet of an endpoint strip** of a nondegenerate end datum. -/
theorem exists_endpointStrip_firstJet_bound {P : StripData σ} {L₀ L₁ : Set Mₛ}
    (endD : NondegenerateEnd P L₀ L₁) {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion (Dart E) (stripMap u.map z))
        Floer.closedStrip z‖ ≤ B := by
  have := endD.low_boundaryless
  have := endD.high_boundaryless
  have := endD.low_manifold
  have := endD.high_manifold
  exact exists_firstJet_bound_of_nondegenerate hσ endD.low_support endD.high_support
    endD.low_support endD.high_support endD.nondegenerate endD.nondegenerate
    (sOut := 0) (sIn := 0) (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation y rfl x rfl
    (⇑(cobordismFixedBoundary_sphereProductInclusion (Dart E)))
    contMDiff_cobordismFixedBoundary_sphereProductInclusion

/-- **The admissible retained frames of one member of a compact continuation family.** For a
member `b` of a
`CompactContinuationFamily Pm Pp` with boundary sets `L₀`, `L₁`: if both end data are nondegenerate
(`endM`, `endP`), the member's limit levels complete at chords of the two end data (`hLev`, the
published `continuation-maps--central-level-chord-ends`), and the coordinates `Cm`, `Cp` at every
chord have rotation flows, then every negative and every positive breaking carries an admissible
retained family of the compact class (`NegativeCompactFrames` / `PositiveCompactFrames`), with the
brane pair `frame.low`, `frame.high` (Lagrangian, supports `L₀`, `L₁`), at every weight `δ ≥ 0`. -/
theorem compactFamilyBreakingFrames {Pm Pp : StripData σ} (K : CompactContinuationFamily Pm Pp)
    (b : Λ) {L₀ L₁ : Set Mₛ} {A : StripData σ} (frame : NondegenerateEnd A L₀ L₁)
    (endM : NondegenerateEnd Pm L₀ L₁) (endP : NondegenerateEnd Pp L₀ L₁)
    (hLev : ContinuationChordEnds.LimitLevelsComplete (K.family.data b) (fun _ ↦ L₀)
      (fun _ ↦ L₁) Pm Pp L₀ L₁ L₀ L₁)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp)
    (Fm : ∀ x, Nonempty (ChordRotationFlow (Cm x))) (Fp : ∀ x, Nonempty (ChordRotationFlow (Cp x)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    CompactBreakingFramesOf (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ frame.low)
      (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp := by
  have := frame.low_boundaryless
  have := frame.high_boundaryless
  have := frame.low_manifold
  have := frame.high_manifold
  refine ⟨fun input x y w u ↦ ?_, fun output x y w u ↦ ?_⟩
  · exact nonempty_negativeCompactFrames_branes frame.low frame.high (hσ).isNondegenerate
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (negativeExactCollar_of_fixed (K.family.exact_negative b)) (Cm x) w u (Fm x).some
      (exists_endpointStrip_firstJet_bound endM u) (exists_kStrip_firstJet_bound K b endM endP hLev w)
      hδ
  · exact nonempty_positiveCompactFrames_branes frame.low frame.high (hσ).isNondegenerate
      frame.nondegenerate.1 frame.nondegenerate.2.1 frame.low_support frame.high_support K.family b
      (positiveExactCollar_of_fixed (K.family.exact_positive b)) (Cp x) w u (Fp x).some
      (exists_endpointStrip_firstJet_bound endP u) (exists_kStrip_firstJet_bound K b endM endP hLev w)
      hδ

end Family

end JainFirst.Unconditional.ContinuationBreakingFrames
