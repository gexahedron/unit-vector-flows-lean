module

public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
public import JainFirst.Unconditional.SelectedWeight.Main
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# End jets for all compact continuation families of `K_b`

Proves:
* `exists_zeroHContinuation_endJets_of_witness`: general zero-H continuation end-jet theorem (works
  on any compact or noncompact symplectic manifold);
* `continuationGlobalClosedStripJets_of_twoEnds`: assembles `ContinuationGlobalClosedStripJets`
  from two-ended exponential ambient readout jets and smoothness of the two asymptotic chords;
* `ordinaryContinuationEndJets`: every full native continuation strip between any two ordinary
  stage data `(P₁.data s₁, P₂.data s₂)` (including the protected base stage `s = ∅`!) has
  `ContinuationStripFullEndJets u δ` at the retained common weight `δ`;
* `ordinaryToCylindricalContinuationEndJets`: every full native continuation strip between an
  ordinary stage `P.data s` (including `s = ∅`) and a retained cylindrical physical end
  `originalHeightData` or final-time end `originalFinalData` (in BOTH directions!) has
  `ContinuationStripFullEndJets u δ` at the SAME retained common weight `δ`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "EndFilter" out => ite (out = true) (atBot : Filter ℝ) atTop

section GeneralZeroHAndGlobal

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- General zero-Hamiltonian continuation end-jet theorem (works on BOTH compact manifolds and
noncompact manifolds like `CobordismFixedBoundaryAmbient`). -/
theorem exists_zeroHContinuation_endJets_of_witness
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

/-- Assemble global uniform closed-strip jet bounds (all orders `k` AND first jet `k = 1`) from
two-ended exponential ambient readout jets and smoothness of the two asymptotic chords. -/
theorem continuationGlobalClosedStripJets_of_twoEnds
    {D : ContinuationData form} {lowerTrack upperTrack : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (hInSm : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (hOutSm : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {rate_pos rate_neg : ℝ} (hrp : 0 < rate_pos) (hrn : 0 < rate_neg)
    (hpos : ContinuationEndJetsAt u false input rate_pos)
    (hneg : ContinuationEndJetsAt u true output rate_neg) :
    ContinuationGlobalClosedStripJets u := by
  constructor
  · intro V _ _ _ ι hι k
    obtain ⟨C_p, R_p, hCp, _, hbp⟩ := hpos.1 ι hι k
    obtain ⟨C_n, R_n, hCn, _, hbn⟩ := hneg.1 ι hι k
    have hc_p : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ι (input (chordParameter t))) Width :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hInSm)
    have hc_n : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ι (output (chordParameter t))) Width :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hOutSm)
    exact exists_globalClosedStrip_jetBound_of_twoEndExpDecay u.smooth hι k hc_p hc_n
      hrp.le hrn.le hCp hCn
      (fun s t ht hs ↦ by simpa only [Bool.false_eq_true, ite_false] using hbp s t ht hs)
      (fun s t ht hs ↦ by simpa only [ite_true] using hbn s t ht hs)
  · intro V _ _ _ ι hι
    obtain ⟨C_p, R_p, hCp, _, hbp⟩ := hpos.1 ι hι 1
    obtain ⟨C_n, R_n, hCn, _, hbn⟩ := hneg.1 ι hι 1
    have hc_p : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ι (input (chordParameter t))) Width :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hInSm)
    have hc_n : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ι (output (chordParameter t))) Width :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hOutSm)
    exact exists_globalClosedStrip_firstJetBound_of_twoEndExpDecay u.smooth hι hc_p hc_n
      hrp.le hrn.le hCp hCn
      (fun s t ht hs ↦ by simpa only [Bool.false_eq_true, ite_false] using hbp s t ht hs)
      (fun s t ht hs ↦ by simpa only [ite_true] using hbn s t ht hs)

end GeneralZeroHAndGlobal

section CompactSphereContinuation

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- Helper: obtain an end-jet certificate at ONE end (`out`) for an ordinary-stage endpoint
`P.data s` (for ANY stage `s : Finset E`, including `s = ∅`, and handling the chordless full
stage under `FinalDisjoint G` automatically). -/
private theorem ordinaryStage_endJetsAt {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    {Dc : ContinuationData σₛ} (out : Bool) {s₀ : ℝ}
    (hExact : Dc.ExactOnStripData (P.data s) (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set Mₛ} {input output : C(ChordInterval, Mₛ)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      lowerTrack (stripParameter r) = G.vertexConstraint)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      upperTrack (stripParameter r) = edgeStage s)
    (u : ContinuationStrip Dc lowerTrack upperTrack input output)
    (g : mixedStageChord G (P.data s) s)
    (hg_end : (if out then output else input) = g.val) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g.val rate := by
  have hStageAdm : OrdinaryStageFinalFrameAdmissible G φ P s δ := by
    rcases stage_trichotomy G s with rfl | ⟨rfl, hfd⟩ | hh
    · exact hOrd.2.2.2.1
    · exact isEmptyElim (hOrd.1.2.2 hfd |>.false g)
    · exact hOrd.2.2.2.2 s hh
  obtain ⟨p, q, hp, hq, W, hδW⟩ := hStageAdm.2.2 g out
  have hLowLag := graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex
  have hUpLag := nativeStageParam_isLagrangianEmbedding s
  have : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  have : IsManifold (B₀).model ∞ (B₀).carrier :=
    inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  have : (nativeStageBrane s).model.Boundaryless :=
    inferInstanceAs (nativeStageModel s).Boundaryless
  have : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))
  obtain ⟨_, hRead, hExt⟩ := exists_compactContinuation_endJets_of_witness hσₛ
    (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane_support s)
    hLowLag hUpLag out hExact hLowCollar hUpCollar u g hg_end hp hq W
  exact ⟨W.rate, W.rate_pos, hδW, hRead, hExt⟩

/-- Helper: obtain an end-jet certificate at ONE end (`out`) for an ordinary-stage final-time frame
endpoint `chordFinalFrameData (P.data s) hσₛ` (for ANY stage `s : Finset E`, including `s = ∅`). -/
private theorem ordinaryStage_finalFrame_endJetsAt {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    {Dc : ContinuationData σₛ} (out : Bool) {s₀ : ℝ}
    (hExact : Dc.ExactOnStripData (chordFinalFrameData (P.data s) hσₛ)
      (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set Mₛ} {input output : C(ChordInterval, Mₛ)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      lowerTrack (stripParameter r) = chordFinalLower (P.data s) G.vertexConstraint)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      upperTrack (stripParameter r) = edgeStage s)
    (u : ContinuationStrip Dc lowerTrack upperTrack input output)
    (g' : HamiltonianChord (chordFinalFrameData (P.data s) hσₛ)
      (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s))
    (hg_end : (if out then output else input) = g'.val) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g'.val rate := by
  let g : mixedStageChord G (P.data s) s := (chordFinalFrameChordEquiv (P.data s) hσₛ).symm g'
  have hg_eq : chordFinalFrameChord (P.data s) hσₛ g = g' := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv (P.data s) hσₛ).apply_symm_apply g'
  have hStageAdm : OrdinaryStageFinalFrameAdmissible G φ P s δ := by
    rcases stage_trichotomy G s with rfl | ⟨rfl, hfd⟩ | hh
    · exact hOrd.2.2.2.1
    · exact isEmptyElim (hOrd.1.2.2 hfd |>.false g)
    · exact hOrd.2.2.2.2 s hh
  obtain ⟨p, q, hp, hq, W, hδW⟩ := hStageAdm.2.2 g out
  have hStart : g'.val chordStart = g.val chordFinish := by
    rw [← hg_eq, chordFinalFrameChord_apply]
  have hLowLag := ContinuationWeight.chordFlowForward_lagrangianEmbedding (P.data s) hσₛ
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
  have hUpLag := nativeStageParam_isLagrangianEmbedding s
  have hL₀' : (chordFinalLowerBrane (P.data s) B₀).support =
      chordFinalLower (P.data s) G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
    rfl
  have : (chordFinalLowerBrane (P.data s) B₀).model.Boundaryless :=
    inferInstanceAs (nativeVertexModel V).Boundaryless
  have : IsManifold (chordFinalLowerBrane (P.data s) B₀).model ∞
      (chordFinalLowerBrane (P.data s) B₀).carrier :=
    inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  have : (nativeStageBrane s).model.Boundaryless :=
    inferInstanceAs (nativeStageModel s).Boundaryless
  have : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))
  refine ⟨W.rate, W.rate_pos, hδW, ?_⟩
  exact exists_zeroHContinuation_endJets_of_witness hσₛ (fun _ _ ↦ rfl) hL₀'
    (nativeStageBrane_support s) hLowLag hUpLag out hExact hLowCollar hUpCollar u g' hg_end
    (hp.trans hStart.symm) (hq.trans hStart.symm) W

/-- Helper: obtain an end-jet certificate at ONE end (`out`) for a retained cylindrical physical
end `originalHeightData hRef upper hUpper a_cyl i`. -/
private theorem cylindricalCompact_physical_endJetsAt (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a_cyl : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {Dc : ContinuationData σₛ} (out : Bool) {s₀ : ℝ}
    (hExact : Dc.ExactOnStripData (originalHeightData hRef upper hUpper a_cyl i)
      (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set Mₛ} {input output : C(ChordInterval, Mₛ)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      lowerTrack (stripParameter r) = G.vertexConstraint)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      upperTrack (stripParameter r) =
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
    (u : ContinuationStrip Dc lowerTrack upperTrack input output)
    (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a_cyl i) i)
    (hg_end : (if out then output else input) = g.val) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g.val rate := by
  obtain ⟨p, q, hp, hq, W, hδW⟩ := (hCyl.2 i).2.2.2 g out
  have hLowLag := graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex
  have hUpLag := nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge i
  have : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  have : IsManifold (B₀).model ∞ (B₀).carrier :=
    inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  have : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  have : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))
  obtain ⟨_, hRead, hExt⟩ := exists_compactContinuation_endJets_of_witness hσₛ
    (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl
    hLowLag hUpLag out hExact hLowCollar hUpCollar u g hg_end hp hq W
  exact ⟨W.rate, W.rate_pos, hδW, hRead, hExt⟩

/-- Helper: obtain an end-jet certificate at ONE end (`out`) for a retained cylindrical final-time
end `originalFinalData hRef upper hUpper a_cyl i`. -/
private theorem cylindricalCompact_final_endJetsAt (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a_cyl : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {Dc : ContinuationData σₛ} (out : Bool) {s₀ : ℝ}
    (hExact : Dc.ExactOnStripData (originalFinalData hRef upper hUpper a_cyl i)
      (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set Mₛ} {input output : C(ChordInterval, Mₛ)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      lowerTrack (stripParameter r) =
        chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀,
      upperTrack (stripParameter r) =
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
    (u : ContinuationStrip Dc lowerTrack upperTrack input output)
    (g' : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i)
      (chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
    (hg_end : (if out then output else input) = g'.val) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g'.val rate := by
  let A := originalHeightData hRef upper hUpper a_cyl i
  let g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge A i :=
    (chordFinalFrameChordEquiv A hσₛ).symm g'
  have hg_eq : chordFinalFrameChord A hσₛ g = g' := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv A hσₛ).apply_symm_apply g'
  obtain ⟨p, q, hp, hq, W, hδW⟩ := (hCyl.2 i).2.2.2 g out
  have hStart : g'.val chordStart = g.val chordFinish := by
    rw [← hg_eq, chordFinalFrameChord_apply]
  have hLowLag := ContinuationWeight.chordFlowForward_lagrangianEmbedding A hσₛ
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
  have hUpLag := nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge i
  have hL₀' : (chordFinalLowerBrane A B₀).support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
    rfl
  have : (chordFinalLowerBrane A B₀).model.Boundaryless :=
    inferInstanceAs (nativeVertexModel V).Boundaryless
  have : IsManifold (chordFinalLowerBrane A B₀).model ∞ (chordFinalLowerBrane A B₀).carrier :=
    inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  have : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  have : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))
  refine ⟨W.rate, W.rate_pos, hδW, ?_⟩
  exact exists_zeroHContinuation_endJets_of_witness hσₛ
    (originalFinalData_hamiltonian hRef upper hUpper a_cyl i) hL₀' rfl
    hLowLag hUpLag out hExact hLowCollar hUpCollar u g' hg_end
    (hp.trans hStart.symm) (hq.trans hStart.symm) W

/-- **All ordinary-stage compact continuation strips (including `s = ∅`)**: every solution for
`K.family.data b` has `ContinuationStripFullEndJets u δ` at the retained common weight `δ`. -/
theorem ordinaryContinuationEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters} {δ : ℝ}
    (hOrd : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ) :
    OrdinaryContinuationEndJets G φ (a := a) (F := F) (aL := aL) δ := by
  intro P₁ P₂ s₁ s₂ K b lowerTrack upperTrack hNegCollar hPosCollar input output u
  obtain ⟨rp, hrp, hδp, hp_jets⟩ := ordinaryStage_endJetsAt G φ P₂ s₂ (hOrd P₂) false (s₀ := 1)
    (K.family.exact_positive b)
    (fun r hr ↦ (hPosCollar r hr).1) (fun r hr ↦ (hPosCollar r hr).2) u input rfl
  obtain ⟨rn, hrn, hδn, hn_jets⟩ := ordinaryStage_endJetsAt G φ P₁ s₁ (hOrd P₁) true (s₀ := 0)
    (K.family.exact_negative b)
    (fun r hr ↦ (hNegCollar r hr).1) (fun r hr ↦ (hNegCollar r hr).2) u output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp_jets, hn_jets,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hp_jets hn_jets⟩

/-- **All ordinary-to-cylindrical physical and final-time compact continuation strips (both
directions, including `s = ∅`)**: every solution for `K.family.data b` has
`ContinuationStripFullEndJets u δ` at the retained common weight `δ`. -/
theorem ordinaryToCylindricalContinuationEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a_cyl : D → Vec3) {δ : ℝ}
    (hOrd : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ)
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ) :
    OrdinaryToCylindricalContinuationEndJets G φ (a := a) (F := F) (aL := aL)
      edge hRef upper hUpper hR a_cyl δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Physical: ordinary -> cylindrical
    intro P s i K b lowerTrack upperTrack L₁_cyl hNegCollar hPosCollar input output u
    obtain ⟨rp, hrp, hδp, hp_jets⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
      hUpper hR a_cyl i hCyl false (s₀ := 1) (K.family.exact_positive b)
      (fun r hr ↦ (hPosCollar r hr).1) (fun r hr ↦ (hPosCollar r hr).2) u input rfl
    obtain ⟨rn, hrn, hδn, hn_jets⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) true (s₀ := 0)
      (K.family.exact_negative b)
      (fun r hr ↦ (hNegCollar r hr).1) (fun r hr ↦ (hNegCollar r hr).2) u output rfl
    exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        hrp hrn hp_jets hn_jets⟩
  · -- (2) Physical: cylindrical -> ordinary
    intro P s i K b lowerTrack upperTrack L₁_cyl hNegCollar hPosCollar input output u
    obtain ⟨rp, hrp, hδp, hp_jets⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) false (s₀ := 1)
      (K.family.exact_positive b)
      (fun r hr ↦ (hPosCollar r hr).1) (fun r hr ↦ (hPosCollar r hr).2) u input rfl
    obtain ⟨rn, hrn, hδn, hn_jets⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
      hUpper hR a_cyl i hCyl true (s₀ := 0) (K.family.exact_negative b)
      (fun r hr ↦ (hNegCollar r hr).1) (fun r hr ↦ (hNegCollar r hr).2) u output rfl
    exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        hrp hrn hp_jets hn_jets⟩
  · -- (3) Final-time frame: ordinary -> cylindrical
    intro P s i K b lowerTrack upperTrack L₀_ord L₀_cyl L₁_cyl hNegCollar hPosCollar input output u
    obtain ⟨rp, hrp, hδp, hp_jets⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper
      hUpper hR a_cyl i hCyl false (s₀ := 1) (K.family.exact_positive b)
      (fun r hr ↦ (hPosCollar r hr).1) (fun r hr ↦ (hPosCollar r hr).2) u input rfl
    obtain ⟨rn, hrn, hδn, hn_jets⟩ := ordinaryStage_finalFrame_endJetsAt G φ P s (hOrd P) true
      (s₀ := 0) (K.family.exact_negative b)
      (fun r hr ↦ (hNegCollar r hr).1) (fun r hr ↦ (hNegCollar r hr).2) u output rfl
    exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        hrp hrn hp_jets hn_jets⟩
  · -- (4) Final-time frame: cylindrical -> ordinary
    intro P s i K b lowerTrack upperTrack L₀_ord L₀_cyl L₁_cyl hNegCollar hPosCollar input output u
    obtain ⟨rp, hrp, hδp, hp_jets⟩ := ordinaryStage_finalFrame_endJetsAt G φ P s (hOrd P) false
      (s₀ := 1) (K.family.exact_positive b)
      (fun r hr ↦ (hPosCollar r hr).1) (fun r hr ↦ (hPosCollar r hr).2) u input rfl
    obtain ⟨rn, hrn, hδn, hn_jets⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper
      hUpper hR a_cyl i hCyl true (s₀ := 0) (K.family.exact_negative b)
      (fun r hr ↦ (hNegCollar r hr).1) (fun r hr ↦ (hNegCollar r hr).2) u output rfl
    exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        hrp hrn hp_jets hn_jets⟩

end CompactSphereContinuation

end JainFirst.Unconditional.ContinuationEndJets
