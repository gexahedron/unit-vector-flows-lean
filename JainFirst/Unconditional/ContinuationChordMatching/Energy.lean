module

public import JainFirst.Unconditional.ContinuationChordMatching.Uniqueness

/-!
# The energies of the completed levels

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The completion of a level (`complete_central_level`, `complete_escaping_level`) keeps the map of the filled
limit; the chord-end statement also records the energy of the completed strip. Here the energies are exposed
for the completed levels themselves, for every witness:

* `CompletedCentralLevel.energy_eq`: the energy of a completed central level is the integral over the closed
  strip of the continuation density of the central limit `vc` it completes;
* `CompletedEscapingLevel.energy_eq`: the energy of a completed escaping level is the integral over the closed
  strip of the density (of its autonomous end datum) of the escaping limit it completes;
* `MatchedLevelChain.energy_le`: for the filled levels `OrderedFilledPunctureLevels` received by
  `exists_matchedLevelChain` (same `S`, `Zc`, `vc`), the energies of the levels of every chain of these objects
  add up to at most the energy bound `B` of the sequence.

Supporting facts: the closed and open strips differ by a null set, maps that agree off a finite set have the same
energy, and a native strip has the energy of the continuation strip it embeds as.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The closed strip and the open strip differ by a null set (the two boundary lines). -/
theorem closedStrip_ae_eq_openStrip : (closedStrip : Set R2) =ᵐ[volume] openStrip :=
  (closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl).antisymm
    (Eventually.of_forall fun _ hz ↦ (⟨hz.1.le, hz.2.le⟩ : _ ∈ closedStrip))

/-- **Maps that agree off a finite set have the same energy**: the integrals over the closed strip of their
local continuation densities are equal. -/
theorem setIntegral_localContinuationDensity_congr (D : ContinuationData form) {v v' : R2 → M}
    {Z : Set R2} (hZ : Z.Finite) (h : ∀ z ∈ closedStrip \ Z, v z = v' z) :
    (∫ q in closedStrip, localContinuationDensity D v q) =
      ∫ q in closedStrip, localContinuationDensity D v' q := by
  have hopen : IsOpen ((openStrip : Set R2) \ Z) :=
    (isOpen_Ioo.preimage continuous_snd).sdiff hZ.isClosed
  have hZae : ∀ᵐ q : R2 ∂volume, q ∉ Z := measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume)
  refine setIntegral_congr_ae (isClosed_Icc.preimage continuous_snd).measurableSet ?_
  filter_upwards [hZae, closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hqZ hq hqc
  have hqo : q ∈ openStrip := hq hqc
  have hev : v =ᶠ[𝓝 q] v' :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hqo, hqZ⟩)
      fun y hy ↦ h y ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2⟩
  rw [← continuationRawDensity_eq_local, ← continuationRawDensity_eq_local]
  exact continuationRawDensity_congr hev

/-- **The energy of a continuation strip from a map it agrees with off a finite set.** -/
theorem continuationStrip_energy_eq_of_agrees {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {i o : C(ChordInterval, M)}
    (U : ContinuationStrip D lower upper i o) {Z : Set R2} (hZ : Z.Finite) {v : R2 → M}
    (h : ∀ z ∈ closedStrip \ Z, stripMap U.map z = v z) :
    U.energy = ∫ q in closedStrip, localContinuationDensity D v q := by
  have hO : MeasurableSet (openStrip : Set R2) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  calc U.energy = ∫ q in openStrip, localContinuationDensity D (stripMap U.map) q := by
        refine setIntegral_congr_fun hO fun q _ ↦ ?_
        rw [continuationDensity_eq_continuationRawDensity, continuationRawDensity_eq_local]
    _ = ∫ q in closedStrip, localContinuationDensity D (stripMap U.map) q :=
        setIntegral_congr_set closedStrip_ae_eq_openStrip.symm
    _ = ∫ q in closedStrip, localContinuationDensity D v q :=
        setIntegral_localContinuationDensity_congr D hZ h

/-- A native strip has the energy of the continuation strip it embeds as (`Strip.toContinuation`). -/
theorem strip_toContinuation_energy {A : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord A L₀ L₁} (U : Strip A x y) : U.toContinuation.energy = U.energy := by
  have hO : MeasurableSet (openStrip : Set R2) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  refine setIntegral_congr_fun hO fun q _ ↦ ?_
  rw [continuationDensity_eq_continuationRawDensity,
    density_of_exactOnStripData (ofStripData_exactOnStripData A univ) _ (mem_univ _),
    ← stripDensity_eq_stripRawDensity]
  rfl

section Levels

variable {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}
  {ends : Bool → StripData form} {lo hi target : Bool → Set M}

/-- **Energy of a completed central level.** The energy of the completed strip is the integral over the closed
strip of the continuation density of the central limit `vc` that it completes. -/
theorem CompletedCentralLevel.energy_eq {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {δc B : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (L : CompletedCentralLevel ends lo hi u σ δc B Zc vc) :
    L.strip.energy = ∫ q in closedStrip, localContinuationDensity D vc q :=
  continuationStrip_energy_eq_of_agrees L.strip (physicalPunctures Zc).finite_toSet L.agrees

/-- **Energy of a completed escaping level.** The energy of the completed strip is the integral over the closed
strip of the density, for the autonomous end datum of its sign, of the escaping limit `realRead L.v` that it
completes. -/
theorem CompletedEscapingLevel.energy_eq {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {c : ℕ → ℝ} {δ B χ : ℝ}
    (L : CompletedEscapingLevel ends lo hi target u σ c δ B χ) :
    L.strip.energy = ∫ q in closedStrip,
      localContinuationDensity (ContinuationData.ofStripData (ends L.sign)) (realRead L.v) q := by
  rw [← strip_toContinuation_energy]
  exact continuationStrip_energy_eq_of_agrees L.strip.toContinuation L.Z.finite_toSet L.agrees

/-- **Energy budget of a matched chain.** For the filled levels `OrderedFilledPunctureLevels` of a selection
(the input of `exists_matchedLevelChain`), the energies of the completed central level and of all completed
escaping levels of every chain of the same objects add up to at most the energy bound `B`. -/
theorem MatchedLevelChain.energy_le {u : ℕ → ContinuationStrip D lower upper input output}
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Kc : Set M} {Zc : Finset ℂ} {vc : R2 → M}
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)
    (hFilled : OrderedFilledPunctureLevels ends lo hi target Kc u S δe B χ Zc vc) :
    C.central.strip.energy + ∑ i, (C.level i).strip.energy ≤ B := by
  obtain ⟨wc, hwc, sign, Z, v, Q, R, w, hEnds, hBudget⟩ := hFilled
  have hc : C.central.strip.energy = ∫ q in closedStrip, localContinuationDensity D wc q := by
    rw [C.central.energy_eq, hwc.energy_eq]
  have he (i : {i : Fin (N + 1) // i ≠ S.zeroIndex}) : (C.level i).strip.energy =
      ∫ q in closedStrip,
        localContinuationDensity (ContinuationData.ofStripData (ends (sign i))) (w i) q := by
    have hs : (C.level i).sign = sign i := escapingProfile_sign_eq (C.level i).profile (hEnds i).1
    rw [(C.level i).energy_eq, (hEnds i).2.energy_eq, hs]
    exact setIntegral_localContinuationDensity_congr _ ((C.level i).Z ∪ Z i).finite_toSet
      (escapingProfile_limits_agree (C.level i).profile (hEnds i).1)
  rw [hc, Finset.sum_congr rfl fun i _ ↦ he i]
  exact hBudget

end Levels

end JainFirst.Unconditional.ContinuationChordMatching
