module

public import JainFirst.Unconditional.SelectedEndJets.Main
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationSlice
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import JainFirst.Floer.V4.PairExistence.ChordEndChartRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# Fit of the selected end jets against their consumers

Consumers of `mixed-regularity--selected-end-jets` and the end-jet hypothesis their cited Lean takes:

* `mixed-regularity--represented-translation-jet`
  (`MixedStageCompatibleCoreTranslationOrbit.lean:56`, `…TranslationSlice.lean:90`): a rate with
  `δ < rate` and `hEnd`, the all-order ambient jets toward the original parametrized end chords of
  the given strip. This is `AmbientEndJets` at the rate of `PairEndJets`. Together with the
  Fredholm section of `StageWeight` it gives `MixedStageCompatibleCoreTranslationSliceAt` at the
  retained `δ` for every nonstationary strip of every height stage of every member
  (`stageWeight_translationSliceAt`), with no further hypothesis.
* `mixed-regularity--selected-actual-weighted-inverse`, `--selected-shift-derivative`
  (`MixedStageCobordismRelativePhaseWeighted{ActualInverse,ShiftOrbit,ShiftDerivative}.lean`): a
  rate with `δ < rate` and `CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate`
  toward constant end points of a **zero-Hamiltonian** datum (`ShiftDerivative`: for the given
  strip; `ActualInverse`, `ShiftOrbit`: for every strip of that datum). A height stage has a nonzero
  Hamiltonian; the zero-Hamiltonian datum is the straightened datum `chordFlowStraightenedData`, and
  the straightened strip of `u` is a strip of it with constant ends at the chord start points.
  `ChartEndJets` gives these readout jets for every straightened strip at the same rate
  (`chartEndJets_readoutJets`). Not supplied: readout jets for strips of the straightened datum that
  are not straightened strips of the member (no inverse of the straightening is in Lean), and the
  cobordism frame and section data of those theorems (other actions).
* `strip-gluing--stage-preglue` (`StripGluingPreglue.lean:43`): C¹ decay of two strips in one
  common chart at the shared chord, with full derivatives of coordinate extensions on `ℝ × ℝ`, zero
  Hamiltonian and linear boundaries. A common chart is available: the jets hold in every chart
  centred at the end chord at the same rate (`chartEndJets_centeredJets`). Not supplied: the
  full-derivative / extension shape and the zero-Hamiltonian linear model (the cited file is a
  vector-space prototype).
* `degree-energy-bound--proper-stage-fixed-index-energy` (uncompiled snapshot
  `NativeSelectedFixedIndexEnergy.lean.txt`): takes no end-jet hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## `represented-translation-jet` -/

/-- Consumer `mixed-regularity--represented-translation-jet`: at the retained weight `δ`, every
nonstationary strip of every height stage of a member has the realized translation slice of the
compatible-core section theorem (translation in the kernel of the actual derivative, normalized
slice, index subtraction). The jet input `hEnd` is `AmbientEndJets` at the rate of `PairEndJets`
and the Fredholm input is `stageWeight_fredholmAt`; nothing else is assumed. -/
theorem stageWeight_translationSliceAt {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (hu : u.Nonstationary) :
    MixedStageCompatibleCoreTranslationSliceAt G φ a u δ := by
  obtain ⟨rate, -, hδr, -, hamb, -⟩ := pairEndJets_of_heightStage G φ P hw hs i o
  exact mixedStageCompatibleCoreTranslationSliceAt_of_fredholm_and_ambientChordJets G φ a
    (P.height s hs) u hu hδr (hamb u) (stageWeight_fredholmAt G φ P hw hs u)

/-! ## Zero-Hamiltonian frame consumers -/

/-- The straightened datum has zero Hamiltonian (premise `hZero` of the zero-Hamiltonian
consumers); the straightened strip of `u` is a strip of it. -/
theorem chordFlowStraightenedData_hamiltonian_zero (A : StripData σ) (t : ℝ) (y : Pt) :
    (chordFlowStraightenedData A hσ).hamiltonian (t, y) = 0 := by
  rfl

/-- An eventual statement from a closed ray of the tail. -/
theorem eventually_of_ray (out : Bool) {p : ℝ → Prop} {R : ℝ}
    (h : ∀ x : ℝ, (if out then x ≤ -R else R ≤ x) → p x) : ∀ᶠ x in tail out, p x := by
  cases out
  · exact (eventually_ge_atTop R).mono h
  · exact (eventually_le_atBot (-R)).mono h

/-- Chart jets at a rate give, at the same rate, the readout jets of every straightened strip toward
the start point of its end chord, for every smooth readout: the premise `hEnds` of the
zero-Hamiltonian consumers, for the straightened strip. -/
theorem chartEndJets_readoutJets {A : StripData σ} {s : Finset E} {i o : mixedStageChord G A s}
    {rate : ℝ} (h : ChartEndJets G A s i o rate) (hr : 0 < rate) (u : Strip A i o) (out : Bool) :
    CobordismFixedBoundaryEndReadoutJets Iₛ (v u) ((if out then o else i).val chordStart) out
      rate := by
  obtain ⟨ψ, hx, hz, hb⟩ := h out
  intro W' _ _ κ hκ k
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hσ u).smooth
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  obtain ⟨B, hB, hjet⟩ := exists_cobordismFixedBoundary_centeredReadoutJets (ψ := ψ) κ hκ hx hz
    hus out hlim hr.le (Subset.rfl : Width ⊆ Width) k (fun j _ ↦ by
      obtain ⟨C, R, hC, -, hray⟩ := hb u j
      exact ⟨C, hC, eventually_of_ray out (fun x hx t ht ↦ hray x t ht hx)⟩)
  refine ⟨B, hB, ?_⟩
  rw [closedStrip_eq_stripProduct]
  exact hjet

/-- Chart jets at a rate hold, at the same rate, in every chart centred at the end chord (for
example one chart at a chord shared by two chord pairs, as pregluing needs). -/
theorem chartEndJets_centeredJets {A : StripData σ} {s : Finset E} {i o : mixedStageChord G A s}
    {rate : ℝ} (h : ChartEndJets G A s i o rate) (hr : 0 < rate) (out : Bool) {W' : Type}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W') Pt W' ∞)
    (hxχ : (if out then o else i).val chordStart ∈ χ.source)
    (hzχ : χ ((if out then o else i).val chordStart) = 0) (u : Strip A i o) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (χ ∘ (v u)) Sq (x, t)‖ ≤ B * Real.exp (-rate * |x|) := by
  obtain ⟨ψ, hx, hz, hb⟩ := h out
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hσ u).smooth
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  exact exists_centered_stripEnd_chart_jet_le_exp hx hxχ hz hzχ hus out hlim hr
    (Subset.rfl : Width ⊆ Width) k (fun j _ ↦ by
      obtain ⟨C, R, hC, -, hray⟩ := hb u j
      exact ⟨C, hC, eventually_of_ray out (fun x hx t ht ↦ hray x t ht hx)⟩)

/-- For a member and its retained weight, at every height stage and chord pair: one rate above `δ`,
chosen before the strip, with the readout jets of every straightened strip at both ends and the
jets in every centred chart, together with the three forms of `PairEndJets`. -/
theorem stageWeight_endJets_consumerForms {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) (i o : mixedStageChord G (P.data s) s) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ChartEndJets G (P.data s) s i o rate ∧
      AmbientEndJets G (P.data s) s i o rate ∧ NativeEndJets G (P.data s) s i o rate ∧
      ∀ (u : Strip (P.data s) i o) (out : Bool),
        CobordismFixedBoundaryEndReadoutJets Iₛ (v u) ((if out then o else i).val chordStart) out
          rate := by
  obtain ⟨rate, hr, hδr, hchart, hamb, hnat⟩ := pairEndJets_of_heightStage G φ P hw hs i o
  exact ⟨rate, hr, hδr, hchart, hamb, hnat, chartEndJets_readoutJets G hchart hr⟩

end JainFirst.Unconditional.SelectedEndJets
