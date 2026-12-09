module

public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineAmbientHamiltonian
public import JainFirst.Pairwise.TrineGlobalStrips

/-!
# Fit of the selected weight against its consumers

For a member `P` and a weight `δ` with `StageWeight G φ P δ` (every weight below the cap, in
particular the weight returned by the local selector at that cap):

* `mixed-regularity--selected-physical-section` / `--selected-fredholm`: every actual strip of a
  height stage has `MixedStageCompatibleCoreFredholmAt G φ a u δ`, and the section theorem
  `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground` receives its premises `hH`
  (field `height`) and `0 < δ` for the same `δ`;
* `mixed-regularity--selected-end-jets`: every actual strip of a height stage has, at a single rate
  strictly above `δ` and in charts centred at its two end chords chosen before the strip, the C¹
  decay that is the premise `hC1` (with `0 ≤ C`) of `exists_autonomous_tail_allOrders_exp`;
* base stage: the selector shape with its first conclusion `PairRegularityAcceptance` of the local
  datum is retained at the same `δ` (per factor).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology BoundedContinuousFunction

namespace JainFirst.Unconditional.SelectedWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Consumer `selected-fredholm` / `selected-physical-section`: the realized Fredholm section of
the compatible-core theorem at the retained `δ`, for every actual strip of a height stage. -/
theorem stageWeight_fredholmAt {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : HeightStage G s)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    MixedStageCompatibleCoreFredholmAt G φ a u δ :=
  (hw.2.1 s hs i o).2 u

/-- Consumer `selected-physical-section` with `mixed-index--physical-section`: the section theorem
applies to every actual strip of a height stage at the retained `δ`; `hH` is the field `height` and
`0 < δ` is part of `StageWeight`. The theorem's other inputs (the transport `T`, a bounded
background equal to the true jets and a compact feature set containing its range) are to be
constructed by that action; they are exactly the remaining binders of the partial application. -/
example {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)) :=
  exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground G φ a u T
    (P.height s hs) δ hw.1

/-- Consumer `selected-end-jets`: one rate strictly above `δ`, and at each end of the chord pair
`(i, o)` one chart centred at the end chord, chosen before the strip, in which every actual strip
from `i` to `o` (straightened by the actual flow) has C¹ decay at that rate: the premise `hC1` of
`exists_autonomous_tail_allOrders_exp` with `0 ≤ C` (positive tail `atTop` at the input). -/
theorem stageWeight_endDecay {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : HeightStage G s)
    (i o : mixedStageChord G (P.data s) s) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧
      (∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
        i.val chordStart ∈ ψ.source ∧ ψ (i.val chordStart) = 0 ∧
        ∀ u : Strip (P.data s) i o, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ t ∈ Width,
          ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤
            C * Real.exp (-rate * |x|)) ∧
      (∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
        o.val chordStart ∈ ψ.source ∧ ψ (o.val chordStart) = 0 ∧
        ∀ u : Strip (P.data s) i o, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atBot, ∀ t ∈ Width,
          ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤
            C * Real.exp (-rate * |x|)) := by
  obtain ⟨⟨hi, ho⟩, -⟩ := hw.2.1 s hs i o
  obtain ⟨γi, hγi, hDi⟩ := hi.2.2
  obtain ⟨γo, hγo, hDo⟩ := ho.2.2
  have hδ := hw.1
  set rate := (δ + min γi γo) / 2 with hrate
  have hlt : δ < min γi γo := lt_min hγi hγo
  have h₁ : δ < rate := by rw [hrate]; linarith
  have h₂ : rate < min γi γo := by rw [hrate]; linarith
  have hri : rate < γi := h₂.trans_le (min_le_left _ _)
  have hro : rate < γo := h₂.trans_le (min_le_right _ _)
  have hr : 0 < rate := hδ.trans h₁
  refine ⟨rate, hr, h₁, ?_, ?_⟩
  · obtain ⟨ψ, hx, hz, hb⟩ := hDi false
    refine ⟨ψ, hx, hz, fun u ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hb o u rate hr hri
    exact ⟨C, hC.le, hev.mono fun _ h t ht ↦ (h t ht).2⟩
  · obtain ⟨ψ, hx, hz, hb⟩ := hDo true
    refine ⟨ψ, hx, hz, fun u ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hb i u rate hr hro
    exact ⟨C, hC.le, hev.mono fun _ h t ht ↦ (h t ht).2⟩

/-- Base stage: with the local selector in the shape of its first conclusion
(`PairRegularityAcceptance` of the local datum, TrineKleinHilbertHeightSourceGluing.lean:50),
the order of choices returns one `δ` below the cap that is accepted by the local packet (per
factor) and is the weight of every member at its height and full stages. With the selector's full
conclusion as `R` (`SelectedWeightOrder`), all of its other conclusions are retained as well. -/
example {a : D → Vec3} (ha : GenericHeightAxes G φ a) {εL : ℝ}
    (hsel : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
        (aL : JainFirst.Analysis.HilbertParameters),
        ∃ gap : HamiltonianChord (F.data aL) TrineAmbient.globalTrine
            TrineAmbient.globalEquators → ℝ,
          PairRegularityAcceptance (F.data aL) TrineAmbient.ambientForm_nondegenerate
            (TrineAmbient.trineArcBrane false) (TrineAmbient.trineArcBrane true) 4 δ
            (chordFlow (F.data aL) 0) gap) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
        (aL : JainFirst.Analysis.HilbertParameters),
        (∃ gap : HamiltonianChord (F.data aL) TrineAmbient.globalTrine
            TrineAmbient.globalEquators → ℝ,
          PairRegularityAcceptance (F.data aL) TrineAmbient.ambientForm_nondegenerate
            (TrineAmbient.trineArcBrane false) (TrineAmbient.trineArcBrane true) 4 δ
            (chordFlow (F.data aL) 0) gap) ∧
        ∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ := by
  obtain ⟨ε, hcap, hord⟩ := selectedWeightOrder G φ a ha
  obtain ⟨_, _, δ, hδ, hδε, F, aL, hR, hP⟩ := hord (fun _ δ F aL ↦
    ∃ gap : HamiltonianChord (F.data aL) TrineAmbient.globalTrine
        TrineAmbient.globalEquators → ℝ,
      PairRegularityAcceptance (F.data aL) TrineAmbient.ambientForm_nondegenerate
        (TrineAmbient.trineArcBrane false) (TrineAmbient.trineArcBrane true) 4 δ
        (chordFlow (F.data aL) 0) gap) hsel
  exact ⟨ε, hcap.1, δ, hδ, hδε, F, aL, hR, hP⟩

end JainFirst.Unconditional.SelectedWeight
