module

public import JainFirst.Unconditional.SelectedSection.Main
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationOrbit

/-!
# Fit of the retained section against its consumers (part D)

Each statement below is about the **retained** object `selectedSection G φ P hw hs u` (or any
`CompletedPhysicalSection`), not about a freshly chosen chart.

* Proved node `mixed-index--physical-section` (`MixedStageCompatibleCoreSpatialSectionOn`,
  MixedStageCompatibleCoreSpatialSection.lean:62): the retained tube, domain and coefficient
  smoothness witness the node's predicate for the retained frame and background
  (`CompletedPhysicalSection.spatialSectionOn`).
* `mixed-regularity--selected-fredholm` ("The linearization of each retained selected-stage
  physical section Cᵤ is Fredholm on its unchanged weight-δ domain"): `selectedSection_fredholm`.
  This is that action's claim; it is available here because the retained section is chosen among
  the realized sections of `MixedStageCompatibleCoreFredholmAt`. The compatible-core statement
  itself is witnessed by exactly the retained data (`CompletedPhysicalSection.fredholmAt`).
* `mixed-regularity--represented-translation-jet`: the translation-orbit theorem
  `exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets`
  (MixedStageCompatibleCoreTranslationOrbit.lean:56) applies to the retained frame, tube,
  background, domain and coefficient maps; its remaining premises are the nonstationarity of `u`
  and the all-order end jets `hEnd` at a rate above `δ` (the claim of the open action
  `mixed-regularity--selected-end-jets`, not of this action). The orbit lies in the retained
  domain and is killed by the retained linearization (`selectedSection_translationOrbit`).
* `mixed-regularity--arbitrary-zero-recovery`, `--selected-actual-weighted-inverse`: the retained
  chart is a `StripSectionChart` with `SectionRealized`, its centre `0` lies in the smooth core,
  maps to `u.map` and is a zero of the section (`CompletedPhysicalSection.chart_centre`): the shape
  `∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0` of `PairIndexParityAcceptance`
  (NativeInterface/V2/Strips.lean:192).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CompletedPhysicalSection

variable {G φ}

/-- Proved node `mixed-index--physical-section`: the retained data witness its predicate for the
retained frame `Fᵤ` and the retained background. -/
theorem spatialSectionOn {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    MixedStageCompatibleCoreSpatialSectionOn G φ axes u C.frame δ C.background :=
  ⟨C.tube, C.domain, C.domain_open, C.principal_smooth, C.residual_smooth, C.background_mem,
    C.compactTube_eq, C.map_zero, C.ends_fixed, C.realized, C.hasFDerivAt⟩

/-- The compatible-core Fredholm statement is witnessed by exactly the retained frame, background,
tube, domain and coefficient maps, once the retained derivative is Fredholm of the round index. -/
theorem fredholmAt {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hC : C.FredholmRound) :
    MixedStageCompatibleCoreFredholmAt G φ axes u δ :=
  ⟨C.frame, C.background, C.background_eq, C.tube, C.domain, C.domain_open, C.principal_smooth,
    C.residual_smooth, C.background_mem, C.compactTube_eq, C.map_zero, C.realized, C.hasFDerivAt,
    hC.1, hC.2.1, hC.2.2⟩

/-- The centre of the retained chart is in its smooth core, is the original strip, and is a zero
of the retained section. -/
theorem chart_centre {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    0 ∈ C.chart.core ∧ C.chart.map 0 = u.map ∧ C.chart.sectionMap 0 = 0 :=
  ⟨C.tube.zero_mem_core, C.map_zero,
    C.tube.spatialSection_zero C.background C.domain C.domain_open _ _
      C.principal_smooth C.residual_smooth⟩

/-- Consumer `mixed-regularity--represented-translation-jet`: the translation-orbit theorem applied
to the retained frame, tube, background and coefficient maps. The orbit is in the retained domain,
its jet is the physical longitudinal vector in the retained tube frame at the centre, and the
retained linearization kills it. Premises other than the retained data: the height Hamiltonian,
nonstationarity and the all-order end jets `hEnd` (action `mixed-regularity--selected-end-jets`). -/
theorem translationOrbit {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) (hu : u.Nonstationary)
    {rate : ℝ} (hrate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then o else i).val (chordParameter z.2))) Floer.closedStrip (s, t)‖ ≤
        K * Real.exp (-rate * |s|)) :
    ∃ (orbit : StripW1p δ C.planes 4) (slice : StripW1p δ C.planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[(volume : Measure Point).restrict Floer.openStrip]
        stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 ∧ C.linearization orbit = 0 :=
  exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets G φ axes u C.frame hH hu
    hrate hEnd C.tube C.compactTube_eq C.background C.domain C.domain_open C.background_mem
    C.background_eq C.principal_smooth C.residual_smooth

end CompletedPhysicalSection

/-- Consumer `mixed-regularity--selected-fredholm` (its claim): the linearization of the retained
section is Fredholm on its unchanged weight-`δ` domain, with the index of the constant round
model on the same planes. -/
theorem selectedSection_fredholm {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).FredholmRound :=
  Classical.choose_spec (exists_selectedSection G φ P hw hs u)

/-- Proved node `mixed-index--physical-section` for the retained section of a member. -/
theorem selectedSection_spatialSectionOn {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    MixedStageCompatibleCoreSpatialSectionOn G φ a u (selectedSection G φ P hw hs u).frame δ
      (selectedSection G φ P hw hs u).background :=
  (selectedSection G φ P hw hs u).spatialSectionOn

/-- Consumer `mixed-regularity--represented-translation-jet` at a height stage of a member: the
height Hamiltonian is the field `height` of the class; nonstationarity and `hEnd` remain. -/
theorem selectedSection_translationOrbit {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) (hu : u.Nonstationary) {rate : ℝ} (hrate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      (if out then x ≤ -R else R ≤ x) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then o else i).val (chordParameter z.2))) Floer.closedStrip (x, t)‖ ≤
        K * Real.exp (-rate * |x|)) :
    ∃ (orbit : StripW1p δ (selectedSection G φ P hw hs.1 u).planes 4)
      (slice : StripW1p δ (selectedSection G φ P hw hs.1 u).planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[(volume : Measure Point).restrict Floer.openStrip]
        stripJet δ (fun z ↦ ((selectedSection G φ P hw hs.1 u).tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 ∧ (selectedSection G φ P hw hs.1 u).linearization orbit = 0 :=
  (selectedSection G φ P hw hs.1 u).translationOrbit (P.height s hs) hu hrate hEnd

end JainFirst.Unconditional.SelectedSection
