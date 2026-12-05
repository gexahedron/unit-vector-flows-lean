module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection
public import JainFirst.Pairwise.NativeSelectedStageDiscConservation

/-!
# Integral classes of the required ordinary limits

The geometric alternatives already constructed by the energy action conserve
the full original integral relative class on their exact final subsequence.
The nonconcentrating alternative uses the original finite selected-chain
excision. The disc alternative uses the proved body, node and neck of its
same physical witness, including both full tails, to excise its actual disc.

The final constructor supplies energy and class conservation together; no
bubble, node, neck, body, class identity or mass identity is supplied.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageLowDimConservation

open Floer Floer.V4 StripCompactness NativeInterface.V2 GraphCoefficients
open NativeSelectedStageFirstDisc
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The original labelled integral disc class, or zero when no disc occurs.
The upper and lower boundaries and their orientations remain distinct. -/
def optionalDiscClass {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E} :
    Option (SelectedBoundaryDisc G datum stage) →
      PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage stage))
  | none => 0
  | some b => stageBoundaryDiscClass G stage b.upper b.disc.val.relClass

/-- Every geometrically realized alternative has its full integral class
sum. The disc is the same one as in the actual first-bubble witness; the
class equality is on `σ ∘ w.sub`, while the nonconcentrating case keeps `σ`. -/
theorem selectedDiscAlternative_integral_class
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output} {A : ℝ}
    (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    {τ : ℕ → ℕ} {b : Option (SelectedBoundaryDisc G (P.data stage) stage)}
    (hAlternative : SelectedDiscAlternative G φ p τ b) :
    ∀ᶠ n in atTop, (u (σ (τ n))).polygonClass =
      (∑ i, (p i).strip.polygonClass) + optionalDiscClass G b := by
  cases b with
  | none =>
    obtain ⟨rfl, hZ⟩ := hAlternative
    have hClass := (ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ).2
    simpa only [optionalDiscClass, add_zero, id_eq] using hClass
  | some b =>
    obtain ⟨hN, i, C, hσ, _, hp, w, hτ, _, hd, _, _, _⟩ := hAlternative
    subst N
    have hClassAt : (p i).strip.polygonClass = 0 := by
      have hMap : (p i).strip.map = C.principalStrip.map := hp.symm
      exact ((p i).strip.polygonClass_eq_of_map_eq C.principalStrip hMap).trans
        C.principalStrip_polygonClass_zero
    have hSum : (∑ j, (p j).strip.polygonClass) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hji : j = i := Subsingleton.elim _ _
      exact (congrArg (fun q : Fin 1 ↦ (p q).strip.polygonClass) hji).trans hClassAt
    have hClass := C.physicalFirstDisc_source_class G φ P w b.disc hd
    simpa only [hσ, hτ, hSum, optionalDiscClass, zero_add] using hClass

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- A single constructed final selection conserves both total original
energy and the full signed integral class for every required proper-stage
index-one or index-two sequence. Its profiles are exactly the restrictions
of the supplied ordered profiles, with the original datum, positive weight,
regularity, full chord ends and all chart jets unchanged. -/
theorem ordinaryStage_lowDim_selected_conservation
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (k : ℤ) (hkLow : k = 1 ∨ k = 2)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ) (b : Option (SelectedBoundaryDisc G (P.data stage) stage)),
      SelectedDiscAlternative G φ p τ b ∧
      OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u (σ ∘ τ)
        (fun i ↦ c i ∘ τ)
        (fun i ↦ (restrictedProfiles G p hτ i).concentration)
        (fun i ↦ (restrictedProfiles G p hτ i).strip.complexMap) ∧
      (b ≠ none → k = 2) ∧
      (∀ n, (u n).energy = (∑ i, (p i).strip.energy) + optionalDiscEnergy G b) ∧
      Tendsto (fun n ↦ (u (σ (τ n))).energy) atTop
        (𝓝 ((∑ i, (p i).strip.energy) + optionalDiscEnergy G b)) ∧
      ∀ᶠ n in atTop, (u (σ (τ n))).polygonClass =
        (∑ i, (p i).strip.polygonClass) + optionalDiscClass G b := by
  obtain ⟨τ, hτ, b, hAlternative, hOrdered, hTwo, hEnergy, hLimit⟩ :=
    ordinaryStage_lowDim_selected_energy G φ P hw hRegular hs u k hkLow hk hχ p hLevels
  have hA (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)).le
  exact ⟨τ, hτ, b, hAlternative, hOrdered, hTwo, hEnergy, hLimit,
    selectedDiscAlternative_integral_class G φ P hA p hLevels hAlternative⟩

/-- **Integral-class action.** The same ordinary ordered selection
constructs its final geometric limit and eventual original integral class
sum, with no supplied bubble or conservation assumption. -/
theorem ordinaryStage_lowDim_selected_class
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (k : ℤ) (hkLow : k = 1 ∨ k = 2)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ) (b : Option (SelectedBoundaryDisc G (P.data stage) stage)),
      SelectedDiscAlternative G φ p τ b ∧
      OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u (σ ∘ τ)
        (fun i ↦ c i ∘ τ)
        (fun i ↦ (restrictedProfiles G p hτ i).concentration)
        (fun i ↦ (restrictedProfiles G p hτ i).strip.complexMap) ∧
      ∀ᶠ n in atTop, (u (σ (τ n))).polygonClass =
        (∑ i, (p i).strip.polygonClass) + optionalDiscClass G b := by
  obtain ⟨τ, hτ, b, hAlternative, hOrdered, _, _, _, hClass⟩ :=
    ordinaryStage_lowDim_selected_conservation G φ P hw hRegular hs u k hkLow hk hχ p hLevels
  exact ⟨τ, hτ, b, hAlternative, hOrdered, hClass⟩

end JainFirst.Pairwise.NativeSelectedStageLowDimConservation
