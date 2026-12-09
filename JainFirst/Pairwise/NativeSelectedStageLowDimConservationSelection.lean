module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
public import JainFirst.Pairwise.NativeSelectedStageCompactnessConcentration

/-!
# Total original energy of the required ordinary limits

Every supplied original ordered selection of retained index one or two has
one of two constructed outcomes. Either it has no concentration and keeps
the whole selected subsequence, or its only principal level is stationary
and a physical first-disc extraction carries all the remaining energy.

The optional disc below is an actual map on the original boundary with the
original frozen structure. Its geometric witness contains no energy or class
conservation hypothesis. In the disc case the final source is explicitly
`u ∘ (σ ∘ w.sub)`; the principal maps, ends and centres are only restricted.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageLowDimConservation

open Floer Floer.V4 StripCompactness NativeInterface.V2 GraphCoefficients
open NativeSelectedStageFirstDisc NativeSelectedStageChainFredholm NativeSelectedStageCompactness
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

/-- A boundary-labelled holomorphic disc for the original stage datum. -/
structure SelectedBoundaryDisc (datum : StripData (sphereProductForm (Dart E)))
    (stage : Finset E) where
  upper : Bool
  disc : HolomorphicDisc (sphereProductModel (Dart E))
    (if upper then edgeStage stage else G.vertexConstraint)
    (datum.complexStructure.freezeSmooth (if upper then 1 else 0))

/-- The actual area of the retained disc, or zero when there is no disc. -/
def optionalDiscEnergy {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E} :
    Option (SelectedBoundaryDisc G datum stage) → ℝ
  | none => 0
  | some b => b.disc.val.area (sphereProductForm (Dart E))

/-- The geometric alternatives for the same selected principal family.
The concentrating alternative records the actual physical first-bubble
witness and its exact further subsequence. No integral-class or total-energy
conservation conclusion is a field of this proposition. -/
def SelectedDiscAlternative
    {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G datum stage}
    {u : ℕ → Strip datum input output} {N : ℕ}
    {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (τ : ℕ → ℕ) : Option (SelectedBoundaryDisc G datum stage) → Prop
  | none => τ = id ∧ ∀ i, (p i).concentration = ∅
  | some b => N = 1 ∧ ∃ (i : Fin N) (C : CriticalBoundaryProfile G u),
      C.subsequence = σ ∧ C.shift = c i ∧ C.profile.strip.map = (p i).strip.map ∧
      ∃ (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
          b.upper C.point (2 * Real.pi)),
        τ = w.sub ∧ C.point.im = (if b.upper then 1 else 0) ∧
        w.component = Sum.inr b.disc ∧ b.disc.val.Nonconstant ∧
        b.disc.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
        nativeSelectedStageBoundaryMaslov G φ stage b.upper
          (firstDiscClass G (datum := datum) stage b.upper b.disc) = 2

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- **Energy action.** For every original proper-stage index-one or
index-two selection, construct all its energy-bearing components on one
explicit final subsequence. All original source energies equal the sum of
the unchanged principal energies and the actual optional disc area.

The bubble-free case has `τ = id`; a disc case has `τ = w.sub` for its
constructed physical witness. The same ordered profiles retain their complete
equation and all-chart-jet convergence after this literal restriction. -/
theorem ordinaryStage_lowDim_selected_energy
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
        (𝓝 ((∑ i, (p i).strip.energy) + optionalDiscEnergy G b)) := by
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  have hA (n : ℕ) : (u n).energy ≤ (u 0).energy := (hEnergy n).le
  by_cases hZ : ∀ i, (p i).concentration = ∅
  · obtain ⟨hLimit, _⟩ := ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
    have hConstant : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop
        (𝓝 (∑ i, (p i).strip.energy)) := by
      simpa only [hEnergy] using hLimit
    have hTotal : (u 0).energy = ∑ i, (p i).strip.energy :=
      tendsto_nhds_unique tendsto_const_nhds hConstant
    refine ⟨id, strictMono_id, none, ⟨rfl, hZ⟩,
      orderedSelection_restrict G p hLevels strictMono_id, ?_, ?_, ?_⟩
    · exact fun h ↦ (h rfl).elim
    · intro n
      simpa only [optionalDiscEnergy, add_zero] using (hEnergy n).trans hTotal
    · simpa only [optionalDiscEnergy, add_zero, id_eq] using hLimit
  have hConcentration : ∃ i, (p i).concentration.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp hZ
    exact ⟨i, Finset.nonempty_iff_ne_empty.mpr hi⟩
  cases N with
  | zero =>
    obtain ⟨i, _⟩ := hConcentration
    exact i.elim0
  | succ N =>
    have hNative := nativeSelection_of_ordered G p hLevels
    have hTwo : k = 2 := by
      rcases hkLow with hOne | hTwo
      · obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
          (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
        have hIndex : (selectedSection G φ P hw hs (u 0)).linearization.index = 1 := by
          have hD : fderiv ℝ (selectedSection G φ P hw hs (u 0)).chart.sectionMap 0 =
              (selectedSection G φ P hw hs (u 0)).linearization :=
            (selectedSection G φ P hw hs (u 0)).hasFDerivAt.fderiv
          have h := hk 0
          rw [hD] at h
          exact h.trans hOne
        have hEmpty := (ordinaryStage_indexOne_selected_profiles_singleton G φ P hw hRegular hs
          (u 0) hIndex hχ p (fun n ↦ hA (σ n)) hLevels.2.1.1 hOut hMatch hIn).1
        obtain ⟨i, hi⟩ := hConcentration
        rw [(hEmpty i).1] at hi
        exact (Finset.not_nonempty_empty hi).elim
      · exact hTwo
    subst k
    obtain ⟨hN, _, hSource, z, _, _, _, _, hZero, _⟩ :=
      ordinaryStage_indexTwo_sequence_selected_profiles_critical G φ P hw hRegular hs
        u hk hχ p hNative hConcentration
    subst N
    obtain ⟨C, hσ, hc, hp⟩ := criticalBoundaryProfile_of_selected G φ P hw hRegular hs
      u hk hχ p hNative hConcentration
    obtain ⟨upper, w, hPoint, d, hd, hNonconstant, hArea, hMaslov⟩ := C.exists_physicalFirstDisc φ
    let b : SelectedBoundaryDisc G (P.data stage) stage := ⟨upper, d⟩
    have hSum : (∑ i, (p i).strip.energy) = 0 :=
      (Fin.sum_univ_one (fun i : Fin 1 ↦ (p i).strip.energy)).trans hZero
    have hTotal (n : ℕ) : (u n).energy =
        (∑ i, (p i).strip.energy) + optionalDiscEnergy G (some b) := by
      simpa only [hSum, optionalDiscEnergy, b, hArea, zero_add] using hSource n
    refine ⟨w.sub, w.strictMono, some b, ?_,
      orderedSelection_restrict G p hLevels w.strictMono, fun _ ↦ rfl, hTotal, ?_⟩
    · exact ⟨rfl, 0, C, hσ, hc, hp, w, rfl, hPoint, hd, hNonconstant, hArea, hMaslov⟩
    · have hEq : (fun n ↦ (u (σ (w.sub n))).energy) =
          (fun _ : ℕ ↦ (∑ i, (p i).strip.energy) + optionalDiscEnergy G (some b)) :=
        funext fun n ↦ hTotal (σ (w.sub n))
      rw [hEq]
      exact tendsto_const_nhds

end JainFirst.Pairwise.NativeSelectedStageLowDimConservation
