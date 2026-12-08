module

public import JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex
public import JainFirst.Pairwise.NativeAllStageLowDimConservationSelection
public import JainFirst.Pairwise.NativeBaseStageLimitingSelection

/-!
# Conservation at the original retained section indices

At the base stage the required index is the derivative index of the named
`retainedBaseProductChoice` built from the original packet's acceptance and
off-centre witnesses. At every proper stage it is the unchanged retained
selected-section index. The numerical comparison with the limiting index
therefore applies to the actual index-one and index-two source sequences.

The comparison changes no chart, strip, weight, profile or subsequence. It
does not identify the limiting section with the retained regular product.
The full energy and signed-class conclusions come from the same existing
conservation witness, including its optional actual boundary disc.

The final initial-selector theorem retains the universal relative-chain
law before the one original packet selection. Its cap is intersected with
the caller's arbitrary positive cap before choosing the datum or weight;
no later weight reduction or second packet selector is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeAllStageRetainedConservation

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients TrineAmbient
open NativeBaseStage NativeBaseStageRetained NativeBaseStageLimiting
  NativeBaseStageRelativeEnergyMaslov
open NativeAllStageLowDimConservation NativeSelectedStageLowDimConservation
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ)
  {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
  (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
  (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : Strip (F.data aL) input output),
    u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))

/-- The native full index used by the original ordinary consumers. The
base operator is the same named retained product used by regularity and
isolation; proper stages retain their existing selected sections. -/
def requiredAllStageIndex {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) : ℤ := by
  by_cases hs : stage = ∅
  · subst stage
    let Q := retainedBaseProductChoice G φ F aL P hAcc hOff input output u
    exact (fderiv ℝ Q.chart.sectionMap Q.center).index
  · exact (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index

/-- The base branch reads the literal retained product and its centre. -/
@[simp] theorem requiredAllStageIndex_base
    {input output : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) input output) :
    requiredAllStageIndex G φ P hw hAcc hOff u =
      let Q := retainedBaseProductChoice G φ F aL P hAcc hOff input output u
      (fderiv ℝ Q.chart.sectionMap Q.center).index := by
  simp [requiredAllStageIndex]

/-- Proper-stage indices are unchanged, including their selected chart. -/
theorem requiredAllStageIndex_proper {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) :
    requiredAllStageIndex G φ P hw hAcc hOff u =
      (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index := by
  simp [requiredAllStageIndex, hs]

/-- The conservation integer equals the required native derivative index
at every stage. Only a numerical equality is asserted at the base. -/
theorem retainedAllStageIndex_eq_requiredAllStageIndex
    (S : LocalIndexSystem (F.data aL) δ)
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {stage : Finset E} {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) :
    retainedAllStageIndex G φ P hw S u = requiredAllStageIndex G φ P hw hAcc hOff u := by
  by_cases hs : stage = ∅
  · subst stage
    rw [retainedAllStageIndex_base, requiredAllStageIndex_base]
    exact baseIndex_eq_retainedProductChoice_index_of_originalLocalPacket
      G φ P S hPacket hRelative
      (retainedBaseProductChoice G φ F aL P hAcc hOff input output u)
  · rw [retainedAllStageIndex_proper G φ P hw S hs,
      requiredAllStageIndex_proper G φ P hw hAcc hOff hs]

/-- Consume supplied ordered profiles at the actual required full index
one or two. Energy, signed class, original profiles, restricted centres,
all chart jets and the optional actual disc share one final witness. -/
theorem allStage_lowDim_selected_conservation_of_requiredIndex
    (S : LocalIndexSystem (F.data aL) δ)
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (k : ℤ) (hkLow : k = 1 ∨ k = 2)
    (hk : ∀ n, requiredAllStageIndex G φ P hw hAcc hOff (u n) = k)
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
  apply NativeAllStageLowDimConservation.allStage_lowDim_selected_conservation
    G φ P hw S hRegular u k hkLow _ hχ p hLevels
  intro n
  exact (retainedAllStageIndex_eq_requiredAllStageIndex
    G φ P hw hAcc hOff S hPacket hRelative (u n)).trans (hk n)

/-- Construct the ordered original profiles and their conserved limit for
every required native index-one/index-two sequence. The single cost and
energy bound still precede the stage, full chords and source sequence. -/
theorem allStage_lowDim_conservation_of_requiredIndex
    (S : LocalIndexSystem (F.data aL) δ)
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hRegular : RetainedRegular G φ P hw) (k : ℤ) (hkLow : k = 1 ∨ k = 2) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (stage : Finset E) (input output : mixedStageChord G (P.data stage) stage)
        (u : ℕ → Strip (P.data stage) input output),
        (∀ n, requiredAllStageIndex G φ P hw hAcc hOff (u n) = k) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
          (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
          (τ : ℕ → ℕ) (hτ : StrictMono τ)
          (b : Option (SelectedBoundaryDisc G (P.data stage) stage)),
          (N : ℝ) * χ ≤ B ∧
          OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
            (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) ∧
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
  obtain ⟨χ, hχ, B, hB, hConserve⟩ :=
    NativeAllStageLowDimConservation.allStage_lowDim_conservation G φ P hw S hRegular k hkLow
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro stage input output u hk
  apply hConserve stage input output u
  intro n
  exact (retainedAllStageIndex_eq_requiredAllStageIndex
    G φ P hw hAcc hOff S hPacket hRelative (u n)).trans (hk n)

/-- One initial packet selection retains the universal relative-chain law,
the limiting system and every existing original-packet conclusion. The
packet's own acceptance and off-centre witnesses name the shared product
whose index is calibrated for every base strip of every ordinary member. -/
theorem selectedWeightOrder_with_originalPacket_retainedIndex
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) (β : ℝ), 0 < β →
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧ δ < β ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            ∃ S : LocalIndexSystem (F.data aL) δ,
              LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
              (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
              (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
              (∀ P : OrdinaryStageFamily G φ axes F aL,
                NondegeneratePair
                  (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                  (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                  (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                  (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅)
                  (chordFlow (P.data ∅) 0)) ∧
              BaseStageNativeAdmissible G φ axes F aL δ ∧
              (∀ (P : OrdinaryStageFamily G φ axes F aL)
                (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
                  C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
                    (nativeStageBrane ∅) ∧
                  ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
                    HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
                    Surjective (fderiv ℝ C.sectionMap b)) ∧
              ∃ (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
                (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
                  (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
                (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
                  (u : Strip (F.data aL) input output),
                  u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)),
                ∀ (P : OrdinaryStageFamily G φ axes F aL)
                  (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                  baseIndex G φ P S u =
                    let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
                    (fderiv ℝ Q.chart.sectionMap Q.center).index := by
  obtain ⟨cap, hCap, hSelect⟩ :=
    selectedWeightOrder_with_originalPacket_limitingIndex G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro εL hε hπ β hβ
  obtain ⟨κR, hκR, hRelative⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index εL hε hπ
  obtain ⟨rate, hRate, δ, hδ, hδCap, hδSmall, F, aL, hPacket, hSystem,
      hBase, hWeight, hND, hNative, hRegular⟩ :=
    hSelect hε hπ (min κR β) (lt_min hκR hβ)
  obtain ⟨S⟩ := hSystem
  have hRelativeAt : LocalRelativeChainEnergyIndexAt (F.data aL) δ :=
    hRelative (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ
      (hδSmall.trans_le (min_le_left _ _))
  obtain ⟨gap, hAcc, hOff⟩ :=
    originalLocalPacket_nativeFields εL hε hπ rate δ F aL hPacket
  refine ⟨rate, hRate, δ, hδ, hδCap, hδSmall.trans_le (min_le_right _ _),
    F, aL, hPacket, S, hRelativeAt, hBase, hWeight, hND, hNative, hRegular,
    gap, hAcc, hOff, ?_⟩
  intro P i o u
  exact baseIndex_eq_retainedProductChoice_index_of_originalLocalPacket
    G φ P S hPacket hRelativeAt (retainedBaseProductChoice G φ F aL P hAcc hOff i o u)

end JainFirst.Pairwise.NativeAllStageRetainedConservation
