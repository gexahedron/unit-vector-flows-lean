module

public import JainFirst.Pairwise.NativeAllStageRetainedConservation
public import JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness

/-!
# One original packet for ordinary compactness and local-S limits

The three datum-independent local-S caps are intersected before the sole
original packet call. The same F, aL and positive weight carry the complete
selected-chain and critical-alternative consumers, the relative-chain law,
and all original ordinary/base conclusions including the exact shared
base-product derivative-index attachment. No retained weight is shrunk.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeTrineCompactnessSelection

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients TrineAmbient TrineReindex
open NativeBaseStage NativeBaseStageRetained NativeBaseStageLimiting
  NativeBaseStageRelativeEnergyMaslov NativeAllStageRetainedConservation
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The selected-chain consumer at one fixed original datum and weight.
The supplied filled profiles, centres and selected subsequence are retained.
No new profile extraction or strict subdisc energy hypothesis is used. -/
def SelectedIndexTwoChainAt (D : StripData trineProductForm) (δ : ℝ) : Prop :=
  ∀ {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) {A χ : ℝ} {N : ℕ}
    (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ),
    0 < χ → (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
    (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T δ 2) →
    StrictMono σ → ((N + 1 : ℕ) : ℝ) * χ ≤ A →
    (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) →
    (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) →
    (∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) →
    (∀ i, (p i).concentration = ∅) →
    ∃ C : TrineHeightIndexedProfileChain u δ A 2,
      C.extraLevels = N ∧ C.subsequence = σ ∧ C.cost = χ ∧ C.extraLevels ≤ 1 ∧
      (C.extraLevels = 1 → ∀ i,
        IsOpen ({(stripPoint D (C.profile i).input (C.profile i).output
          ⟨(C.profile i).strip, C.nonstationary i⟩)} :
            Set (Floer.StripModuli (C.profile i).input (C.profile i).output)))

/-- The actual critical alternative at the same fixed datum and weight.
It constructs the smooth bubble-free chain or the original stationary
boundary-concentration profile; it does not supply a new regular datum. -/
def IndexTwoConcentrationAlternativeAt (D : StripData trineProductForm) (δ : ℝ) : Prop :=
  ∀ {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output),
    (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T δ 2) →
    (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) ∧
    ((∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
      StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
      1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy = (u 0).energy ∧
      (b.length = 2 → ∀ i,
        IsOpen ({(stripPoint D (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc))))) ∨
      Nonempty (TrineHeightCriticalBoundaryProfile u))

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- One initial choice satisfies every compactness cap and retains every
original ordinary/base conclusion. The local-S consumer laws are attached
to the same output packet; the base index uses exactly its named product.
The caller may impose any additional positive cap before this sole call. -/
theorem selectedWeightOrder_with_originalPacket_and_trineCompactness
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) (β : ℝ), 0 < β →
        ∃ chainCap > (0 : ℝ), ∃ criticalCap > (0 : ℝ), ∃ relativeCap > (0 : ℝ),
          ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ),
            δ < cap ∧ δ < β ∧ δ < chainCap ∧ δ < criticalCap ∧ δ < relativeCap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            SelectedIndexTwoChainAt (F.data aL) δ ∧
            IndexTwoConcentrationAlternativeAt (F.data aL) δ ∧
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
    selectedWeightOrder_with_originalPacket_retainedIndex G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro εL hε hπ β hβ
  obtain ⟨κC, hκC, hChain⟩ :=
    exists_trineHeight_family_uniform_selected_indexTwo_chain εL hε hπ
  obtain ⟨κA, hκA, hAlternative⟩ :=
    exists_trineHeight_family_uniform_indexTwo_concentration_alternative εL hε hπ
  obtain ⟨κR, hκR, hRelative⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index εL hε hπ
  obtain ⟨rate, hRate, δ, hδ, hδCap, hSmall, F, aL, hPacket, S,
      _hRelative, hBase, hWeight, hND, hNative, hRegular, gap, hAcc, hOff, hIndex⟩ :=
    hSelect hε hπ (min β (min κC (min κA κR)))
      (lt_min hβ (lt_min hκC (lt_min hκA hκR)))
  have hδβ := hSmall.trans_le (min_le_left _ _)
  have hδC := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδA := hSmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδR := hSmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨κC, hκC, κA, hκA, κR, hκR, rate, hRate, δ, hδ,
    hδCap, hδβ, hδC, hδA, hδR, F, aL, hPacket, ?_, ?_, S,
    ?_, hBase, hWeight, hND, hNative, hRegular, gap, hAcc, hOff, hIndex⟩
  · exact hChain (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδC hOff
  · exact hAlternative (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδA hOff
  · exact hRelative (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδR

end JainFirst.Pairwise.NativeTrineCompactnessSelection
