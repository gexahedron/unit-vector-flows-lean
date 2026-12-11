module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking
public import JainFirst.Pairwise.NativeAllStageRetainedConservation
import all JainFirst.Floer.StripTopologyCore

/-!

Recovered from `46f2574f762ab1a9e8383428955e9bc66b640f3f`, retaining the original
same-profile proof and replacing its historical selection-record interface.
# Independently expanded original local-S breaking contract

This consumer was written separately from the implementation. Its conclusion
uses the original `BrokenStrip` and `StripConvergesWithoutBubbles` definitions
and explicitly exposes the same full profile chords, physical maps, energies,
classes and centres. The actual certified full indices are on the returned
broken-strip levels at the unchanged packet weight. No target property is an
input, and the original selected family may initially have any finite length.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeBaseStage NativeBaseStageRetained NativeBaseStageLimiting
  NativeBaseStageRelativeEnergyMaslov NativeAllStageRetainedConservation
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

/-- The original action, expanded independently of the new result record. -/
theorem original_action_expanded
    (K : RetainedInput ε hε hπ)
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hσ : StrictMono σ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N)
      (T : ∀ i, StripProductTransport (trineSpatialIndexedMap (b.level i).map)),
      1 ≤ b.length ∧ b.length ≤ 2 ∧
      (∀ n, (u n).energy = (u 0).energy) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧ b.energy = (u 0).energy ∧
      (∀ i, b.chord i.succ = (p (Fin.cast hLength i)).input) ∧
      (∀ i, b.chord i.castSucc = (p (Fin.cast hLength i)).output) ∧
      (∀ i, (b.level i).map = (p (Fin.cast hLength i)).strip.map) ∧
      (∀ i, (b.level i).energy = (p (Fin.cast hLength i)).strip.energy) ∧
      (∀ i, (b.level i).polygonClass = (p (Fin.cast hLength i)).strip.polygonClass) ∧
      (∀ i j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (b.level i).map) j) ((T i).coords j).matrix) ∧
      (b.length = 1 → ∀ i, TrineSpatialSectionHasIndex (b.level i) (T i) K.weight 2) ∧
      (b.length = 2 → ∀ i,
        TrineSpatialSectionHasIndex (b.level i) (T i) K.weight 1 ∧
        IsOpen ({(stripPoint (K.family.data K.parameter) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) ∧
      (∀ i,
        let f := fun n (z : ℝ × ℝ) ↦
          stripMap (u (σ n)).map (z.1 + c (Fin.cast hLength i) n, z.2)
        let g := stripMap (b.level i).map
        TendstoLocallyUniformlyOn f g atTop Floer.closedStrip ∧
          ∀ x (s : Set (ℝ × ℝ)), IsCompact s →
            s ⊆ Floer.closedStrip ∩ g ⁻¹' (extChartAt I₃ x).source → ∀ k,
            TendstoUniformlyOn
              (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ f n) Floer.closedStrip)
              (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ g) Floer.closedStrip) atTop s) ∧
      (∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (b.level i).polygonClass) := by
  obtain ⟨B⟩ := exists_selectedBreaking K u hSourceIndex σ c p hσ hOrder hSmall hZ
  refine ⟨B.toBrokenStrip, rfl, B.transport, B.length_pos, B.length_le_two,
    B.source_energy, B.converges, B.energy_eq, B.profile_input, B.profile_output,
    B.original_map, B.original_energy, B.original_class, B.certified,
    (fun hOne i ↦ B.full_index_two_of_one hOne i),
    (fun hTwo i ↦ ⟨B.full_index_one_of_two hTwo i, B.isolated hTwo i⟩),
    B.smooth_at_centres, B.class_conservation⟩

/-- The older common selector supplies this exact fixed input in the kernel.
Every original graph/base witness is returned unchanged. The subtype equality
records the literal returned family, parameter, rate, weight, packet, local
system, relative law and acceptance/off-centre proofs; no second packet or
extra compactness cap is selected. -/
theorem original_selector_retains_fixed_input
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hεL : 0 < εL) (hπL : εL < Real.pi) (β : ℝ), 0 < β →
        ∃ (rate : ℝ) (hRate : 0 < rate) (δ : ℝ) (hδ : 0 < δ), δ < cap ∧ δ < β ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
            (hPacket : OriginalLocalPacket εL hεL hπL rate δ F aL)
            (S : LocalIndexSystem (F.data aL) δ)
            (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ),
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
                (∀ (P : OrdinaryStageFamily G φ axes F aL)
                  (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                  baseIndex G φ P S u =
                    let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
                    (fderiv ℝ Q.chart.sectionMap Q.center).index) ∧
                Nonempty { K : RetainedInput εL hεL hπL // K = {
                  family := F, parameter := aL, rate := rate, rate_pos := hRate,
                  weight := δ, weight_pos := hδ, packet := hPacket, localSystem := S,
                  relative := hRelative, gap := gap, acceptance := hAcc, offCenter := hOff } } := by
  obtain ⟨cap, hCap, hSelect⟩ :=
    selectedWeightOrder_with_originalPacket_retainedIndex G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro εL hεL hπL β hβ
  obtain ⟨rate, hRate, δ, hδ, hδCap, hδβ, F, aL, hPacket, S,
      hRelative, hBase, hWeight, hND, hNative, hRegular, gap, hAcc, hOff, hIndex⟩ :=
    hSelect hεL hπL β hβ
  refine ⟨rate, hRate, δ, hδ, hδCap, hδβ, F, aL, hPacket, S, hRelative,
    hBase, hWeight, hND, hNative, hRegular, gap, hAcc, hOff, hIndex, ?_⟩
  exact ⟨⟨{
    family := F, parameter := aL, rate := rate, rate_pos := hRate,
    weight := δ, weight_pos := hδ, packet := hPacket, localSystem := S,
    relative := hRelative, gap := gap, acceptance := hAcc, offCenter := hOff }, rfl⟩⟩

end JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check

/-- info: 'JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check.original_action_expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check.original_action_expanded
