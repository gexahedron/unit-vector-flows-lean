module

public import JainFirst.Pairwise.NativeBaseStageRetainedProductChoice
public import JainFirst.Pairwise.NativeBaseStageRelativeStationaryIndex
public import JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment
import JainFirst.Native.StripAnalysis.StripPiFredholm
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Relative indices on the one common retained base product chart

The product choice used by native base regularity and isolation already
contains its factor charts, factor centres, tube radii and original graph
chart. There is no new choice of any of these in this module. Only
certified index witnesses are attached to the existing factor operators.
The graph chain calculation reads the very same `Q.chart` and `Q.center`
for each strip, with a choice Q made before the source and chain.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct

open Floer Floer.V4 GraphCoefficients OrdinaryStageBase NativeInterface.V2 TrineAmbient
open Unconditional.OrdinaryStage NativeBaseStage NativeSelectedStageChain
open NativeBaseStageRelativeEnergyMaslov NativeBaseStageRelativeIndexAttachment
open JainFirst.Native.StripAnalysis (fredholm_index_piMap)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedFactorExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The derivative at the already chosen local chart and centre has an
actual certified native index realization. No new local chart is chosen
by this proposition. -/
def NativeIndexAtRetainedFactor
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    {δ : ℝ} (u : Strip D i o) (c : StripSectionChart D i o 4 δ)
    (b : StripW1p δ c.planes 4) : Prop :=
  (fderiv ℝ c.sectionMap b).IsFredholm ∧
  ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
    (∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) ∧
    TrineSpatialSectionHasIndex u T δ (fderiv ℝ c.sectionMap b).index

/-- The stationary side retains the original accepted chart and centre:
the accepted derivative and the actual certified spatial witness both
have index zero. The latter uses the same relative-chain calibration, not
a separate stationary cap or a replacement of the stationary chart. -/
theorem nativeIndexAtRetainedFactor_of_stationary
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    {δ : ℝ} (u : Strip D i o) (hu : ¬u.Nonstationary)
    (c : StripSectionChart D i o 4 δ) (b : StripW1p δ c.planes 4)
    (hModel : LocalSectionInitialModel u c b)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hIndex : TrineSpatialSectionHasIndex u T δ n) :
    NativeIndexAtRetainedFactor u c b := by
  obtain ⟨hFred, hZero⟩ := hModel.2 hu
  have hn := hRelative.stationary_nativeIndex_eq_zero u hu T hCert hIndex
  refine ⟨hFred, T, hCert, ?_⟩
  rw [hZero, ← hn]
  exact hIndex

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}

local notation "D" => (F.data aL)
local notation "Chord" => mixedStageChord G (P.data ∅) ∅
local notation "cr" => localBaseChord G φ F aL P
local notation "bs" => localBaseStrip G φ F aL P
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Full Fredholmness and index of the already selected graph product
operator. The radii and exact source inverse centre are projections of Q;
no product radius, factor or chart is reconstructed as a new choice. -/
theorem retainedProductChoice_fredholm_index
    {i o : Chord} {u : Strip (P.data ∅) i o} (Q : Choice i o u)
    (hLocal : ∀ v, NativeIndexAtRetainedFactor (bs v u) (Q.localChart v) (Q.localCenter v)) :
    (fderiv ℝ Q.chart.sectionMap Q.center).IsFredholm ∧
      (fderiv ℝ Q.chart.sectionMap Q.center).index =
        ∑ v, (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).index := by
  let planes := fun v ↦ (Q.localChart v).planes
  let S := baseStripNormalizedSource G φ Q.radius Q.radius_pos δ planes 4
  let Z := baseStripNormalizedTarget G φ Q.radius Q.radius_pos 4
  let L := fun v ↦ fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)
  have hx : S Q.center = Q.localCenter := S.apply_symm_apply _
  have hD : HasFDerivAt Q.chart.sectionMap
      (baseStripNormalizedDerivative G φ Q.radius Q.radius_pos δ planes 4 L) Q.center := by
    change HasFDerivAt
      (baseStripNormalizedSection G φ Q.radius Q.radius_pos δ planes 4
        (fun v ↦ (Q.localChart v).sectionMap)) _ _
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (Q.localChart v).sectionMap (L v) (S Q.center v)
    rw [hx]
    exact Q.local_hasFDerivAt v
  let : ∀ v, CompleteSpace (StripW1p δ (Q.localChart v).planes 4) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  have hPi := (fredholm_index_piMap L (fun v ↦ (hLocal v).1)).1
  have hFred : (baseStripNormalizedDerivative G φ Q.radius Q.radius_pos δ planes 4 L).IsFredholm :=
    Z.symm.isFredholm.comp (hPi.comp S.isFredholm)
  rw [hD.fderiv]
  exact ⟨hFred, baseStripNormalizedDerivative_index G φ Q.radius Q.radius_pos δ planes 4 L
    Q.local_onto (fun v ↦ (hLocal v).1.finite_ker)⟩

/-- The native determinant Maslov number of the literal source-minus-chain
class is the full derivative index deficit on the ORIGINAL retained chart
family. Full chords restrict before applying the local finite-chain
energy-index theorem. No selected chart changes with the chain. -/
theorem retainedProductChoices_index_sub_sum_eq_maslov
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    (Q : ∀ (i o : Chord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hLocal : ∀ (i o : Chord) (u : Strip (P.data ∅) i o) (v : V),
      NativeIndexAtRetainedFactor (bs v u) ((Q i o u).localChart v) ((Q i o u).localCenter v))
    {input output : Chord} (source : Strip (P.data ∅) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → Chord)
    (u : ∀ i, Strip (P.data ∅) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index -
      ∑ i, (fderiv ℝ (Q (inputs i) (outputs i) (u i)).chart.sectionMap
        (Q (inputs i) (outputs i) (u i)).center).index =
      mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) := by
  classical
  let j (i o : Chord) (w : Strip (P.data ∅) i o) (v : V) : ℤ :=
    (fderiv ℝ ((Q i o w).localChart v).sectionMap ((Q i o w).localCenter v)).index
  have hIndex (i o : Chord) (w : Strip (P.data ∅) i o) :
      (fderiv ℝ (Q i o w).chart.sectionMap (Q i o w).center).index = ∑ v, j i o w v :=
    (retainedProductChoice_fredholm_index G φ F aL P (Q i o w) (hLocal i o w)).2
  have hEnergy (v : V) :
      (bs v source).energy - ∑ i, (bs v (u i)).energy =
        Real.pi * ((j input output source v - ∑ i, j (inputs i) (outputs i) (u i) v : ℤ) : ℝ) := by
    obtain ⟨T, hCert, hNative⟩ := (hLocal input output source v).2
    choose S hCerts hNatives using fun i ↦ (hLocal (inputs i) (outputs i) (u i) v).2
    exact hRelative (cr v input) (cr v output) (bs v source) T
      (j input output source v) hCert hNative N
      (fun i ↦ cr v (inputs i)) (fun i ↦ cr v (outputs i)) (fun i ↦ bs v (u i))
      S (fun i ↦ j (inputs i) (outputs i) (u i) v) hCerts hNatives
      (congrArg (cr v) hOut) (fun i ↦ congrArg (cr v) (hMatch i)) (congrArg (cr v) hIn)
  have hMaslov := nativeBaseMaslov_eq_sum_localIndexDefect G φ F aL P
    source inputs outputs u hOut hMatch hIn
    (j input output source) (fun i ↦ j (inputs i) (outputs i) (u i)) hEnergy
  simp_rw [hIndex]
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hMaslov
  exact hMaslov.symm

end JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.nativeIndexAtRetainedFactor_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.nativeIndexAtRetainedFactor_of_stationary

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.retainedProductChoice_fredholm_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.retainedProductChoice_fredholm_index

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.retainedProductChoices_index_sub_sum_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct.retainedProductChoices_index_sub_sum_eq_maslov
