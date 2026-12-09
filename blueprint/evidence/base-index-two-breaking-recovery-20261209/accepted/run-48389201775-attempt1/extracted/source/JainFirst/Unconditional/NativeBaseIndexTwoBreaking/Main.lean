module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Profiles
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Isolation
public import JainFirst.Pairwise.NativeAllStageRetainedConservation

/-!
# Index-two breaking at the original retained base stage

The original base product index is calibrated by the already selected
local relative-chain law. Conservation along the given ordered profiles
therefore gives total index two. Every nonconcentrating profile is
nonstationary and has positive index, leaving one or two original levels.
The real-coordinate construction retains their exact maps, full chords,
subsequence and shifts. The native isolation theorem applies at the same
retained product index one, through its actual completed-section kernel
comparison, without identifying independently chosen charts.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphCoefficients
open _root_.JainFirst.Pairwise.TrineAmbient _root_.JainFirst.Pairwise.NativeBaseStage
open _root_.JainFirst.Pairwise.NativeBaseStageLimiting
open _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open _root_.JainFirst.Pairwise.NativeAllStageRetainedConservation
open _root_.JainFirst.Pairwise.NativeSelectedStageLowDimConservation
open OrdinaryStage OrderedLevels SelectedWeight SelectedSection StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}

local notation "Chord" => mixedStageChord G (P.data ∅) ∅

/-- Read the literal full derivative of the supplied original product
family. The family is fixed before choosing any source or limit strip. -/
def retainedIndex
    (Qbase : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {i o : Chord} (u : Strip (P.data ∅) i o) : ℤ :=
  (fderiv ℝ (Qbase i o u).chart.sectionMap (Qbase i o u).center).index

/-- The supplied product index equals the existing calibrated local sum,
at the unchanged original packet and weight. -/
theorem retainedIndex_eq_baseIndex
    (S : LocalIndexSystem (F.data aL) δ) {rate : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Qbase : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {i o : Chord} (u : Strip (P.data ∅) i o) :
    retainedIndex G φ P Qbase u = baseIndex G φ P S u :=
  (baseIndex_eq_retainedProductChoice_index_of_originalLocalPacket
    G φ P S hPacket hRelative (Qbase i o u)).symm

/-- The same-ended index-two source has constant energy, and its original
concentration-free profiles have total retained full index two. Every
profile has positive index. No relative-index or energy identity for the
profiles is assumed. -/
theorem base_selected_profiles_index_two
    (S : LocalIndexSystem (F.data aL) δ) {rate : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (Qbase : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {input output : Chord} (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, retainedIndex G φ P Qbase (u n) = 2)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    (∀ n, (u n).energy = (u 0).energy) ∧
      0 < N ∧ (∑ i, retainedIndex G φ P Qbase (p i).strip) = 2 ∧
      (∀ i, 1 ≤ retainedIndex G φ P Qbase (p i).strip) := by
  classical
  have hCompare {i o : Chord} (v : Strip (P.data ∅) i o) :
      retainedIndex G φ P Qbase v = baseIndex G φ P S v :=
    retainedIndex_eq_baseIndex G φ P S hPacket hRelative Qbase v
  have hkBase (n : ℕ) : baseIndex G φ P S (u n) = 2 :=
    (hCompare (u n)).symm.trans (hk n)
  have hConstant (n : ℕ) : (u n).energy = (u 0).energy :=
    base_fixedIndex_energy_eq G φ P S (u n) (u 0) ((hkBase n).trans (hkBase 0).symm)
  have hA (n : ℕ) : (u n).energy ≤ (u 0).energy := (hConstant n).le
  have hN : 0 < N := ordinaryStage_exhaustive_centres_nonempty G φ P
    (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) c hLevels.2.2.2
  have hPositive (i : Fin N) : 1 ≤ retainedIndex G φ P Qbase (p i).strip := by
    rw [hCompare]
    exact baseIndex_pos G φ P S (p i).strip
      (ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i))
  refine ⟨hConstant, hN, ?_, hPositive⟩
  obtain ⟨hEnergyLimit, _⟩ :=
    ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
  have hConstantLimit : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (u 0).energy) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop
      (𝓝 (u 0).energy)).congr' (.of_forall fun n ↦ (hConstant (σ n)).symm)
  have hEnergySum : (u 0).energy = ∑ i, (p i).strip.energy :=
    tendsto_nhds_unique hConstantLimit hEnergyLimit
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
      (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
    have hRelativeIndex := base_energy_sub_sum_eq_pi_mul_index_defect G φ P S (u 0)
      (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
      hOut hMatch hIn
    rw [hEnergySum, sub_self, hkBase 0] at hRelativeIndex
    have hCast : ((2 - ∑ i, baseIndex G φ P S (p i).strip : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hRelativeIndex.symm).resolve_left Real.pi_ne_zero
    have hInt : (2 - ∑ i, baseIndex G φ P S (p i).strip : ℤ) = 0 := by
      exact_mod_cast hCast
    simpa only [hCompare] using (sub_eq_zero.mp hInt).symm

private theorem indexTwo_level_count
    {N : ℕ} (index : Fin N → ℤ) (hN : 0 < N)
    (hSum : (∑ i, index i) = 2) (hPositive : ∀ i, 1 ≤ index i) :
    (N = 1 ∨ N = 2) ∧
      (N = 1 → ∀ i, index i = 2) ∧ (N = 2 → ∀ i, index i = 1) := by
  classical
  have hCount : (N : ℤ) ≤ ∑ i, index i := by
    calc
      (N : ℤ) = ∑ _i : Fin N, (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPositive i
  have hCases : N = 1 ∨ N = 2 := by omega
  refine ⟨hCases, ?_, ?_⟩
  · intro hOne
    subst N
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    simpa using hSum
  · intro hTwo
    subst N
    have hZero := hPositive 0
    have hOne := hPositive 1
    have hSum' : index 0 + index 1 = 2 := by simpa [Fin.sum_univ_two] using hSum
    intro i
    fin_cases i
    · change index 0 = 1
      omega
    · change index 1 = 1
      omega

/-- Every given concentration-free base index-two selection breaks into
one or two of its exact original filled profiles. The same source
subsequence and centres prove `StripConvergesWithoutBubbles`. A sole
level has retained index two; both levels of a two-level limit have
retained index one and isolated original native quotient points. -/
theorem base_indexTwo_breaking_of_orderedProfiles
    (S : LocalIndexSystem (F.data aL) δ) {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {input output : Chord} (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, retainedIndex G φ P Qbase (u n) = 2)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N),
      StrictMono σ ∧
      (∀ i : Fin b.length, (b.level i).map = (p (Fin.cast hLength i)).strip.map) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧
      ConvergesWithShifts (u ∘ σ) b (fun i ↦ c (Fin.cast hLength i)) ∧
      (b.length = 1 ∨ b.length = 2) ∧
      (b.length = 1 → ∀ i, retainedIndex G φ P Qbase (b.level i) = 2) ∧
      (b.length = 2 → ∀ i, retainedIndex G φ P Qbase (b.level i) = 1 ∧
        IsOpen ({(stripPoint (P.data ∅) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  obtain ⟨hConstant, hN, hSum, hPositive⟩ :=
    base_selected_profiles_index_two G φ P S hPacket hRelative Qbase u hk hu p hLevels hZ
  obtain ⟨hCases, hOne, hTwo⟩ := indexTwo_level_count
    (fun i ↦ retainedIndex G φ P Qbase (p i).strip) hN hSum hPositive
  obtain ⟨b, hLength, hMap, hIndex, hConvergence, hFixed, _, _⟩ :=
    orderedProfiles_brokenStrip G φ P
      (fun _ _ v ↦ retainedIndex G φ P Qbase v) u
      (fun n ↦ (hConstant n).le) hu p hLevels hZ
  refine ⟨b, hLength, hLevels.1, hMap, hConvergence, hFixed, ?_, ?_, ?_⟩
  · simpa only [hLength] using hCases
  · intro hb i
    exact (hIndex i).trans (hOne (hLength.symm.trans hb) (Fin.cast hLength i))
  · intro hb i
    have hi : retainedIndex G φ P Qbase (b.level i) = 1 :=
      (hIndex i).trans (hTwo (hLength.symm.trans hb) (Fin.cast hLength i))
    refine ⟨hi, ?_⟩
    exact baseStage_isolated_of_retained_index_one G φ P hPacket hCap hδcap
      (b.level i) (b.nonstationary i)
      (Qbase (b.chord i.succ) (b.chord i.castSucc) (b.level i)) hi

/-- The paper-facing base-stage statement, at the exact
`requiredAllStageIndex` of the original retained product choice. The
acceptance and off-centre witnesses are the caller's original witnesses;
this specializes the supplied-product theorem without choosing any new
weight, product chart, profile, source subsequence or centre. -/
theorem base_requiredIndex_two_breaking
    (hw : StageWeight G φ P δ)
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (v : Strip (F.data aL) input output),
      v.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity v δ))
    (S : LocalIndexSystem (F.data aL) δ) {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {input output : Chord} (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, requiredAllStageIndex G φ P hw hAcc hOff (u n) = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N),
      StrictMono σ ∧
      (∀ i : Fin b.length, (b.level i).map = (p (Fin.cast hLength i)).strip.map) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧
      ConvergesWithShifts (u ∘ σ) b (fun i ↦ c (Fin.cast hLength i)) ∧
      (b.length = 1 ∨ b.length = 2) ∧
      (b.length = 1 → ∀ i, requiredAllStageIndex G φ P hw hAcc hOff (b.level i) = 2) ∧
      (b.length = 2 → ∀ i, requiredAllStageIndex G φ P hw hAcc hOff (b.level i) = 1 ∧
        IsOpen ({(stripPoint (P.data ∅) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  classical
  let Qbase := fun (i o : Chord) (v : Strip (P.data ∅) i o) ↦
    retainedBaseProductChoice G φ F aL P hAcc hOff i o v
  have hIndex {i o : Chord} (v : Strip (P.data ∅) i o) :
      retainedIndex G φ P Qbase v = requiredAllStageIndex G φ P hw hAcc hOff v := by
    rw [requiredAllStageIndex_base]
    rfl
  have hSource (n : ℕ) : retainedIndex G φ P Qbase (u n) = 2 :=
    (hIndex (u n)).trans (hk n)
  have hu (n : ℕ) : (u n).Nonstationary := by
    by_contra hStationary
    have hZero : baseIndex G φ P S (u n) = 0 :=
      baseIndex_zero G φ P S (u n) hStationary
    have hTwo : baseIndex G φ P S (u n) = 2 :=
      (retainedIndex_eq_baseIndex G φ P S hPacket hRelative Qbase (u n)).symm.trans
        (hSource n)
    omega
  simpa only [hIndex] using
    base_indexTwo_breaking_of_orderedProfiles G φ P S hPacket hRelative hCap hδcap
      Qbase u hSource hu p hLevels hZ

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
