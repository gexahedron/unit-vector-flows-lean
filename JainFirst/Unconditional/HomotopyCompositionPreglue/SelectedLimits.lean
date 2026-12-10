module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Main
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCylinder
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The original selected extraction supplies convergent rigid subsequences

Choose the existing positive extraction thresholds once at the retained
comparison member, before any full chord, sequence or energy budget. For
each original bounded sequence, retain one entire actual ordered packet.
The two remaining limit suppliers are applied to that identical packet:
single-level exclusion removes its escaping levels and concentration set;
unbroken convergence concerns its original strict subsequence and full ends.

This module constructs full native subsequential convergence from those
inputs and the original full-fibre energy bound. It assumes neither
sequential compactness nor finiteness, and introduces no truncated carrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.StripCompactness
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  (p b : JainFirst.Analysis.HilbertParameters) (forward : Bool)

local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Target" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "BoundedTarget" => cylindricalCompactPerturbationRegion edge WB

variable
  (K : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (c : JainFirst.Analysis.HilbertParameters)

/-- The actual ordered-level theorem's uniform thresholds and full extraction
conclusion, with no index restriction and no chosen chord or sequence. -/
structure SelectedOrderedThresholds where
  coreThreshold : ℝ
  endThreshold : ℝ
  charge : ℝ
  core_pos : 0 < coreThreshold
  end_pos : 0 < endThreshold
  charge_pos : 0 < charge
  extraction : ∀ {i : HamiltonianChord A (Track forward chordFinish) Upper}
      {o : HamiltonianChord A (Track forward chordStart) Upper}
      (u : ℕ → ContinuationStrip (K.family.data c) (Track forward) (fun _ ↦ Upper) i.val o.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
      OrderedNativeSelectedContinuationLevels (fun _ ↦ A)
        (fun positive ↦ Track forward (if positive then chordFinish else chordStart))
        (fun _ ↦ Upper) (fun _ ↦ BoundedTarget) u coreThreshold endThreshold B charge

/-- Choose the original thresholds before the full endpoint fibres or
sequence. The retained member, parameter and stage are unchanged. -/
def selectedOrderedThresholds (he : edge ∉ s) :
    SelectedOrderedThresholds hQ W s p b forward K c :=
  Classical.choice (by
    obtain ⟨δc, δe, χ, hδc, hδe, hχ, hExtract⟩ :=
      retained_cylindrical_ordered_levels hQ W s p b K c he
    exact ⟨⟨δc, δe, χ, hδc, hδe, hχ, hExtract⟩⟩)

variable
  (T : SelectedOrderedThresholds hQ W s p b forward K c)
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}

local notation "Native" =>
  ContinuationStrip (K.family.data c) (Track forward) (fun _ ↦ Upper) i.val o.val

/-- The entire original ordered extraction at the already chosen thresholds.
Its same refinement carries the central level, all escaping levels, full
energy budget and residual mass conclusion. No field is a compactness or
finiteness assertion for the native fibre. -/
structure SelectedOrderedPacket (u : ℕ → Native) (B : ℝ) where
  count : ℕ
  family : ContinuationCentreFamily
    (NativeChargedEscapingProfile (fun _ ↦ A)
      (fun positive ↦ Track forward (if positive then chordFinish else chordStart))
      (fun _ ↦ Upper) (fun _ ↦ BoundedTarget) u T.endThreshold B T.charge) count
  refinement : OrderedCentreRefinement family
  concentration : Finset ℂ
  centralMap : (ℝ × ℝ) → Target
  count_bound : (count : ℝ) * T.charge ≤ B
  central : OrderedCentralLevelOn u refinement.subsequence T.coreThreshold B concentration centralMap
  budget : OrderedNativeLevelEnergyBudget (fun _ ↦ A)
    (fun positive ↦ Track forward (if positive then chordFinish else chordStart))
    (fun _ ↦ Upper) (fun _ ↦ BoundedTarget) u refinement T.endThreshold B T.charge centralMap
  residual : ∀ D : Set (ℝ × ℝ), IsCompact D → D ⊆ JainFirst.Floer.closedStrip →
    ∀ q : ℕ → ℝ,
      (∀ j, Tendsto (fun n ↦ |q n - refinement.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u D (refinement.subsequence n) (q n))
        atTop (𝓝 0)

/-- Select one full packet from the actual original extraction proof.
Every following supplier sees this identical packet and subsequence. -/
def selectedOrderedPacket (u : ℕ → Native) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    SelectedOrderedPacket hQ W s p b forward K c T u B :=
  Classical.choice (by
    obtain ⟨N, F, S, Zc, vc, hCount, hCentral, hBudget, hResidual⟩ := T.extraction u hB
    exact ⟨⟨N, F, S, Zc, vc, hCount, hCentral, hBudget, hResidual⟩⟩)

/-- Literal output of the surviving single-level action, restricted to
this same original extraction and the entire original index-zero subtype. -/
def SelectedIndexZeroSingleLevel (index : Native → ℤ) : Prop :=
  ∀ (w : ℕ → {u : Native // index u = 0}) {B : ℝ}
    (hB : ∀ n, (w n).val.energy ≤ B),
    let P := selectedOrderedPacket hQ W s p b forward K c T (fun n ↦ (w n).val) hB
    P.count = 0 ∧ P.concentration = ∅

/-- Literal output of unbroken convergence on that identical extracted
subsequence. The limit has the same selected member, full chords and index. -/
def SelectedIndexZeroUnbrokenConvergence (index : Native → ℤ) : Prop :=
  ∀ (w : ℕ → {u : Native // index u = 0}) {B : ℝ}
    (hB : ∀ n, (w n).val.energy ≤ B),
    let P := selectedOrderedPacket hQ W s p b forward K c T (fun n ↦ (w n).val) hB
    P.count = 0 → P.concentration = ∅ →
      ∃ v : Native, index v = 0 ∧
        TendstoUniformly (fun n t ↦ (w (P.refinement.subsequence n)).val.map t)
          (fun t ↦ v.map t) atTop

/-- The original energy bound, same-extraction exclusion and full-square
convergence construct a strict convergent subsequence in the full native
index-zero fibre. No compactness or finiteness premise is supplied. -/
theorem selected_indexZero_subsequence
    (index : Native → ℤ)
    (hEnergy : ∃ B : ℝ, ∀ u : Native, index u = 0 → u.energy ≤ B)
    (hSingle : SelectedIndexZeroSingleLevel hQ W s p b forward K c T index)
    (hUnbroken : SelectedIndexZeroUnbrokenConvergence hQ W s p b forward K c T index) :
    ∀ w : ℕ → {u : Native // index u = 0},
      ∃ v : {u : Native // index u = 0}, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ (w (σ n)).val.map) atTop (𝓝 v.val.map) := by
  obtain ⟨B, hB⟩ := hEnergy
  intro w
  let hw : ∀ n, (w n).val.energy ≤ B := fun n ↦ hB (w n).val (w n).property
  let P := selectedOrderedPacket hQ W s p b forward K c T (fun n ↦ (w n).val) hw
  obtain ⟨hCount, hNoConcentration⟩ := hSingle w hw
  obtain ⟨v, hIndex, hConverges⟩ := hUnbroken w hw hCount hNoConcentration
  refine ⟨⟨v, hIndex⟩, P.refinement.subsequence, P.refinement.strict_subsequence, ?_⟩
  exact (ContinuousMap.tendsto_iff_tendstoUniformly).2 hConverges

end JainFirst.Unconditional.HomotopyCompositionPreglue
