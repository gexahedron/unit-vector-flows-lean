module

public import JainFirst.Unconditional.ContinuationIdentityFace.Index
public import JainFirst.Unconditional.ContinuationIdentityFace.Stationary
public import JainFirst.Unconditional.ContinuationIdentityFace.Weights

/-!
# The identity count on the same supplied state operators

The operator family below is supplied on the original certified weighted
sections, and its equality with each certified linearization is explicit.
Regularity and the physical translation vector exclude every nonstationary
index-zero solution. The actual chain energy-index identity gives index zero
to the stationary strip, whose full labelled class and installed coefficient
are computed in `Weights`.

There is no selection of a chart, member, weight, frame, chord or coefficient
in this file. In particular these results do not assert that a separately
chosen continuation chart is the supplied certified chart.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

variable (D : Type) [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "nativeForm" D:max =>
  (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (JainFirst.Floer.sphereProductForm D))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Ambient D))
  (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Ambient D))
  {L₀ L₁ : Set (Ambient D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection
    D j₀ j₁ hRange₀ hRange₁ A r η)

/-- The accepted energy-index identity, applied to the two-level stationary
chain, gives zero stationary index for any original selection. This form
uses the original chain law and introduces no spectral or index hypothesis. -/
theorem stationary_levelIndex_zero_of_chainEnergyIndex
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 0 := by
  have hs := stationaryStrip_of_not_nonstationary A u hu
  have hEndpoints : output = input := SplitProduct.stationaryStrip_endpoints A u hs
  subst output
  have hEnergy : u.energy = 0 :=
    (congrArg Strip.energy (chordStationaryStrip_unique A input u hs)).trans
      (chordStationaryStrip_energy A input)
  let c : MatchedChain A L₀ L₁ input input :=
    { length := 1
      inputs := fun _ ↦ input
      outputs := fun _ ↦ input
      level := fun _ ↦ u
      matched := fun _ ↦ rfl
      output_eq := rfl
      input_eq := rfl }
  have hChainEnergy : c.energy = 0 := by
    change (∑ _i : Fin 2, u.energy) = 0
    simp only [hEnergy, Finset.sum_const_zero]
  have hChainIndex : chainIndex D j₀ j₁ hRange₀ hRange₁ selection c =
      2 * levelIndex D j₀ j₁ hRange₀ hRange₁ selection u := by
    change (∑ _i : Fin 2, levelIndex D j₀ j₁ hRange₀ hRange₁ selection u) = _
    rw [Fin.sum_univ_two]
    ring
  have h := hEI u c
  rw [hEnergy, hChainEnergy, sub_self, hChainIndex] at h
  have hz : ((levelIndex D j₀ j₁ hRange₀ hRange₁ selection u -
      2 * levelIndex D j₀ j₁ hRange₀ hRange₁ selection u : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left Real.pi_ne_zero
  have hzInt : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u -
      2 * levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 0 := by
    exact_mod_cast hz
  omega

local notation "Target" D:max => StripLp (E := Fibre D) 4

section OneSolution

variable {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {δ : ℝ}
  (C : CobordismFixedBoundarySpatialSectionData A
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)))
  (hC : MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u)
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference C)
  (L : StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4 →L[ℝ] Target D)
  (hId : L = C.linearization) (hOnto : Surjective L)

include hC hId hOnto

/-- Zero actual state index characterizes precisely the stationary
solutions of the same identity equation. -/
theorem stateIndex_zero_iff_stationary
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection) :
    L.index = 0 ↔ ¬ u.Nonstationary := by
  constructor
  · exact not_nonstationary_of_stateIndex_zero
      D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId hOnto
  · intro hu
    rw [stateIndex_eq_levelIndex D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId]
    exact stationary_levelIndex_zero_of_chainEnergyIndex
      D j₀ j₁ hRange₀ hRange₁ selection hEI u hu

/-- Index zero forces equality of the complete original chord paths. -/
theorem endpoints_eq_of_stateIndex_zero (hIndex : L.index = 0) : input = output := by
  have hu := not_nonstationary_of_stateIndex_zero
    D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId hOnto hIndex
  exact (SplitProduct.stationaryStrip_endpoints A u
    (stationaryStrip_of_not_nonstationary A u hu)).symm

/-- The actual map of an index-zero identity solution is the same complete
chord, constant in the longitudinal variable on the whole compactification. -/
theorem map_eq_chord_of_stateIndex_zero (hIndex : L.index = 0)
    (z : ChordInterval × ChordInterval) : u.map z = input.val z.2 := by
  have hu := not_nonstationary_of_stateIndex_zero
    D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId hOnto hIndex
  exact stationaryStrip_of_not_nonstationary A u hu z

end OneSolution

section EntireFibre

variable {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
  (C : ∀ u : Strip A input output,
    CobordismFixedBoundarySpatialSectionData A
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)))
  (hC : ∀ u : Strip A input output,
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference (C u))
  (L : ∀ u : Strip A input output, StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4 →L[ℝ] Target D)
  (hId : ∀ u, L u = (C u).linearization)
  (hOnto : ∀ u, Surjective (L u))

include hC hId hOnto

/-- The full fibre of index-zero solutions has at most one element.
There is no restriction to a chart image or to a supplied compact subset. -/
theorem actualIndexZero_fibre_subsingleton :
    Subsingleton {u : Strip A input output // (L u).index = 0} := by
  constructor
  intro u v
  apply Subtype.ext
  apply SplitProduct.stationaryStrip_unique A u.val v.val
  · exact stationaryStrip_of_not_nonstationary A u.val
      (not_nonstationary_of_stateIndex_zero D j₀ j₁ hRange₀ hRange₁ selection
        u.val (C u.val) (hC u.val) (L u.val) (hId u.val) (hOnto u.val) u.property)
  · exact stationaryStrip_of_not_nonstationary A v.val
      (not_nonstationary_of_stateIndex_zero D j₀ j₁ hRange₀ hRange₁ selection
        v.val (C v.val) (hC v.val) (L v.val) (hId v.val) (hOnto v.val) v.property)

/-- Distinct complete chords have no index-zero identity solution. -/
theorem actualIndexZero_fibre_isEmpty_of_ne (hne : input ≠ output) :
    IsEmpty {u : Strip A input output // (L u).index = 0} := by
  constructor
  intro u
  exact hne (endpoints_eq_of_stateIndex_zero D j₀ j₁ hRange₀ hRange₁ selection
    u.val (C u.val) (hC u.val) (L u.val) (hId u.val) (hOnto u.val) u.property)

end EntireFibre

/-- The self-ended full fibre contains exactly the actual stationary strip.
The unchanged chain identity supplies its index; onto-ness and the physical
translation vector exclude every other solution. -/
theorem existsUnique_actualIndexZero_stationary
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (x : HamiltonianChord A L₀ L₁) {δ : ℝ}
    (C : ∀ u : Strip A x x,
      CobordismFixedBoundarySpatialSectionData A
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
          (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
          (CrossBlock.lower_mem_range D j₀ hRange₀ u)
          (CrossBlock.upper_mem_range D j₁ hRange₁ u)))
    (hC : ∀ u : Strip A x x,
      MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference (C u))
    (L : ∀ u : Strip A x x, StripW1p δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4 →L[ℝ] Target D)
    (hId : ∀ u, L u = (C u).linearization)
    (hOnto : ∀ u, Surjective (L u)) :
    ∃! u : Strip A x x, (L u).index = 0 := by
  let u₀ := chordStationaryStrip A x
  have hStationary : ¬ u₀.Nonstationary := by
    rintro ⟨s₀, s₁, t, hne⟩
    apply hne
    rfl
  refine ⟨u₀, ?_, ?_⟩
  · exact (stateIndex_zero_iff_stationary D j₀ j₁ hRange₀ hRange₁ selection
      u₀ (C u₀) (hC u₀) (L u₀) (hId u₀) (hOnto u₀) hEI).2 hStationary
  · intro u hu
    exact chordStationaryStrip_unique A x u
      (stationaryStrip_of_not_nonstationary A u
        (not_nonstationary_of_stateIndex_zero D j₀ j₁ hRange₀ hRange₁ selection
          u (C u) (hC u) (L u) (hId u) (hOnto u) hu))

end JainFirst.Unconditional.ContinuationIdentityFace

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.stationary_levelIndex_zero_of_chainEnergyIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.stationary_levelIndex_zero_of_chainEnergyIndex

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.stateIndex_zero_iff_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.stateIndex_zero_iff_stationary

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.endpoints_eq_of_stateIndex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.endpoints_eq_of_stateIndex_zero

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.map_eq_chord_of_stateIndex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.map_eq_chord_of_stateIndex_zero

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_subsingleton

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_isEmpty_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_isEmpty_of_ne

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.existsUnique_actualIndexZero_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.existsUnique_actualIndexZero_stationary
