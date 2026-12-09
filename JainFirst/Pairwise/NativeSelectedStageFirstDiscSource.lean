module

public import JainFirst.Pairwise.NativeSelectedStageFirstDisc
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.Floer.StripCore

/-!
# The retained critical ordinary-stage principal and normalized sources

The constructor below retains the original ordered selection and its unique
critical profile. It retypes that same stationary strip at its proved original
full chord endpoints. Every physical first-disc witness is then taken on its
literal shifted source sequence, with exactly the original energy and full
labelled class. No second choice of principal profile or normalized sequence
is made when the disc, body, node and neck constructions consume these data.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients StripCompactness
  NativeStageConcentration NativeSelectedStageChainFredholm
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance firstDiscSourceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The output of a concentrating original index-two selection, retaining
the actual chosen principal, shifts, source subsequence and full endpoints. -/
structure CriticalBoundaryProfile
    {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G datum stage}
    (u : ℕ → Strip datum input output) where
  cost : ℝ
  cost_pos : 0 < cost
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  shift : ℕ → ℝ
  profile : ActualStageSelectedProfile G (u ∘ subsequence) shift cost
  point : ℂ
  boundary : point.im = 0 ∨ point.im = 1
  concentration_eq : profile.concentration = {point}
  input_eq : profile.input = input
  output_eq : profile.output = output
  energy_zero : profile.strip.energy = 0
  stationary : StationaryStrip datum profile.strip
  source_ends : input = output
  source_energy : ∀ n, (u n).energy = 2 * Real.pi
  residual_mass : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    radius ≤ |s - shift n| → (u (subsequence n)).longitudinalWindowMass s 2 < η

/-- The original index-two theorem constructs the critical output from the
supplied selection. The chosen subsequence, shift and physical principal map
are explicitly retained; no local-disc or stationary-main hypothesis is used. -/
theorem criticalBoundaryProfile_of_selected
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    ∃ C : CriticalBoundaryProfile G u,
      C.subsequence = σ ∧ C.shift = c 0 ∧ C.profile.strip.map = (p 0).strip.map := by
  obtain ⟨hN, hEnds, hEnergy, z, hBoundary, hZ, -, hStationary, hZero, -⟩ :=
    ordinaryStage_indexTwo_sequence_selected_profiles_critical G φ P hw hRegular hs
      u hk hχ p hLevels hConcentration
  subst N
  have hA (n : ℕ) : ((u ∘ σ) n).energy ≤ 2 * Real.pi := (hEnergy (σ n)).le
  obtain ⟨hOut, -, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P hA p
    hLevels.2.1.1 hLevels.2.2.2
  have hLast : (Fin.last 0 : Fin (0 + 1)) = 0 := by
    apply Fin.ext
    rfl
  have hInput : (p 0).input = input := by
    exact (congrArg (fun i : Fin (0 + 1) ↦ (p i).input) hLast).symm.trans hIn
  refine ⟨{
    cost := χ
    cost_pos := hχ
    subsequence := σ
    strictMono := hLevels.1
    shift := c 0
    profile := p 0
    point := z
    boundary := hBoundary
    concentration_eq := hZ
    input_eq := hInput
    output_eq := hOut.symm
    energy_zero := hZero
    stationary := (stationaryStrip_iff_not_nonstationary (P.data stage) _).2 hStationary
    source_ends := hEnds
    source_energy := hEnergy
    residual_mass := ?_ }, rfl, rfl, rfl⟩
  intro η hη
  obtain ⟨R, hR, hSmall⟩ := hLevels.2.2.2 η hη
  refine ⟨R, hR, hSmall.mono fun n hn s hs ↦ hn s ?_⟩
  intro i
  have hi : i = 0 := by
    apply Fin.ext
    omega
  simpa only [hi] using hs

namespace CriticalBoundaryProfile

variable {G}
  {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G datum stage}
  {u : ℕ → Strip datum input output} (C : CriticalBoundaryProfile G u)

/-- The original physical sequence after exactly the retained principal shifts. -/
def shiftedSource (n : ℕ) : Strip datum input output :=
  (u (C.subsequence n)).longitudinalShift (C.shift n)

/-- The very same principal map, retyped at its proved original full ends. -/
def principalStrip : Strip datum input output := {
  C.profile.strip with
  atOutput := fun t ↦ by rw [C.profile.strip.atOutput, C.output_eq]
  atInput := fun t ↦ by rw [C.profile.strip.atInput, C.input_eq] }

omit [Fintype V] [DecidableEq E] in
@[simp] theorem principalStrip_map : C.principalStrip.map = C.profile.strip.map := rfl

omit [Fintype V] [DecidableEq E] in
theorem principalStrip_stationary : StationaryStrip datum C.principalStrip := by
  intro z
  change C.profile.strip.map z = input.val z.2
  rw [C.stationary z, C.input_eq]

omit [Fintype V] [DecidableEq E] in
/-- The original stationary principal has zero full integral labelled class. -/
theorem principalStrip_polygonClass_zero : C.principalStrip.polygonClass = 0 :=
  stationaryStrip_polygonClass_zero C.principalStrip C.principalStrip_stationary

omit [Fintype V] [DecidableEq E] in
theorem shiftedSource_energy (n : ℕ) : (C.shiftedSource n).energy = 2 * Real.pi :=
  ((u (C.subsequence n)).longitudinalShift_energy (C.shift n)).trans
    (C.source_energy (C.subsequence n))

omit [Fintype V] [DecidableEq E] in
/-- Principal normalization changes none of the original integral labelled class. -/
theorem shiftedSource_polygonClass (n : ℕ) :
    (C.shiftedSource n).polygonClass = (u (C.subsequence n)).polygonClass :=
  normalizedSource_polygonClass G u C.subsequence C.shift n

omit [Fintype V] [DecidableEq E] in
/-- The same stationary principal is the actual local limit outside its one
concentration point, on precisely the normalized source sequence. -/
theorem shiftedSource_local_convergence :
    TendstoLocallyUniformlyOn (fun n ↦ (C.shiftedSource n).complexMap)
      C.principalStrip.complexMap atTop (complexStrip \ {C.point}) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  simpa only [C.concentration_eq, Finset.coe_singleton, shiftedSource,
    principalStrip, Strip.complexMap, Function.comp_apply] using
    Metric.tendstoLocallyUniformlyOn_iff.1 C.profile.convergence

include φ in
omit [DecidableEq E] in
/-- Every first witness on this source exhausts its original energy, without
a new budget or a new choice of bubble subsequence. -/
theorem physicalFirstBubble_full_area {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi)) :
    ∀ n, (C.shiftedSource (w.sub n)).energy ≤
      w.component.area (sphereProductForm (Dart E)) := by
  intro n
  rw [C.shiftedSource_energy]
  exact physicalFirstBubble_two_pi_le_area φ w

/-- The original critical output constructs an actual first minimal disc on
its literal shifted sequence, retaining the complete physical witness. -/
theorem exists_physicalFirstDisc :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
        upper C.point (2 * Real.pi)),
      C.point.im = (if upper then 1 else 0) ∧
      ∃ d : HolomorphicDisc (sphereProductModel (Dart E))
          (if upper then edgeStage stage else G.vertexConstraint)
          (datum.complexStructure.freezeSmooth (if upper then 1 else 0)),
        w.component = .inr d ∧ d.val.Nonconstant ∧
        d.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
        nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) = 2 := by
  obtain ⟨upper, hPoint⟩ : ∃ upper : Bool, C.point.im = (if upper then 1 else 0) := by
    rcases C.boundary with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hBound (n : ℕ) : (C.shiftedSource n).energy ≤ 2 * Real.pi :=
    (C.shiftedSource_energy n).le
  have hMem : C.point ∈ C.profile.concentration := by
    rw [C.concentration_eq]
    exact Finset.mem_singleton_self C.point
  have hConcentration : Concentrates C.shiftedSource C.point :=
    selectedProfile_concentration C.cost_pos C.profile hMem
  obtain ⟨w⟩ := exists_physicalFirstBubble_of_concentration φ C.shiftedSource hBound
    upper hPoint hConcentration
  exact ⟨upper, w, hPoint, physicalFirstBubble_is_minimal_disc G φ w⟩

end CriticalBoundaryProfile

end JainFirst.Pairwise.NativeSelectedStageFirstDisc
