module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration
public import JainFirst.Pairwise.NativeSelectedStageBubbleGeometry
public import JainFirst.Pairwise.TrineHeightCriticalClassRescaling
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripDomain
import all JainFirst.StripCompactnessRescaling

/-!
# Actual first discs of retained index-two ordinary-stage sequences

The original matched-profile index identity forces any concentrating index-two
selection to have one stationary principal and total physical energy `2π`.
The genuine Hofer extraction at its boundary concentration then constructs a
physical first-bubble witness. Its area exhausts the original energy. Sphere
positivity excludes the sphere branch, so the very same witness retains a
nonconstant disc of area `2π` and native determinant Maslov index two.

The source subsequence, principal shifts, full ordered chords, original member
and retained weight are unchanged. The witness supplies its positive shrinking
scales, convergent physical centres, all physical jets and exact energy
footprints. In particular no disc profile, scale, gradient bound, or area-budget
premise is added. Body, attaching-node and rectangular-neck control remain
separate geometric obligations.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients StripCompactness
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

local instance firstDiscExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype V] [DecidableEq E] in
/-- The identical native relative disc class with its Boolean side written in
`stripLabels` form. This changes only the presentation of the original label;
`Bool.rec` and Boolean `if` agree by cases, rather than by definitional equality. -/
def firstDiscClass
    {datum : StripData (sphereProductForm (Dart E))} (stage : Finset E) (upper : Bool)
    (d : HolomorphicDisc (sphereProductModel (Dart E))
      (if upper then edgeStage stage else G.vertexConstraint)
      (datum.complexStructure.freezeSmooth (if upper then 1 else 0))) :
    DiscClass (stripLabels G.vertexConstraint (edgeStage stage) upper) := by
  cases upper <;> exact d.val.relClass

omit [Fintype V] [DecidableEq E] in
@[simp] theorem firstDiscClass_lower
    {datum : StripData (sphereProductForm (Dart E))} (stage : Finset E)
    (d : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (datum.complexStructure.freezeSmooth 0)) :
    firstDiscClass G stage false d = d.val.relClass := rfl

omit [Fintype V] [DecidableEq E] in
@[simp] theorem firstDiscClass_upper
    {datum : StripData (sphereProductForm (Dart E))} (stage : Finset E)
    (d : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage stage)
      (datum.complexStructure.freezeSmooth 1)) :
    firstDiscClass G stage true d = d.val.relClass := rfl

/-- At the original critical energy every actual first-bubble witness is a
minimal disc. Both its physical area and its native determinant Maslov are
derived from the same component, without a supplied class or index identity. -/
theorem physicalFirstBubble_is_minimal_disc
    {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G datum stage}
    {u : ℕ → Strip datum input output} {upper : Bool} {z : ℂ}
    (w : PhysicalFirstBubbleWitness u (sphereProductInclusion (Dart E)) upper z
      (2 * Real.pi)) :
    ∃ d : HolomorphicDisc (sphereProductModel (Dart E))
        (if upper then edgeStage stage else G.vertexConstraint)
        (datum.complexStructure.freezeSmooth (if upper then 1 else 0)),
      w.component = .inr d ∧ d.val.Nonconstant ∧
      d.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) = 2 := by
  have hArea : w.component.area (sphereProductForm (Dart E)) = 2 * Real.pi :=
    le_antisymm w.area_le (physicalFirstBubble_two_pi_le_area φ w)
  cases hComponent : w.component with
  | inl s =>
    have hNonconstant : ∃ x y, s.val x ≠ s.val y := by
      simpa only [hComponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
    have hSphere := graphStageSphere_four_pi_le_area_of_tame
      (datum.freezeSmooth_tames (if upper then 1 else 0)) s hNonconstant
    have hSmall : s.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
      simpa only [hComponent, PhysicalFirstBubbleComponent.area] using hArea
    linarith only [Real.pi_pos, hSphere, hSmall]
  | inr d =>
    have hNonconstant : d.val.Nonconstant := by
      simpa only [hComponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
    have hDiscArea : d.val.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
      simpa only [hComponent, PhysicalFirstBubbleComponent.area] using hArea
    have hMaslovArea : d.val.area (sphereProductForm (Dart E)) = Real.pi *
        (nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) : ℝ) := by
      cases upper with
      | false =>
        exact nativeSelectedStageBubbleComponent_area G φ stage false
          (StableDiscComponent.disc d)
      | true =>
        exact nativeSelectedStageBubbleComponent_area G φ stage true
          (StableDiscComponent.disc d)
    have hMaslovReal : (nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) : ℝ) = 2 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc
        Real.pi * (nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) : ℝ) =
            d.val.area (sphereProductForm (Dart E)) := hMaslovArea.symm
        _ = 2 * Real.pi := hDiscArea
        _ = Real.pi * 2 := mul_comm _ _
    exact ⟨d, rfl, hNonconstant, hDiscArea, by exact_mod_cast hMaslovReal⟩

/-- A concentrating original index-two selection constructs a genuine first
minimal disc on a further subsequence of precisely its normalized sources.
No new principal profile, member, weight, frame or chord path is selected. -/
theorem ordinaryStage_indexTwo_selected_firstDisc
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
    N = 0 ∧ input = output ∧ (∀ n, (u n).energy = 2 * Real.pi) ∧
      ∃ (upper : Bool) (z : ℂ)
        (w : PhysicalFirstBubbleWitness
          (fun n ↦ (u (σ n)).longitudinalShift (c 0 n))
          (sphereProductInclusion (Dart E)) upper z (2 * Real.pi))
        (d : HolomorphicDisc (sphereProductModel (Dart E))
          (if upper then edgeStage stage else G.vertexConstraint)
          ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0))),
        z.im = (if upper then 1 else 0) ∧ (p 0).concentration = {z} ∧
        (selectedSection G φ P hw hs (p 0).strip).linearization.index = 0 ∧
        ¬(p 0).strip.Nonstationary ∧ (p 0).strip.energy = 0 ∧
        (p 0).strip.map = (chordStationaryStrip (P.data stage) (p 0).input).map ∧
        w.component = .inr d ∧ d.val.Nonconstant ∧
        d.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
        nativeSelectedStageBoundaryMaslov G φ stage upper (firstDiscClass G stage upper d) = 2 := by
  obtain ⟨hN, hEnds, hEnergy, z, hBoundary, hZ, hIndex, hStationary, hZero, hMap⟩ :=
    ordinaryStage_indexTwo_sequence_selected_profiles_critical G φ P hw hRegular hs
      u hk hχ p hLevels hConcentration
  obtain ⟨upper, hz⟩ : ∃ upper : Bool, z.im = (if upper then 1 else 0) := by
    rcases hBoundary with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hzMem : z ∈ (p 0).concentration := by rw [hZ]; exact Finset.mem_singleton_self z
  have hMass := selectedProfile_concentration hχ (p 0) hzMem
  have hA (n : ℕ) : ((u (σ n)).longitudinalShift (c 0 n)).energy ≤ 2 * Real.pi := by
    rw [Strip.longitudinalShift_energy, hEnergy]
  obtain ⟨w⟩ := exists_physicalFirstBubble_of_concentration φ
    (fun n ↦ (u (σ n)).longitudinalShift (c 0 n)) hA upper hz hMass
  obtain ⟨d, hd, hnc, harea, hmaslov⟩ := physicalFirstBubble_is_minimal_disc G φ w
  exact ⟨hN, hEnds, hEnergy, upper, z, w, d, hz, hZ, hIndex, hStationary,
    hZero, hMap, hd, hnc, harea, hmaslov⟩

omit [Fintype V] [DecidableEq E] in
/-- The native first-disc witness gives the exact physical convergence on
the full closed half-plane; its upper-edge rescaling has the original sign. -/
theorem firstDisc_rescaling_convergence
    {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G datum stage}
    {u : ℕ → Strip datum input output} {upper : Bool} {z : ℂ}
    (w : PhysicalFirstBubbleWitness u (sphereProductInclusion (Dart E)) upper z
      (2 * Real.pi))
    (d : HolomorphicDisc (sphereProductModel (Dart E))
      (if upper then edgeStage stage else G.vertexConstraint)
      (datum.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = .inr d) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (u (w.sub n)).complexMap ∘ boundaryAffine upper (w.center n).re (w.scale n))
      (fun a ↦ d.val ((a - Complex.I) / (a + Complex.I))) atTop boundaryHalfPlane :=
  w.disc_rescaling_convergence (sphereProductInclusion_isometry (Dart E)) d hd

omit [Fintype V] [DecidableEq E] in
/-- The fixed profile normalization preserves the complete original integral
labelled class at every source index, including its full Hamiltonian end paths. -/
theorem normalizedSource_polygonClass
    {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G datum stage}
    (u : ℕ → Strip datum input output) (σ : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ((u (σ n)).longitudinalShift (c n)).polygonClass = (u (σ n)).polygonClass := by
  apply ((u (σ n)).longitudinalShift (c n)).polygonClass_eq_of_translation (u (σ n)) (c n)
  intro s t
  rw [Strip.longitudinalShift_map, compactStripShift_finite]

end JainFirst.Pairwise.NativeSelectedStageFirstDisc
