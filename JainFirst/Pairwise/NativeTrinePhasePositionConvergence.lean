module

public import JainFirst.Pairwise.NativeTrinePhasePosition
public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-!
# Physical compact-open limits at the retained component positions

The existing closed-strip compact-window limits imply convergence as
continuous maps on all of `ℝ × ℝ`: physical maps clamp their transverse
argument to the closed strip. No strip, phase, weight or zero is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem continuous_closedPhysicalPoint :
    Continuous (fun z : Point ↦ (closedStripValuePoint z).val) :=
  continuous_fst.prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

private theorem physicalMap_clamped_shift
    (m : C(ChordInterval × ChordInterval, P)) (z : Point) (a : ℝ) :
    stripMap m ((closedStripValuePoint z).val - (a, 0)) =
      stripMap m (z - (a, 0)) := by
  change m (stripParameter (z.1 - a), chordParameter ((chordParameter z.2 : ℝ) - 0)) =
    m (stripParameter (z.1 - a), chordParameter (z.2 - 0))
  simp only [sub_zero]
  congr 2
  exact projIcc_of_mem zero_le_one (chordParameter z.2).property

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

/-- Along any supplied cofinal family of original regional zeros obeying a
vanishing norm bound, the two original translated physical maps converge in
the compact-open topology on all physical points. -/
theorem TrineHeightGluingInverseFamily.tendsto_shifted_regionalZero_physicalMaps
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, TrineRegionalZeroData L R ψ B I (length i))
    (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i)) :
    Tendsto (fun i ↦ shiftedPhysicalMap (length i) (C i).physicalMap) p
      (𝓝 (shiftedPhysicalMap 0 L.representative.map)) ∧
    Tendsto (fun i ↦ shiftedPhysicalMap (-(length i)) (C i).physicalMap) p
      (𝓝 (shiftedPhysicalMap 0 R.representative.map)) := by
  have hWindow (S : Set Point) (hS : IsCompact S) :=
    I.tendstoUniformlyOn_compact_shifted_regionalZero_maps hδ hBound length hLength C hNorm
      (hS.image continuous_closedPhysicalPoint)
      (by rintro _ ⟨z, _, rfl⟩; exact (closedStripValuePoint z).property)
  constructor
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro S hS
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hWindow S hS).1 ε hε] with i hi
    intro z hz
    have h := hi (closedStripValuePoint z).val ⟨z, hz, rfl⟩
    have hCentre := physicalMap_clamped_shift L.representative.map z 0
    simp only [Prod.mk_zero_zero, sub_zero] at hCentre
    simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, physicalMap_clamped_shift,
      Prod.mk_zero_zero, sub_zero, hCentre] using h
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro S hS
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hWindow S hS).2 ε hε] with i hi
    intro z hz
    have h := hi (closedStripValuePoint z).val ⟨z, hz, rfl⟩
    have hCentre := physicalMap_clamped_shift R.representative.map z 0
    simp only [Prod.mk_zero_zero, sub_zero] at hCentre
    have hPlus : (length i, 0) = -((-(length i), 0) : Point) := by ext <;> simp
    rw [hPlus, ← sub_eq_add_neg] at h
    simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, physicalMap_clamped_shift,
      Prod.mk_zero_zero, sub_zero, hCentre] using h

/-- The compact-open convergence is uniform over all original regional zeros
satisfying the same norm envelope. In particular it applies to the actual
coherent zero without selecting a new family or taking a subsequence. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_physical_neighbourhoods
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {U₀ U₁ : Set C(Point, P)}
    (hU₀ : IsOpen U₀) (hL : shiftedPhysicalMap 0 L.representative.map ∈ U₀)
    (hU₁ : IsOpen U₁) (hR : shiftedPhysicalMap 0 R.representative.map ∈ U₁) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : TrineRegionalZeroData L R ψ B I ℓ,
      ‖C.correction‖ ≤ bound ℓ →
        shiftedPhysicalMap ℓ C.physicalMap ∈ U₀ ∧
          shiftedPhysicalMap (-ℓ) C.physicalMap ∈ U₁ := by
  let Z := Σ ℓ : ℝ, {C : TrineRegionalZeroData L R ψ B I ℓ //
    ‖C.correction‖ ≤ bound ℓ}
  let length : Z → ℝ := Sigma.fst
  let p : Filter Z := Filter.comap length atTop
  have hLength : Tendsto length p atTop := tendsto_comap
  have hConv := I.tendsto_shifted_regionalZero_physicalMaps hδ hBound length hLength
    (fun z ↦ z.2.val) (fun z ↦ z.2.property)
  have hBoth : ∀ᶠ z : Z in p,
      shiftedPhysicalMap z.1 z.2.val.physicalMap ∈ U₀ ∧
        shiftedPhysicalMap (-z.1) z.2.val.physicalMap ∈ U₁ :=
    (hConv.1.eventually (hU₀.mem_nhds hL)).and
      (hConv.2.eventually (hU₁.mem_nhds hR))
  obtain ⟨S, hS, hSub⟩ := Filter.mem_comap.1 hBoth
  filter_upwards [hS] with ℓ hℓ
  intro C hC
  exact hSub (show length (⟨ℓ, ⟨C, hC⟩⟩ : Z) ∈ S from hℓ)

end JainFirst.Pairwise.TrineAmbient
