module

public import JainFirst.Pairwise.TrineHeightGluingCorrection
public import JainFirst.Pairwise.TrineSpatialGluingConvergence
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace

/-!
# Convergence of the actual completed trine gluing corrections

The original weighted Sobolev estimate makes every corrected coordinate
value exponentially small, uniformly over all necks and all correction
packets. The physical maps therefore converge, after the two prescribed
translations, to the same original strip representatives on every
compact closed-strip window. The full outer regions satisfy a uniform
physical displacement estimate. The maps retain the original outer
chords and curved boundary traces before any smoothness upgrade.

These are convergence statements about the literal compactified maps
of completed zeros. They require neither a choice continuous in the neck
parameter nor smooth-strip or energy compactness assumptions.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max => TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ

variable {L R ψ B I}

/-- The literal continuous compactified physical map of the completed
Newton correction. -/
@[expose] def TrineHeightGluingCorrectionData.physicalMap
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) : C(Square,P) :=
  C.tube_data.tube.map C.correction

/-- The completed correction retains the original output chord. -/
theorem TrineHeightGluingCorrectionData.physicalMap_at_output
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) (t : ChordInterval) :
    C.physicalMap (chordStart,t) = output.val t := by
  rw [physicalMap, C.tube_data.tube.map_at_start, C.tube_data.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm, EReal.rec_bot,
    map_zero, ← L.component.tube.map_zero, L.component.map_zero]
  exact L.representative.atOutput t

/-- The completed correction retains the original input chord. -/
theorem TrineHeightGluingCorrectionData.physicalMap_at_input
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) (t : ChordInterval) :
    C.physicalMap (chordFinish,t) = input.val t := by
  rw [physicalMap, C.tube_data.tube.map_at_finish, C.tube_data.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm, EReal.rec_top,
    map_zero, ← R.component.tube.map_zero, R.component.map_zero]
  exact R.representative.atInput t

/-- The physical completed map has the two original curved traces. -/
theorem TrineHeightGluingCorrectionData.physicalMap_trace
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    (side : Bool) (s : ℝ) :
    stripMap C.physicalMap (s,time side) ∈ stripLabels globalTrine globalEquators side := by
  exact C.tube_data.tube.stripMap_mem_originalTrace_of_region hδ C.correction_region
    (stripLabels globalTrine globalEquators)
    (fun c r x hx hPlane ↦ C.tube_data.traces c r x
      (by simpa only [C.tube_data.radius_eq] using hx) hPlane) side s

/-- The two original boundary conditions hold on the entire compact
square, including its four corners. -/
theorem TrineHeightGluingCorrectionData.physicalMap_boundary
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    (side : Bool) (c : ChordInterval) :
    C.physicalMap (c,if side then chordFinish else chordStart) ∈
      stripLabels globalTrine globalEquators side := by
  let t : ChordInterval := if side then chordFinish else chordStart
  have hE := stripEndHomeomorph.apply_symm_apply c
  generalize he : stripEndHomeomorph.symm c = q at hE
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hE
    rw [← hE,C.physicalMap_at_output]
    cases side
    · exact output.property.1
    · exact output.property.2.1
  | top =>
    rw [stripEndHomeomorph_top] at hE
    rw [← hE,C.physicalMap_at_input]
    cases side
    · exact input.property.1
    · exact input.property.2.1
  | coe s =>
    rw [stripEndHomeomorph_coe] at hE
    rw [← hE]
    have ht : chordParameter (time side) = t := by cases side <;> apply projIcc_of_mem
    simpa only [stripMap,ht,t] using C.physicalMap_trace hδ side s

variable (I)

/-- One Sobolev constant controls all actual completed correction values
at the original fixed weight, independently of their moving trace planes. -/
theorem TrineHeightGluingInverseFamily.exists_uniform_correction_value_bound
    (hδ : 0 ≤ δ) :
    ∃ c > (0 : ℝ), ∀ (rate K ρ ℓ : ℝ) (C : Correction rate K ρ ℓ) (z : Point),
      ‖C.tube_data.tube.fullBoundedValue C.correction z‖ ≤
        (c*(2*I.inverse_bound*K))*Real.exp (-(rate*ℓ)) := by
  obtain ⟨c,hc,hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (I := I₃) (M := P) δ hδ
  refine ⟨c,hc,?_⟩
  intro rate K ρ ℓ C z
  calc
    ‖C.tube_data.tube.fullBoundedValue C.correction z‖ ≤
        ‖C.tube_data.tube.fullBoundedValue C.correction‖ :=
      BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖C.tube_data.tube.fullBoundedValue‖*‖C.correction‖ :=
      C.tube_data.tube.fullBoundedValue.le_opNorm _
    _ ≤ c*‖C.correction‖ :=
      mul_le_mul_of_nonneg_right (hValue _ _) (norm_nonneg _)
    _ ≤ c*((2*I.inverse_bound*K)*Real.exp (-(rate*ℓ))) :=
      mul_le_mul_of_nonneg_left C.correction_norm hc.le
    _ = (c*(2*I.inverse_bound*K))*Real.exp (-(rate*ℓ)) := by ring

/-- Every choice of actual correction packets has uniformly vanishing
physical displacement on both full outer regions. -/
theorem TrineHeightGluingInverseFamily.eventually_outer_physical_displacement
    (hδ : 0 ≤ δ) {rate K ρ ε : ℝ} (hrate : 0 < rate) (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap C.physicalMap z) (stripMap L.representative.map (z + (ℓ,0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap C.physicalMap z) (stripMap R.representative.map (z - (ℓ,0))) < ε) := by
  obtain ⟨η,hη,hOuter⟩ := exists_trineSpatialSplice_uniform_outer_displacement
    L.component R.component ψ B I.left_alignment I.right_alignment I.middle_data
    I.whole_data I.radius I.neighbourhood I.chart_radius hε
  obtain ⟨c,hc,hValue⟩ := I.exists_uniform_correction_value_bound hδ
  have hExp : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(rate*ℓ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hLimit : Tendsto (fun ℓ : ℝ ↦ (c*(2*I.inverse_bound*K))*Real.exp (-(rate*ℓ)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hExp.const_mul (c*(2*I.inverse_bound*K))
  filter_upwards [hLimit.eventually (gt_mem_nhds hη)] with ℓ hSmall
  intro C
  exact hOuter ℓ C.tube_data C.correction C.correction_region
    (fun z ↦ (hValue rate K ρ ℓ C z).trans_lt hSmall)

/-- On every fixed closed-strip window, the prescribed two translations
converge uniformly to the same original representatives. This holds
simultaneously for all completed correction packets. -/
theorem TrineHeightGluingInverseFamily.eventually_shifted_physical_displacement
    (hδ : 0 ≤ δ) {rate K ρ ε : ℝ} (hrate : 0 < rate) (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ a →
        dist (stripMap C.physicalMap (z - (ℓ,0))) (stripMap L.representative.map z) < ε ∧
        dist (stripMap C.physicalMap (z + (ℓ,0))) (stripMap R.representative.map z) < ε := by
  filter_upwards [I.eventually_outer_physical_displacement hδ hrate hε,
    eventually_ge_atTop (a+1)] with ℓ hOuter hLength
  intro C z hz ha
  have hL : z - (ℓ,0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hR : z + (ℓ,0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hsL : (z - (ℓ,0)).1 ≤ -1 := by
    change z.1 - ℓ ≤ -1
    linarith [(abs_le.1 ha).2]
  have hsR : 1 ≤ (z + (ℓ,0)).1 := by
    change 1 ≤ z.1 + ℓ
    linarith [(abs_le.1 ha).1]
  constructor
  · simpa only [sub_add_cancel] using (hOuter C).1 _ hL hsL
  · simpa only [add_sub_cancel_right] using (hOuter C).2 _ hR hsR

/-- The usual uniform-on-closed-windows convergence statement for any
indexing filter and any choices of actual correction packets. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_physicalMaps
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hrate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i)) (a : ℝ) :
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z - (length i,0)))
      (stripMap L.representative.map) p {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} ∧
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z + (length i,0)))
      (stripMap R.representative.map) p {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} := by
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (I.eventually_shifted_physical_displacement hδ hrate hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using (hi (C i) z hz.1 hz.2).1
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (I.eventually_shifted_physical_displacement hδ hrate hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using (hi (C i) z hz.1 hz.2).2

/-- In particular, both translated families converge uniformly on every
compact subset of the closed strip, including compact sets meeting its
boundary edges. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_compact_shifted_physicalMaps
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hrate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i))
    {S : Set Point} (hS : IsCompact S) (hStrip : S ⊆ Floer.closedStrip) :
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z - (length i,0)))
      (stripMap L.representative.map) p S ∧
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z + (length i,0)))
      (stripMap R.representative.map) p S := by
  obtain ⟨a,ha⟩ := hS.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) S from continuous_fst.abs.continuousOn)
  have hSub : S ⊆ {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} := by
    intro z hz
    exact ⟨hStrip hz, ha (mem_image_of_mem _ hz)⟩
  obtain ⟨hLeft,hRight⟩ := I.tendstoUniformlyOn_shifted_physicalMaps hδ hrate length hLength C a
  exact ⟨hLeft.mono hSub,hRight.mono hSub⟩

end JainFirst.Pairwise.TrineAmbient
