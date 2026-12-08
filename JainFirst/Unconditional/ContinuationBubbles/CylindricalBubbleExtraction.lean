module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCylindricalGradient
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNormalization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MovingGraphData
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback

/-! Literal cylindrical graph windows used for bubble rescaling: the original
central taper in the moving gauge, and the exact selected autonomous native
equation and original fixed labels in either escaping window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 650000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "SO" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

/-- The actual physical embedding used for either chosen graph gauge. -/
theorem retained_cylindrical_bubble_graph_embedding :
    IsSmoothEmbedding Ig 𝓘(ℝ,R2 × Y) ∞ eG := by
  exact ⟨source_graph_embedding_isImmersion (e).isImmersion,
    (source_graph_embedding_isometry
      (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)).isEmbedding⟩

/-- Original central graph: the literal moving brane is straightened by the
prescribed tapered gauge, with the original selected nonautonomous PDE. -/
theorem retained_cylindrical_central_bubble_graph_input
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) {A : Set R2} (hA : IsCompact A) :
    SelectedBubbleGraphInput hω (K.family.data c) Gmove u σ (fun _ ↦ 0) A Bret ∧
    (∀ n z, z.im = 0 →
      (selectedWindowGaugedComplexGraph Gmove u σ (fun _ ↦ 0) n z).2 ∈ Lout) ∧
    (∀ n z, z.im = 1 →
      (selectedWindowGaugedComplexGraph Gmove u σ (fun _ ↦ 0) n z).2 ∈ Uret) := by
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf (n : ℕ) : MapsTo (selectedBubbleWindowMap u σ (fun _ ↦ 0) n) Floer.closedStrip Bret := by
    rw [selectedBubbleWindowMap_zero]
    exact fun q _ ↦ K.uniform_confinement c (u (σ n)) (stripParameter q.1,chordParameter q.2)
  refine ⟨selected_bubble_graph_input hω (K.family.data c) Gmove u σ _ hA hK hConf
      (Eventually.of_forall fun n z hz ↦ selected_bubble_central_native_data u σ n hz.1)
      (gaugedGraphACS_horizontal WB forward hω (K.family.data c))
      (gaugedGraphACS_vertical_tame WB forward hω (K.family.data c)),?_,?_⟩
  · intro n z hz
    change (inversePhysicalSourceGraph WB forward (selectedBubbleWindowMap u σ (fun _ ↦ 0) n)
      (L z)).2 ∈ Lout
    rw [selectedBubbleWindowMap_zero]
    exact (inversePhysicalSourceGraph_lower WB forward (u (σ n)) (z := L z) hz).2
  · intro n z hz
    change (inversePhysicalSourceGraph WB forward (selectedBubbleWindowMap u σ (fun _ ↦ 0) n)
      (L z)).2 ∈ Uret
    rw [selectedBubbleWindowMap_zero]
    exact (inversePhysicalSourceGraph_upper WB forward (u (σ n)) (z := L z) hz).2

/-- The physical target of the chosen central graph has the already
coordinated smooth ambient readback used during Hofer normalization. -/
theorem retained_cylindrical_central_graph_ambient_readback
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) (n : ℕ) {z : ℂ} (hz : z ∈ complexStrip) :
    physicalAmbientReadback (F := RD) WB forward
        (eG (selectedWindowGaugedComplexGraph Gmove u σ (fun _ ↦ 0) n z)) =
      e (selectedBubbleWindowMap u σ (fun _ ↦ 0) n (L z)) := by
  change physicalAmbientReadback (F := RD) WB forward
    (eG (inversePhysicalSourceGraph WB forward (selectedBubbleWindowMap u σ (fun _ ↦ 0) n) (L z))) =
      e (selectedBubbleWindowMap u σ (fun _ ↦ 0) n (L z))
  rw [selectedBubbleWindowMap_zero,
    inversePhysicalSourceGraph_eq_straightened WB forward (u (σ n)).map
      (selectedWindow_real_mem_closed hz)]
  exact physicalAmbientReadback_recover WB forward (u (σ n)).map (selectedWindow_real_mem_closed hz)

/-- Both signed escaping lenses use the identity physical graph gauge and
the same true autonomous data as the ordered certificate. Only inside its
actual local windows do we assert the stationary coefficients and labels. -/
theorem retained_cylindrical_escaping_bubble_graph_input
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw) {A : Set R2} (hA : IsCompact A) :
    SelectedBubbleGraphInput hω (ContinuationData.ofStripData Aret) Gfixed u σ shift A Bret ∧
    ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' A,
      (z.im = 0 → (selectedWindowGaugedComplexGraph Gfixed u σ shift n z).2 ∈
        Lret (if positive then chordFinish else chordStart)) ∧
      (z.im = 1 → (selectedWindowGaugedComplexGraph Gfixed u σ shift n z).2 ∈ Uret) := by
  let label := Lret (if positive then chordFinish else chordStart)
  let D' := ContinuationData.ofStripData Aret
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hAS : IsCompact (A ∩ Floer.closedStrip) := hA.inter_right (isClosed_Icc.preimage continuous_snd)
  have hConf₀ (n : ℕ) : MapsTo (stripMap (u (σ n)).map) Floer.closedStrip Bret :=
    fun q _ ↦ K.uniform_confinement c (u (σ n)) (stripParameter q.1,chordParameter q.2)
  have hConf (n : ℕ) : MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip Bret := by
    intro q hq
    rw [selectedBubbleWindowMap_eq]
    apply hConf₀ n
    simpa only [Floer.closedStrip,Set.mem_ofPred_eq,Prod.add_def,add_zero] using hq
  refine ⟨selected_bubble_graph_input hω D' Gfixed u σ shift hA hK hConf ?_ ?_ ?_,?_⟩
  · filter_upwards [hProfile.exact_windows _ hAS inter_subset_right] with n hn z hz
    exact selected_bubble_native_data_at_exact_end u σ shift n
      (exactEndpointLocus_coefficients (K.family.data c) Aret Lret (fun _ ↦ Uret) label Uret)
      hz.1 (hn (L z) ⟨hz.2,Ioo_subset_Icc_self hz.1⟩)
  · simpa only [SmoothAlmostComplexStructure.pullback_refl] using physicalGraph_horizontal hω D'
  · simpa only [SmoothAlmostComplexStructure.pullback_refl] using physicalGraph_vertical_tame hω D'
  · filter_upwards [ordered_escaping_bubble_window_traces hProfile hAS inter_subset_right]
      with n hn z hz
    exact hn (L z) ⟨hz.2,selectedWindow_real_mem_closed hz.1⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_bubble_graph_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_bubble_graph_embedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_bubble_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_bubble_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_graph_ambient_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_graph_ambient_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_bubble_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_bubble_graph_input

