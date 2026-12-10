module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness
public import JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents

/-!
# Composition preglues from the surviving original native inputs

The original represented chart and state are selected once from the actual
regularity witness. Index agreement concerns that identical derivative,
for every native strip, so the supplied geometric index retains its whole
zero locus. The original common Fredholm weight and canonical branes remain
fixed. Energy, exclusion and convergence concern the entire original fibre
and the one actual ordered extraction produced in SelectedLimits.

These inputs construct finiteness of both complete component fibres and
then the common composition neck threshold. There is no supplied Finite,
compactness, isolated-fibre, or replacement-carrier premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

local instance compositionApplicationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section OriginalIndex

variable {E₀ H M Z : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ProperSpace E₀]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O B : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O B} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {c : HilbertParameters}
  {u : ContinuationStrip (family.data c) lower upper input output}

/-- Compare the original geometric index with the same represented state
operator selected from this actual NativeRegularAt witness. There is no
second chart, state, weight or independently selected index witness. -/
def OriginalRegularIndexAt
    (hRegular : NativeRegularAt (Z := Z) family δ lower upper
      lowerBrane upperBrane input output (c, u.map)) (k : ℤ) : Prop :=
  let C := Classical.choose hRegular
  let x := Classical.choose (Classical.choose_spec hRegular)
  (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).index = k

/-- The accepted regularity witness and its original same-operator index
attachment construct the complete retained index witness used by isolation. -/
theorem retainedNativeIndexAt_of_original_index
    (hRegular : NativeRegularAt (Z := Z) family δ lower upper
      lowerBrane upperBrane input output (c, u.map)) {k : ℤ}
    (hIndex : OriginalRegularIndexAt hRegular k) :
    RetainedNativeIndexAt (Z := Z) family δ lower upper
      lowerBrane upperBrane input output c u k := by
  let C := Classical.choose hRegular
  let x := Classical.choose (Classical.choose_spec hRegular)
  have hx := Classical.choose_spec (Classical.choose_spec hRegular)
  refine ⟨C, x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
    hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2, ?_⟩
  exact hIndex

end OriginalIndex

section Selected

variable {V E Z : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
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
  (p b : HilbertParameters) (forward : Bool)

-- Use the same native trace atlas as the accepted regularity producer.
local instance compositionApplicationTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance compositionApplicationTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
-- These are the literal original regularity branes at WB, with the body
-- of movingEndBrane expanded. The identical gauge and original embeddings
-- are available through the existing imports.
local notation "LowerBrane" d =>
  fun q : ChordInterval ↦
    JainFirst.NativeInterface.V2.BraneData.continuationGaugeImage
      (cobordismFixedBoundary_embeddingBrane
        (lowerEmbedding G φ edge (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a (∅, false))
          (contDiff_cylindricalTestProfile (JainFirst.Pairwise.NativeCylindricalTestWindow.H WB) ((JainFirst.Pairwise.NativeCylindricalTestWindow.C WB) + 1))))
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeDiffeomorph
        (D := RemainingDart edge) WB
        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.taperedGaugeClock
          d (q, chordStart)))
local notation "UpperBrane" d =>
  fun q : ChordInterval ↦
    JainFirst.NativeInterface.V2.BraneData.continuationGaugeImage
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s))
      (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeDiffeomorph
        (D := RemainingDart edge) WB
        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.taperedGaugeClock
          d (q, chordFinish)))
local notation "OuterChord" => HamiltonianChord A (Track forward chordStart) Upper
local notation "MiddleChord" => HamiltonianChord A (Track forward chordFinish) Upper

/-- The opposite comparison's input chord has the identical full path.
Only its proof of the already proved endpoint-track identity is transported. -/
def oppositeCompositionInput (y : OuterChord) :
    HamiltonianChord A (Track (!forward) chordFinish) Upper :=
  ⟨y.val, by
    simpa only [movingTrack_opposite_finish] using y.property⟩

/-- The opposite comparison's output is the identical full middle chord. -/
def oppositeCompositionOutput (z : MiddleChord) :
    HamiltonianChord A (Track (!forward) chordStart) Upper :=
  ⟨z.val, by
    simpa only [movingTrack_opposite_start] using z.property⟩

variable
  (K : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (c : HilbertParameters) (he : edge ∉ s) (δ : ℝ)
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

/-- Exact surviving original suppliers at one full component fibre.
Regularity is the accepted native witness. Index agreement holds for EVERY
native strip, so the original geometric zero locus cannot be replaced by a
sample. The other fields are the original full-fibre energy bound and the
two literal limit conclusions at the fixed original extraction.

The threshold record is constructed here, never supplied as new data.
The same retained Fredholm weight δ and canonical branes are used throughout. -/
structure OriginalSelectedFibreInputs (index : Native → ℤ) : Prop where
  regularity : ∀ u : Native,
    NativeRegularAt (Z := Z) K.family δ (Track forward) (fun _ ↦ Upper)
      (LowerBrane forward) (UpperBrane forward) i.val o.val (c, u.map)
  index_agreement : ∀ u : Native, OriginalRegularIndexAt (regularity u) (index u)
  energy_bound : ∃ B : ℝ, ∀ u : Native, index u = 0 → u.energy ≤ B
  single_level : SelectedIndexZeroSingleLevel hQ W s p b forward K c
    (selectedOrderedThresholds hQ W s p b forward K c he) index
  unbroken_convergence : SelectedIndexZeroUnbrokenConvergence hQ W s p b forward K c
    (selectedOrderedThresholds hQ W s p b forward K c he) index

/-- Assemble the original native finiteness deduction at this consumer.
The complete zero-index fibre is the unchanged supplied index's full subtype. -/
theorem OriginalSelectedFibreInputs.finite (index : Native → ℤ)
    (h : OriginalSelectedFibreInputs (Z := Z) hQ W s p b forward K c he δ index) :
    Finite {u : Native // index u = 0} := by
  apply finite_native_indexZero_fibre (Z := Z) (δ := δ)
    (lowerBrane := LowerBrane forward) (upperBrane := UpperBrane forward) index
  · intro u _
    exact retainedNativeIndexAt_of_original_index (h.regularity u) (h.index_agreement u)
  · exact selected_indexZero_subsequence hQ W s p b forward K c
      (selectedOrderedThresholds hQ W s p b forward K c he) index
      h.energy_bound h.single_level h.unbroken_convergence

variable
  (Kleft : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kright : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (cLeft cRight : HilbertParameters)

local notation "Left" z:max x:max =>
  ContinuationStrip (Kleft.family.data cLeft) (Track forward) (fun _ ↦ Upper)
    (Subtype.val z) (Subtype.val x)
local notation "Right" y:max z:max =>
  ContinuationStrip (Kright.family.data cRight) (Track (!forward)) (fun _ ↦ Upper)
    (Subtype.val y) (Subtype.val z)

/-- The original composition action from the surviving native suppliers.
Both complete component fibres are proved finite, then the existing literal
splice has one common threshold before every original pair and outer chord.
No finiteness premise, altered index, new parameter or selected datum is used. -/
theorem exists_uniformSelectedPreglues_of_original_limits
    (leftGeometricIndex : ∀ (x : OuterChord) (z : MiddleChord), Left z x → ℤ)
    (rightGeometricIndex : ∀ (y : OuterChord) (z : MiddleChord), Right y z → ℤ)
    (hLeft : ∀ (x : OuterChord) (z : MiddleChord),
      OriginalSelectedFibreInputs (Z := Z) hQ W s p b forward Kleft cLeft he δ
        (i := z) (o := x) (leftGeometricIndex x z))
    (hRight : ∀ (y : OuterChord) (z : MiddleChord),
      OriginalSelectedFibreInputs (Z := Z) hQ W s p b (!forward) Kright cRight he δ
        (i := oppositeCompositionInput hQ W s p b forward y)
        (o := oppositeCompositionOutput hQ W s p b forward z) (rightGeometricIndex y z)) :
    ∃ τ₀ : ℝ, 2 ≤ τ₀ ∧
      ∀ q : FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight
        leftGeometricIndex rightGeometricIndex, ∀ τ ≥ τ₀,
        SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he q.1 q.2.1
          (fullZeroIndexPair hQ W s p b forward Kleft Kright cLeft cRight
            leftGeometricIndex rightGeometricIndex q) τ := by
  apply exists_uniformSelectedPreglues hQ W s p b forward Kleft Kright cLeft cRight
    leftGeometricIndex rightGeometricIndex he
  · intro x z
    exact OriginalSelectedFibreInputs.finite (Z := Z) hQ W s p b forward Kleft cLeft he δ
      (i := z) (o := x) (leftGeometricIndex x z) (hLeft x z)
  · intro y z
    exact OriginalSelectedFibreInputs.finite (Z := Z) hQ W s p b (!forward) Kright cRight he δ
      (i := oppositeCompositionInput hQ W s p b forward y)
      (o := oppositeCompositionOutput hQ W s p b forward z)
      (rightGeometricIndex y z) (hRight y z)

end Selected

end JainFirst.Unconditional.HomotopyCompositionPreglue
