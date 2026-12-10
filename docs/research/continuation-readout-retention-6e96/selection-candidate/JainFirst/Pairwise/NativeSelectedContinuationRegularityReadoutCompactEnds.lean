module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactEnds
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCylindrical
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-!
# Same-witness readout family adapter

UNCOMPILED SOURCE CANDIDATE. Outside production and active contribution manifests.
Derived from the original API at 12c328d9fde7d002071c04dbacc8672493899ad8.
Every geometry property belongs to the same existential regularity chart and state.
No family, endpoint, weight, selected member, or parameter is replaced.
No parameter-selection call is introduced.

 Global regular selection on each original compact cylindrical end pair,
physical and final. This includes outgoing uppers at their own genuine
fixed brane; it does not interpolate unrelated stage branes or equate
two independently moved lowers. The final chords are the literal native
chords of the published final-frame equivalence. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData
open Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (aC : Dart E → Vec3)
  (i : Finset E × Bool) {δ : ℝ}
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge i
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => originalHeightData hRef upper hUpper aC i
local notation "B" => originalFinalData hRef upper hUpper aC i
local notation "σ" => sphereProductForm_isSymplectic (Dart E)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance NativeSelectedContinuationRegularityReadoutCompactEndsFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxHeartbeats 160000 in
local instance compactEndRegularJetProperWithReadout : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- Every solution of every complete original physical endpoint pair. -/
def CompactPhysicalFamilyRegularWithReadout (K : CompactContinuationFamily A A) (δ : ℝ)
    (b : HilbertParameters) : Prop :=
  ∀ (input output : nativeTraceEndFamilyChord G hR small edge A i),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y).support) (fun _ ↦ X) (fun _ ↦ Y)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)

/-- The literal final-time fixed pair, with its own moved lower brane. -/
def CompactFinalFamilyRegularWithReadout (K : CompactContinuationFamily B B) (δ : ℝ)
    (b : HilbertParameters) : Prop :=
  ∀ (input output : HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ chordFinalLower A G.vertexConstraint)
        (fun _ ↦ (Y).support) (fun _ ↦ chordFinalLowerBrane A X) (fun _ ↦ Y)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)


/-- Forget only the retained geometry at the same actual chart and state. -/
theorem CompactPhysicalFamilyRegularWithReadout.toCompactPhysicalFamilyRegular
    {K : CompactContinuationFamily A A} {b : HilbertParameters}
    (h : CompactPhysicalFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC i K δ b) :
    CompactPhysicalFamilyRegular G φ edge hRef upper hUpper hR aC i K δ b := by
  intro input output u
  exact (h input output u).toNativeRegularAt

/-- The original final-frame pair, endpoints and parameter are preserved. -/
theorem CompactFinalFamilyRegularWithReadout.toCompactFinalFamilyRegular
    {K : CompactContinuationFamily B B} {b : HilbertParameters}
    (h : CompactFinalFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC i K δ b) :
    CompactFinalFamilyRegular G φ edge hRef upper hUpper hR aC i K δ b := by
  intro input output u
  exact (h input output u).toNativeRegularAt

include hCyl

/-- Both original physical end spectra and every solution's full jets are
read from the retained compact weight, before choosing a parameter. -/
theorem residual_retainedCompactCylindricalPhysical_regular_withReadoutGeometry
    (K : CompactContinuationFamily A A)
    (input output : nativeTraceEndFamilyChord G hR small edge A i) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Y).support) (fun _ ↦ X) (fun _ ↦ Y)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
  obtain ⟨_,hWeightPlus,hSpecPlus,_⟩ := (hCyl.2 i).2.2.1 input
  obtain ⟨_,hWeightMinus,hSpecMinus,_⟩ := (hCyl.2 i).2.2.1 output
  apply residual_compactTraceEndPhysical_regular_withReadoutGeometry G φ edge hR small i K
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus
  intro b u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
    input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩

/-- The genuine final-frame paths and retained weight are unchanged. -/
theorem residual_retainedCompactCylindricalFinal_regular_withReadoutGeometry
    (K : CompactContinuationFamily B B)
    (input output : HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
        (fun _ ↦ (Y).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ chordFinalLower A G.vertexConstraint)
          (fun _ ↦ (Y).support) (fun _ ↦ chordFinalLowerBrane A X) (fun _ ↦ Y)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
  obtain ⟨_,hWeightPlus,hSPlus⟩ :=
    NativeSelectedContinuationFredholm.retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR aC i hCyl input
  obtain ⟨_,hWeightMinus,hSMinus⟩ :=
    NativeSelectedContinuationFredholm.retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR aC i hCyl output
  apply residual_compactTraceEndFinal_regular_withReadoutGeometry G φ edge hR small i A K
    hWeightPlus hWeightMinus hSPlus hSMinus
  intro b u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
    input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩

variable {U : Set (Dart E → UnitSphere)} {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
  (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)
include hQ
/-- Every full endpoint pair of the physical compact family is regular for
a residual set of the original parameters. -/
theorem residual_CompactPhysicalFamilyRegularWithReadout
    (K : CompactContinuationFamily A A) :
    ∀ᶠ b in residual HilbertParameters,
      CompactPhysicalFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC i K δ b := by
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge A i) :=
    retainedCompactPhysical_chords_finite G φ edge hRef upper hUpper hR aC i hQ
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_retainedCompactCylindricalPhysical_regular_withReadoutGeometry G φ edge hRef upper hUpper hR aC i hCyl K input output

/-- Finiteness transfers along the actual full-chord final-frame equivalence,
so the final pair also admits one residual set for all original endpoints. -/
theorem residual_CompactFinalFamilyRegularWithReadout
    (K : CompactContinuationFamily B B) :
    ∀ᶠ b in residual HilbertParameters,
      CompactFinalFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC i K δ b := by
  let _ : Finite (HamiltonianChord A G.vertexConstraint (Y).support) :=
    retainedCompactPhysical_chords_finite G φ edge hRef upper hUpper hR aC i hQ
  let _ : Finite (HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support) :=
    Finite.of_equiv _ (chordFinalFrameChordEquiv A (σ))
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_retainedCompactCylindricalFinal_regular_withReadoutGeometry G φ edge hRef upper hUpper hR aC i hCyl K input output

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
