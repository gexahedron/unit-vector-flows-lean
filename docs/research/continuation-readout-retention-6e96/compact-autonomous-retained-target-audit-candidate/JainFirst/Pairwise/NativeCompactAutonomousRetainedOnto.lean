module

public import JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets
public import JainFirst.Pairwise.NativeCompactAutonomousEndpointOnto
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians

/-!
# The initially retained autonomous target has an onto completed operator

The target is constructed once from the original spectral and endpoint-rate
certificates.  The supplied original chart C and its possibly nonzero state x
are retained.  The accepted arbitrary-Hamiltonian chart-independence bridge
is applied to the full realization and Fredholm operator of that exact
constructed packet; neither target property is a premise of a public caller.

Every output retains one P, the full original named branes and physical map,
the original fixed weight, and the literal equality of its smaller-radius
completed target operator with P.linearization.  Surjectivity belongs to that
same P.  No second target, coefficient, plane, parameter or solution is chosen.

The selected compact member and original height datum retain their genuine
Hamiltonians.  Only the literal original final-frame datum uses its proved
zero Hamiltonian, with its full moved lower brane.

This is an initial-choice consumer.  It does not identify a previously
selected breaking-frame tube with the returned tube, or supply directional,
kernel, phase, cut or whole-gluing estimates.  Existing breaking-frame
consumer adoption and compilation of this isolated research owner remain
separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  NativeRelativeContinuation NativeRelativeContinuationSection
  NativeSelectedContinuationFredholm NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalMemberCapAssembly GraphTrace
  CylindricalGraphBraneAttachment
  Unconditional.ContinuationData Unconditional.ContinuationWeight
  Unconditional.ContinuationNearbyCoordinates
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6500000

local instance retainedAutonomousOntoFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

/-- Bind the existing finite-jet normed structures, without changing them. -/
private local instance retainedAutonomousOntoJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance retainedAutonomousOntoJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance retainedAutonomousOntoStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)

/-- One initially selected packet with its original full realization,
Fredholm operator and surjectivity of that same retained operator. -/
def RetainedAutonomousOntoTargetAt
    (low high : BraneData Model Target)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (δ : ℝ) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0, c) j₀ j₁ v δ)
    (r : ℝ) (hr : 0 < r) (hrP : r ≤ P.reference.tube.radius),
    let T := P.reference.tube.withSmallerRadius r hr hrP
    let G : Jet × Fibre → Fibre →L[ℝ] Fibre := fun x ↦ P.principal ((0, c), x)
    let F : Jet × Fibre → Fibre := fun x ↦ P.zeroth ((0, c), x)
    let hG := (contDiffOn_coeff_freeze (0, c) P.principal_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    let hF := (contDiffOn_coeff_freeze (0, c) P.zeroth_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    selectedCompactRelativeData Qf Qr bf br 0 c = ContinuationData.ofStripData A ∧
    cobordismFixedBoundary_embeddingBrane j₀ = low ∧
    cobordismFixedBoundary_embeddingBrane j₁ = high ∧
    v.map = u.map ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    (T.spatialSectionChart P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F hG hF A input output).SectionRealized
        A input output low high ∧
    T.map 0 = u.map ∧
    T.spatialLinearization P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F hG hF = P.linearization ∧
    P.linearization.IsFredholm ∧
    Surjective P.linearization

/-- Internal transport on the already constructed packet.  The public
callers below construct this packet from the original certificates. -/
private theorem retainedAutonomousTarget_onto_of_originalHeight
    {A B : StripData Form}
    (axes : Dart Edge → Vec3)
    (hHamiltonian : ∀ t q, A.hamiltonian (t, q) = sphereProductHeight axes q)
    (low high : BraneData Model Target)
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    (u : Strip A input output)
    (C : StripSectionChart A input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized A input output low high)
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    (hTarget : RetainedAutonomousTargetAt low high Qf Qr bf br c u δ) :
    RetainedAutonomousOntoTargetAt low high Qf Qr bf br c u δ := by
  obtain ⟨j₀, j₁, v, P, r, hr, hrP, hData, hLow, hHigh, hPhysical,
    hGeometry, hReal, hCentre, hLinearization, hFredholm⟩ := hTarget
  let T := P.reference.tube.withSmallerRadius r hr hrP
  let G : Jet × Fibre → Fibre →L[ℝ] Fibre := fun y ↦ P.principal ((0, c), y)
  let F : Jet × Fibre → Fibre := fun y ↦ P.zeroth ((0, c), y)
  let hG := (contDiffOn_coeff_freeze (0, c) P.principal_smooth).mono
    (prod_mono le_rfl (ball_subset_ball hrP))
  let hF := (contDiffOn_coeff_freeze (0, c) P.zeroth_smooth).mono
    (prod_mono le_rfl (ball_subset_ball hrP))
  have hTargetFredholm :
      (T.spatialLinearization P.reference.background P.reference.backgroundDomain
        P.reference.backgroundDomain_open G F hG hF).IsFredholm := by
    rw [hLinearization]
    exact hFredholm
  have hTargetOnto :
      Surjective (T.spatialLinearization P.reference.background P.reference.backgroundDomain
        P.reference.backgroundDomain_open G F hG hF) :=
    NativeCompactAutonomousEndpoint.originalHeight_spatialLinearization_onto A
      axes hHamiltonian low high u C x hC hx hMap hZero hOnto
      T P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F hG hF P.reference.background_mem
      hReal hCentre hTargetFredholm
  have hPacketOnto : Surjective P.linearization := by
    rw [← hLinearization]
    exact hTargetOnto
  exact ⟨j₀, j₁, v, P, r, hr, hrP, hData, hLow, hHigh, hPhysical,
    hGeometry, hReal, hCentre, hLinearization, hFredholm, hPacketOnto⟩

end OriginalPacket

section OriginalEndpoints

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex

/-- The actual selected compact member constructs one target from its
original weight/rate certificate, then transfers onto from the supplied
original C and x to that same retained packet. -/
theorem exists_selectedCompactAutonomousRetainedOntoTarget
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output)
    (C : StripSectionChart (Q.data p i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p i) input output Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x)) :
    RetainedAutonomousOntoTargetAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  have hHamiltonian : ∀ t q,
      (Q.data p i).hamiltonian (t, q) = sphereProductHeight a q := by
    intro t q
    rw [Q.sameHamiltonian p i]
    rfl
  exact retainedAutonomousTarget_onto_of_originalHeight a hHamiltonian
    Vertex (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) Qf Qr bf br c
    u C x hC hx hMap hZero hOnto
    (exists_selectedCompactAutonomousRetainedTarget G φ edge hSpec hRate p i
      Qf Qr bf br c u)

/-- The original height endpoint retains its axes and actual Hamiltonian.
Its original source chart/state supplies onto; the target's realization
and Fredholmness are constructed from the original common-weight data. -/
theorem exists_originalHeightAutonomousRetainedOntoTarget
    (edge : E) {Jref : SmoothAlmostComplexStructure Model Target}
    (hRef : Form.Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Model Target)
    (hUpper : ∀ i, Form.Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (originalHeightData hRef upper hUpper a i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalHeightData hRef upper hUpper a i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a i) i}
    (u : Strip (originalHeightData hRef upper hUpper a i) input output)
    (C : StripSectionChart (originalHeightData hRef upper hUpper a i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (originalHeightData hRef upper hUpper a i) input output Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x)) :
    RetainedAutonomousOntoTargetAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  have hHamiltonian : ∀ t q,
      (originalHeightData hRef upper hUpper a i).hamiltonian (t, q) =
        sphereProductHeight a q := by
    intro t q
    rfl
  exact retainedAutonomousTarget_onto_of_originalHeight a hHamiltonian
    Vertex (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) Qf Qr bf br c
    u C x hC hx hMap hZero hOnto
    (exists_originalHeightAutonomousRetainedTarget G φ edge hRef upper hUpper
      hR a i hCyl Qf Qr bf br c u)

/-- The original final endpoint keeps its literal final-frame datum,
moved full lower brane and full final chord paths.  Its zero Hamiltonian is
proved from that exact datum, while the original C and x remain supplied. -/
theorem exists_originalFinalAutonomousRetainedOntoTarget
    (edge : E) {Jref : SmoothAlmostComplexStructure Model Target}
    (hRef : Form.Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Model Target)
    (hUpper : ∀ i, Form.Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a δ)
    {B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) (originalFinalData hRef upper hUpper a i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalFinalData hRef upper hUpper a i))
    (bf br c : HilbertParameters)
    {input output : HamiltonianChord (originalFinalData hRef upper hUpper a i)
      (chordFinalLower (originalHeightData hRef upper hUpper a i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support}
    (u : Strip (originalFinalData hRef upper hUpper a i) input output)
    (C : StripSectionChart (originalFinalData hRef upper hUpper a i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (originalFinalData hRef upper hUpper a i) input output
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a i) Vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x)) :
    RetainedAutonomousOntoTargetAt
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a i) Vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br c u δ := by
  have hHamiltonian : ∀ t q,
      (originalFinalData hRef upper hUpper a i).hamiltonian (t, q) =
        sphereProductHeight (0 : D → Vec3) q := by
    intro t q
    rw [originalFinalData_hamiltonian]
    simp only [sphereProductHeight, sphereHeightComponent, Pi.zero_apply,
      inner_zero_left, Finset.sum_const_zero]
  exact retainedAutonomousTarget_onto_of_originalHeight 0 hHamiltonian
    (chordFinalLowerBrane (originalHeightData hRef upper hUpper a i) Vertex)
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) Qf Qr bf br c
    u C x hC hx hMap hZero hOnto
    (exists_originalFinalAutonomousRetainedTarget G φ edge hRef upper hUpper
      hR a i hCyl Qf Qr bf br c u)

end OriginalEndpoints

end JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget
