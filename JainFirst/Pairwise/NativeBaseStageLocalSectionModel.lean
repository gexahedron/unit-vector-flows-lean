module

public import JainFirst.Pairwise.NativeBaseStageLocalRegularity
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Opt-in strengthening of the initial local section producer. The chosen
chart and its weighted center are returned together with their exact
canonical spatial construction in the moving case, or the accepted
index-zero law in the stationary case. This information cannot be
re-extracted from an arbitrary choice of the old weaker existential.
Replacing a downstream fixed witness choice by this producer is a
separate integration change; no such replacement is made in this module.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => ℝ × ℝ
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) {δ : ℝ}

/-- The exact spatial construction of the given chart and given center.
The existential contains geometry and background jets, not an index law. -/
def LocalSectionCanonicalAt
    (c : StripSectionChart D input output 4 δ) (b : StripW1p δ c.planes 4) : Prop :=
  ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
    (∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
    ∃ (background : Point →ᵇ Jets)
      (S : SpatialStripTube I₃ (M := TrineProduct) δ
        (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
      (U : Set Jets) (hU : IsOpen U)
      (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D)
        (U ×ˢ ball (0 : Fibre) S.radius))
      (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D)
        (U ×ˢ ball (0 : Fibre) S.radius)),
      (∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z) ∧
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
      c = S.spatialSectionChart background U hU _ _ hG hF D input output ∧
      HEq b (0 : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)

/-- Metadata retained at the initial local choice. In the stationary
case the index-zero conclusion is exactly the original acceptance clause. -/
def LocalSectionInitialModel
    (c : StripSectionChart D input output 4 δ) (b : StripW1p δ c.planes 4) : Prop :=
  (u.Nonstationary → LocalSectionCanonicalAt u c b) ∧
  (¬ u.Nonstationary → (fderiv ℝ c.sectionMap b).IsFredholm ∧
    (fderiv ℝ c.sectionMap b).index = 0)

/-- The original exact-centre producer can retain its actual construction
when that construction is requested at the initial choice. No extra
weight bound, index premise or alternate local datum is imposed. -/
theorem exists_local_exactCentre_regularSection_with_model
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : Strip (F.data aL) input output) :
    ∃ c : StripSectionChart (F.data aL) input output 4 δ,
      c.SectionRealized (F.data aL) input output (trineArcBrane false) (trineArcBrane true) ∧
      ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
        Surjective (fderiv ℝ c.sectionMap b) ∧ LocalSectionInitialModel u c b := by
  classical
  obtain ⟨_, hδ, _, _, _, _, _, _, _, _, hStationary⟩ := hAcc
  by_cases hu : u.Nonstationary
  · obtain ⟨r⟩ := hOff input output u hu
    obtain ⟨T, hCert, background, hJet, hSection, _, _⟩ :=
      exists_trineHeight_originalFullSection ε hε hπ (F.data aL)
        (F.height aL) (F.roundEnds aL) input output u δ hδ
    obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, _, hReal, hFD, _⟩ := hSection
    refine ⟨S.spatialSectionChart background U hU _ _ hG hF (F.data aL) input output,
      hReal, 0, S.zero_mem_core, hMap, ?_, hFD.differentiableAt.hasFDerivAt, ?_, ?_⟩
    · exact S.spatialSection_zero background U hU _ _ hG hF
    · exact r.centered_derivative_onto T S hδ.le hTube hMap
        background hJet U hU hG hF hBg
    · refine ⟨fun _ ↦ ?_, fun h ↦ (h hu).elim⟩
      exact ⟨T, hCert, background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, rfl, HEq.rfl⟩
  · obtain ⟨c, hReal, b, hb, hMap, hZero, hFD, hFred, hOnto, hZeroIndex⟩ :=
      hStationary input output u hu
    exact ⟨c, hReal, b, hb, hMap, hZero, hFD, hOnto,
      fun h ↦ (hu h).elim, fun _ ↦ ⟨hFred, hZeroIndex⟩⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_local_exactCentre_regularSection_with_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_local_exactCentre_regularSection_with_model
