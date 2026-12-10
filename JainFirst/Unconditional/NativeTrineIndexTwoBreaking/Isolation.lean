module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
public import JainFirst.Pairwise.TrineSpatialNativeRecovery
public import JainFirst.Pairwise.TrineSpatialNativeOpenImage
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Index-one isolation at the retained original weight

Recovered from the original contribution at source pin
`46f2574f762ab1a9e8383428955e9bc66b640f3f`. The fixed input interface
replaces only the absent historical selection record; no datum, weight,
strip, transport, section, derivative or quotient point is reselected.

The actual index witness supplies the full spatial section. The retained
off-centre regularity makes that same derivative onto, and the original
pair acceptance supplies a common end-decay rate above the retained weight.
The existing native recovery and phase-chart constructions then restrict
this same section to a realized quotient chart. No new weight cap, datum,
transport or index witness is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.NativeTrineIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise GraphCoefficients TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineSpatialJetFeatures := FiniteDimensional.proper ℝ _
local instance : ProperSpace TrineArcFibre := FiniteDimensional.proper ℝ _

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

/-- Every actual certified index-one strip is isolated in the original
translation quotient at the already retained weight. The proof uses the
literal tube, background and full derivative inside `hIndex`; the only
restriction is the open region needed for its realized quotient chart.
The supplied transport and the local packet are unchanged. -/
theorem isolated_of_actualIndex_one
    (K : RetainedInput ε hε hπ)
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : Strip (K.family.data K.parameter) input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    (hIndex : TrineSpatialSectionHasIndex u T K.weight 1) :
    IsOpen ({stripPoint (K.family.data K.parameter) input output ⟨u, hu⟩} :
      Set (Floer.StripModuli input output)) := by
  classical
  let D := K.family.data K.parameter
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, _,
      hReal, hFD, hFred, hOne⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  have hSurj : Surjective (S.spatialLinearization background U hU g f hG hF) := by
    rw [← hFD.fderiv]
    exact (Classical.choice (K.offCenter input output u hu)).centered_derivative_onto
      T S K.weight_pos.le hTube hMap background hJet U hU hG hF hBg
  obtain ⟨_, _, _, _, _, _, _, _, hDecay, _, _⟩ := K.acceptance
  obtain ⟨rate, hδrate, _, hDecayRate⟩ := (hDecay input output).exists_rate
  have hrate : 0 < rate := K.weight_pos.trans hδrate
  let labels := trineHeightEndLabels ε hε hπ (K.family.height K.parameter) input output
  let ends (out : Bool) := globalArcEndPoint (labels out).1 (labels out).2
  have hEndsEq : ∀ (out : Bool) t, (if out then output else input).val t = ends out :=
    trineHeightEndLabels_apply ε hε hπ (K.family.height K.parameter) input output
  have hEnds (v : Strip D input output) :=
    exists_trineSpatialAmbientChordJets_of_decay v hrate (hDecayRate v) ends hEndsEq
  have hCover := exists_trineSpatialTube_native_map_ball u T hδrate S hTube
    background hJet hEnds
  obtain ⟨N, _, hN₀, _, C, hCSection, hC, _⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular u T hu
      K.weight_pos.le hδrate hEnds S hTube background hJet U hU hG hF hBg
      hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, r, hEmb, _, hMap', hCenter⟩ :=
          exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
            u T S hu hTube hMap hCert hrate (hDecayRate u) ends hEndsEq
            K.weight_pos background hJet U hU hG hF hBg hFred N₀ hN₀ hN₀₀ hCover
        exact ⟨N, hN, hN₀', hSub, r, hEmb, hMap', hCenter⟩)
  have hZero : c.sectionMap 0 = 0 :=
    S.spatialSection_zero background U hU g f hG hF
  have hIndexFull : (fderiv ℝ c.sectionMap 0).index = 1 := by
    rw [hFD.fderiv]
    exact hOne
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    exact trineStripChart_isolated_at_zero_of_index_one _ hC u hu hN₀ hZero hMap hIndexFull

end JainFirst.Unconditional.NativeTrineIndexTwoBreaking
