module

public import JainFirst.Pairwise.TrineSpatialNativeOpenCharts
public import JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart
public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Actual native quotient charts from the selected trine regularity

A common interval is chosen before the compatible datum. The generic
off-center derivative is transported to the very centered section whose
zeros give an open native strip neighborhood. Its physical translation
orbits then produce a realized chart in the original quotient topology.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 180000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineSpatialJetFeatures := FiniteDimensional.proper ℝ _
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- Actual off-center regularity supplies a full realized native quotient
chart at the same weight. The interval precedes the compatible datum,
and neither native coverage nor an orbit realization is a hypothesis. -/
theorem exists_prescribedHeight_family_uniform_realizedStripChart_of_regular
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary),
        TrineSpatialOffCenterRegularity u δ →
        ∃ C : StripChart D input output 4 δ,
          C.Realized D input output (B false) (B true) ∧
          NativeInterface.V2.stripPoint D input output ⟨u, hu⟩ ∈ C.quotientChart.target := by
  obtain ⟨κO, hκO, hOpen⟩ :=
    exists_trineHeight_family_uniform_open_spatialSectionCharts ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨min κO γ, lt_min hκO hγ, fun D hH hRound δ hδ hδκ input output u hu r ↦ ?_⟩
  obtain ⟨T, _, background, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, _,
      hReal, hFD, hFred, hNative⟩ :=
    hOpen D hH hRound input output u hu δ hδ (hδκ.trans_le (min_le_left _ _))
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  have hSurj : Surjective (S.spatialLinearization background U hU g f hG hF) := by
    rw [← hFD.fderiv]
    exact r.centered_derivative_onto T S hδ.le hTube hMap background hJet U hU hG hF hBg
  let rate := (δ + γ) / 2
  have hδγ : δ < γ := hδκ.trans_le (min_le_right _ _)
  have hδrate : δ < rate := by dsimp [rate]; linarith
  have hrateγ : rate < γ := by dsimp [rate]; linarith
  have hrate : 0 < rate := hδ.trans hδrate
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  have hEnds (v : Strip D input output) := exists_trineSpatialAmbientChordJets_of_decay v hrate
    (hDecay D hH hRound input output v rate hrate hrateγ) a ha
  obtain ⟨_, _, _, _, C, _, hC, hTarget⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular u T hu hδ.le hδrate hEnds
      S hTube background hJet U hU hG hF hBg hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, _, r₀, hr₀, _, hMap₀, hCenter⟩ :=
          hNative N₀ hN₀ hN₀₀
        exact ⟨N, hN, hN₀', hSub, r₀, hr₀, hMap₀, hCenter⟩)
  exact ⟨C, hC, hTarget⟩

end JainFirst.Pairwise.TrineAmbient
