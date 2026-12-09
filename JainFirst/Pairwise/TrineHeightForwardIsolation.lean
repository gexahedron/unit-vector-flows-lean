module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialZeroRepresentation
public import JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
public import JainFirst.Pairwise.TrineHeightParityAcceptance
public import JainFirst.Native.StripForwardPhaseSlice
import all JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripTopologyCore

/-!
# Index one and the four-chord degree of isolated first-height strips

The same certified spatial transport supplies the actual completed section,
its Fredholm derivative, the boundary-index comparison, a genuine normalized
translation kernel, and a continuous injective native realization of zeros.
Surjectivity and native isolation therefore force full index one. No open
image or complete nearby recovery of native strips is required.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis TrineReindex
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}

/-- At one common positive interval of weights, every native nonstationary
first-height strip has an actual realized Fredholm section with the correct
four-chord parity. For that same section, surjectivity and isolation of the
native orbit imply index one and opposite endpoint degrees. -/
theorem exists_prescribedHeight_uniform_forwardIsolation
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary),
      ∃ c : StripSectionChart D input output 4 δ,
        c.SectionRealized D input output (B false) (B true) ∧
        0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
        (fderiv ℝ c.sectionMap 0).IsFredholm ∧
        ((fderiv ℝ c.sectionMap 0).index : ZMod 2) =
          trineHeightChordDegree ε hε hπ hH input - trineHeightChordDegree ε hε hπ hH output ∧
        (Surjective (fderiv ℝ c.sectionMap 0) →
          IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
          (fderiv ℝ c.sectionMap 0).index = 1 ∧
          trineHeightChordDegree ε hε hπ hH input =
            trineHeightChordDegree ε hε hπ hH output + 1) := by
  obtain ⟨κ₀, hκ₀, hInv⟩ := exists_trineSpatial_height_uniformEndGap ε hε hπ hH hRound
  obtain ⟨γ₀, hγ₀, hPhase⟩ := exists_trineHeight_uniform_nativeTranslationPhase ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨min κ₀ γ₀, lt_min hκ₀ hγ₀, fun δ hδ hδκ input output u hu ↦ ?_⟩
  have hδκ₀ : δ < κ₀ := hδκ.trans_le (min_le_left _ _)
  have hδγ₀ : δ < γ₀ := hδκ.trans_le (min_le_right _ _)
  have hIndexed : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified
    (trineSpatialIndexedMap u.map) hIndexed
  have hDecayU := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hCert hg hDecayU
  obtain ⟨hTrans, hEndInv⟩ := hInv input output u T R
  obtain ⟨index, hIndex, hBoundary⟩ := R.actualSection_boundaryIndex ε hH hCert hg hDecayU
    ha hRound hδ hδκ₀ hTrans hEndInv
  have hParity := hBoundary.absoluteParity R ε hε hπ hH ha
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, _,
    hReal, hDer, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let sec := S.spatialSection background U hU g f hG hF
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  have hzero : sec 0 = 0 := S.spatialSection_zero background U hU g f hG hF
  have hActualFred : (fderiv ℝ c.sectionMap 0).IsFredholm := by rwa [hDer.fderiv]
  have hActualParity : ((fderiv ℝ c.sectionMap 0).index : ZMod 2) =
      trineHeightChordDegree ε hε hπ hH input - trineHeightChordDegree ε hε hπ hH output := by
    rw [hDer.fderiv, hI]
    simpa only [trineHeightChordDegree, k, trineHeightEndLabels, Bool.false_eq_true, ↓reduceIte]
      using hParity
  refine ⟨c, hReal, S.zero_mem_core, hMap, hzero, hDer.differentiableAt.hasFDerivAt,
    hActualFred, hActualParity, ?_⟩
  intro hOnto hiso
  obtain ⟨orbit, slice, phase, radius, _, _, hKernel, hNorm, hradius,
    hPhaseC, hPhaseD, _, hPhase₀, hPhaseDer, hShift, hRead⟩ :=
    hPhase D hH hRound input output u hu T δ hδ hδγ₀ S hTube
      background U hU hBg hJet hG hF
  obtain ⟨N, hN, hN₀, hNS, r, hr, hrInj, hrMap, hr₀⟩ :=
    exists_trineSpatialSectionZero_nonstationary_representation u T S hu hTube hMap hCert
      hg hDecayU (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha
      hδ background hJet U hU hG hF hBg
  let native : {w : Strip D input output // w.Nonstationary} := ⟨u, hu⟩
  have hrCentre : ∃ b, b.val = 0 ∧ r b = native := by
    obtain ⟨b, hb, hrb⟩ := hr₀
    exact ⟨b, hb, Subtype.ext hrb⟩
  have hPositive : 0 < deriv (fun a ↦ phase a u.map) 0 := by
    rw [hPhaseDer.deriv]
    norm_num
  obtain ⟨N', hN', hN'₀, hN'N, r', hr', hr'Inj, hr'Map, hr'₀, hq, hqInj⟩ :=
    exists_stripPhase_forwardSlice D input output native S.map sec N hN hN₀
      (S.continuousOn_map.mono hNS) r hr hrInj hrMap hrCentre slice phase
      hPhaseC hPhaseD hPhase₀ hPositive hShift (ball u.map radius) isOpen_ball
      (mem_ball_self hradius) (fun b hb hball ↦ hRead b (hNS hb) hball)
  let W := StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  let Z := {b : W // b ∈ N' ∧ sec b = 0}
  let Zs := {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0}
  let q : Zs → Floer.StripModuli input output := fun b ↦
    stripPoint D input output (r' ⟨b.val.val, b.property⟩)
  let z₀ : Z := ⟨0, hN'₀, hzero⟩
  have hrCentre' : r' z₀ = native := by
    obtain ⟨b, hb, hrb⟩ := hr'₀
    have heq : z₀ = b := Subtype.ext hb.symm
    rw [heq]
    exact hrb
  have hIsolated : IsOpen ({q ⟨⟨0, map_zero slice⟩, hN'₀, hzero⟩} :
      Set (Floer.StripModuli input output)) := by
    change IsOpen ({stripPoint D input output (r' z₀)} : Set (Floer.StripModuli input output))
    rw [hrCentre']
    exact hiso
  have hKernel' : fderiv ℝ c.sectionMap 0 orbit = 0 := by
    rw [hDer.fderiv]
    exact hKernel
  have hSec : ContDiffOn ℝ 1 sec N' :=
    ((S.spatialSection_smooth background U hU g f hG hF hBg).mono
      (hN'N.trans hNS)).of_le (by simp)
  have hOne := stripIndex_eq_one_of_forward_slice hN' hN'₀ hSec hzero
    slice (fderiv ℝ c.sectionMap 0) hDer.differentiableAt.hasFDerivAt
    orbit hNorm hKernel' hActualFred hOnto q hq hqInj hIsolated
  refine ⟨hOne, ?_⟩
  have hDiff : trineHeightChordDegree ε hε hπ hH input -
      trineHeightChordDegree ε hε hπ hH output = 1 := by
    simpa only [hOne, Int.cast_one] using hActualParity.symm
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hDiff)

end JainFirst.Pairwise.TrineAmbient
