module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
public import JainFirst.Pairwise.TrineSpatialZeroRepresentation
public import JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.Native.StripForwardPhaseSlice
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripTopologyCore

/-!
# Index one for every regular spatial realization of an isolated strip

The realization used by the relative integer-index theorem can be fed
directly into the forward-slice argument. It need not agree with an
independently chosen chart, since every clause below is attached to the
same given witness of `TrineSpatialSectionHasIndex`.
-/

@[expose] public noncomputable section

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
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "J₀" => triangleProductStructure

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}

/-- One interval is chosen before the compatible datum, the strip and its
certified transport. Every regular actual spatial index witness at an
isolated nonstationary orbit then has index one. -/
theorem exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
      ∀ n : ℤ, TrineSpatialSectionHasIndex u T δ n → TrineSpatialRegularity u T δ →
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
        n = 1 := by
  obtain ⟨κ, hκ, hPhase⟩ := exists_trineHeight_uniform_nativeTranslationPhase ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u hu T hCert n hIndex hRegular hiso ↦ ?_⟩
  have hDecayU := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, _,
    _, hDer, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let sec := S.spatialSection background U hU g f hG hF
  let L := S.spatialLinearization background U hU g f hG hF
  have hzero : sec 0 = 0 := S.spatialSection_zero background U hU g f hG hF
  have hOnto : Surjective L := hRegular background S U hU hG hF hJet hBg
  obtain ⟨orbit, slice, phase, radius, _, _, hKernel, hNorm, hradius,
    hPhaseC, hPhaseD, _, hPhase₀, hPhaseDer, hShift, hRead⟩ :=
    hPhase D hH hRound input output u hu T δ hδ hδκ S hTube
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
  have hSec : ContDiffOn ℝ 1 sec N' :=
    ((S.spatialSection_smooth background U hU g f hG hF hBg).mono
      (hN'N.trans hNS)).of_le (by simp)
  have hOne := stripIndex_eq_one_of_forward_slice hN' hN'₀ hSec hzero
    slice L hDer orbit hNorm hKernel hFred hOnto q hq hqInj hIsolated
  exact hI.symm.trans hOne

/-- The fixed-datum form of the common family interval. -/
theorem exists_prescribedHeight_uniform_spatialIndex_one_of_isolated
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
      ∀ n : ℤ, TrineSpatialSectionHasIndex u T δ n → TrineSpatialRegularity u T δ →
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
        n = 1 := by
  obtain ⟨κ, hκ, h⟩ := exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated ε hε hπ
  exact ⟨κ, hκ, h D hH hRound⟩

end JainFirst.Pairwise.TrineAmbient
