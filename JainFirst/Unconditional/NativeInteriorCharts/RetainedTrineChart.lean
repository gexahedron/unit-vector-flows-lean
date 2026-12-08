module

public import JainFirst.Unconditional.NativeInteriorCharts.ChartIndex
public import JainFirst.Pairwise.NativeBaseStagePacketLocalFredholm
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
public import JainFirst.Native.StripChartIndexTwoRealCoordinate
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm

/-! The original local-S trine packet gives a centered realized chart on
the same true spatial section carrying the full Fredholm index. The
packet's own two end gaps and uniform decay are enough, so no extra
restriction on the already selected weight is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
  {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}

local notation "D" => F.data aL

/-- Realize the exact native chart associated to this actual full
section: its original weighted plane carrier, complete end paths, and
full center derivative index are preserved. -/
theorem retained_trine_realizedChart_of_actualIndex
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (u : Strip D input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hIndex : TrineSpatialSectionHasIndex u T δ n) :
    ∃ C : StripChart (I := I₃) (M := TrineProduct) D input output 4 δ,
      C.Realized D input output (trineArcBrane false) (trineArcBrane true) ∧
      C.planes = trineSpatialPlanes u.map T (trineSpatialStripEdges u) ∧
      C.map 0 = u.map ∧ 0 ∈ C.region ∧ C.sectionMap 0 = 0 ∧
      (∀ b t, C.map b (chordStart,t) = u.map (chordStart,t) ∧
        C.map b (chordFinish,t) = u.map (chordFinish,t)) ∧
      (fderiv ℝ C.sectionMap 0).index = n := by
  obtain ⟨_, hAcc, hOff⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  obtain ⟨_, hδ, _, _, _, _, _, _, hDecay, _, _⟩ := hAcc
  obtain ⟨γ, hδγ, _, hDecay'⟩ := (hDecay input output).exists_rate
  have hγ := hδ.trans hδγ
  let k := trineHeightEndLabels ε hε hπ (F.height aL) input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ (F.height aL) input output
  have hEnds (v : Strip D input output) := exists_trineSpatialAmbientChordJets_of_decay
    v hγ (hDecay' v) a ha
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEndMap,
    hReal, hFD, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  obtain ⟨r⟩ := hOff input output u hu
  have hSurj : Surjective (S.spatialLinearization background U hU
      (trineSpatialResidualPrincipal u.map D) (trineSpatialResidualZeroth u.map D) hG hF) := by
    rw [← hFD.fderiv]
    exact r.centered_derivative_onto T S hδ.le hTube hMap background hJet U hU hG hF hBg
  have hCover := exists_trineSpatialTube_native_map_ball u T hδγ S hTube background hJet hEnds
  obtain ⟨N, _, hN₀, _, C, hCSection, hC, _⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular u T hu hδ.le hδγ hEnds
      S hTube background hJet U hU hG hF hBg hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, r₀, hr₀, _, hMap₀, hCenter⟩ :=
          exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
            u T S hu hTube hMap hCert hγ (hDecay' u) a ha hδ background hJet U hU hG hF hBg
            hFred N₀ hN₀ hN₀₀ hCover
        exact ⟨N, hN, hN₀', hSub, r₀, hr₀, hMap₀, hCenter⟩)
  have hZero : c.sectionMap 0 = 0 := S.spatialSection_zero background U hU g f hG hF
  have hFull : (fderiv ℝ c.sectionMap 0).index = n := by
    rw [hFD.fderiv]
    exact hI
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    exact ⟨⟨c.restrict N, slice, orbit, represent, quotientChart⟩,
      hC, rfl, hMap, hN₀, hZero, hEndMap, hFull⟩

/-- At the exact native orbit of the given strip, a locally one-dimensional
open class subspace detects the original full index, with the original
weight and the same certified spatial carrier. -/
theorem retained_trine_localInterval_iff_actualIndex_two
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (u : Strip D input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hIndex : TrineSpatialSectionHasIndex u T δ n)
    {B : Set (Floer.StripModuli input output)} (hB : IsOpen B)
    (huB : stripPoint D input output ⟨u,hu⟩ ∈ B) :
    LocalOpenModel (⟨stripPoint D input output ⟨u,hu⟩,huB⟩ : B) ℝ ↔ n = 2 := by
  obtain ⟨c,hReal,_,hMap,h₀,hz,_,hFull⟩ :=
    retained_trine_realizedChart_of_actualIndex F aL hPacket u hu T hCert hIndex
  have hq := c.quotient_zero_eq_stripPoint hReal u hu hMap h₀ hz
  have hcB : c.quotientChart ⟨0,hz⟩ ∈ B := hq.symm ▸ huB
  have h := localIntervalAt_zero_iff_full_index_two c hReal h₀ hz hB hcB
  have he : (⟨c.quotientChart ⟨0,hz⟩,hcB⟩ : B) =
      ⟨stripPoint D input output ⟨u,hu⟩,huB⟩ := Subtype.ext hq
  rwa [he, hFull] at h

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_trine_realizedChart_of_actualIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_trine_realizedChart_of_actualIndex

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_trine_localInterval_iff_actualIndex_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_trine_localInterval_iff_actualIndex_two
