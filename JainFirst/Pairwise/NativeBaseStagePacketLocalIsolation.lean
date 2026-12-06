module

public import JainFirst.Pairwise.NativeBaseStagePacketLocalFredholm
public import JainFirst.Pairwise.TrineSpatialIsolatedIndex
public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! The selected weight of the actual packet already lies below the actual
strip decay rate. For one given canonical full chart at that weight, this
supplies the literal physical translation vector and forward phase slice,
so native isolation gives index one on that same completed operator. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis TrineReindex TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- At the given positive rate above the retained weight, isolation computes
the derivative index of the actual supplied centered spatial chart. -/
theorem trineSpatial_fixedLinearization_index_one_of_decay
    {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i)
      (T.coords i).matrix)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    {δ γ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T) (hMap : S.map 0 = u.map)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D) (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D) (U ×ˢ ball (0 : Fibre) S.radius))
    (hJet : ∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (hBg : background ∈ boundedCompositionDomain U)
    (hFred : (S.spatialLinearization background U hU _ _ hG hF).IsFredholm)
    (hOnto : Surjective (S.spatialLinearization background U hU _ _ hG hF))
    (hiso : IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output))) :
    (S.spatialLinearization background U hU _ _ hG hF).index = 1 := by
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let sec := S.spatialSection background U hU g f hG hF
  let L := S.spatialLinearization background U hU g f hG hF
  have hDer := S.spatialSection_hasFDerivAt_zero background U hU g f hG hF hBg
  have hzero : sec 0 = 0 := S.spatialSection_zero background U hU g f hG hF
  have hγ := hδ.trans hδγ
  obtain ⟨orbit, hRaw, _, hKernel⟩ := exists_trineSpatialNativeTranslationOrbit_of_decay
    u T hu hδγ hγ hDecay a ha S hTube background U hU hBg hJet hG hF
  obtain ⟨slice, phase, radius, hradius, hPhaseC, hPhaseD, _, hPhase₀, hPhaseDer,
    hShift, hRead, hNorm⟩ := exists_trineSpatialNativePhaseSlice u T S hTube hu
  obtain ⟨N, hN, hN₀, hNS, r, hr, hrInj, hrMap, hr₀⟩ :=
    exists_trineSpatialSectionZero_nonstationary_representation u T S hu hTube hMap hCert
      hγ hDecay a ha hδ background hJet U hU hG hF hBg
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
  exact stripIndex_eq_one_of_forward_slice hN' hN'₀ hSec hzero
    slice L hDer orbit (hNorm orbit hRaw) hKernel hFred hOnto q hq hqInj hIsolated

/-- For every weight admitted by the original pair, the actual given
canonical centered chart of an isolated moving factor has Fredholm index
one. The computable comparison uses equality of the two completed
linearizations on the same transport and true background, not chart
substitution or a conjectured equality of their indices. -/
theorem trineHeight_fixedChart_index_one_of_pairAcceptance
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) j)
      (T.coords j).matrix)
    (r : TrineSpatialOffCenterRegularity u δ)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T) (hMap : S.map 0 = u.map)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map (F.data aL))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map (F.data aL))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hJet : ∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (hBg : background ∈ boundedCompositionDomain U)
    (hIso : IsOpen ({stripPoint (F.data aL) input output ⟨u, hu⟩}
      : Set (Floer.StripModuli input output))) :
    let c := S.spatialSectionChart background U hU _ _ hG hF (F.data aL) input output
    (fderiv ℝ c.sectionMap 0).IsFredholm ∧
      Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 1 := by
  obtain ⟨n, hIndex⟩ := trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc u T hCert
  obtain ⟨back', S', U', hU', hG', hF', hJet', hBg', _, _, _, _, _, hFred', _⟩ := hIndex
  have hEq := trineSpatialLinearization_eq u T S S' background back' U U' hU hU' hG hF hG' hF'
    hBg hBg' hJet hJet'
  have hFred : (S.spatialLinearization background U hU _ _ hG hF).IsFredholm := hEq.symm ▸ hFred'
  obtain ⟨_, hδ, _, _, _, _, _, _, hDecay, _, _⟩ := hAcc
  obtain ⟨γ, hδγ, _, hDecay'⟩ := (hDecay input output).exists_rate
  let k := trineHeightEndLabels ε hε hπ (F.height aL) input output
  have ha := trineHeightEndLabels_apply ε hε hπ (F.height aL) input output
  have hD := S.spatialSection_hasFDerivAt_zero background U hU _ _ hG hF hBg
  have hO := r.centered_derivative_onto T S hδ.le hTube hMap background hJet U hU hG hF hBg
  have hOnto : Surjective (S.spatialLinearization background U hU _ _ hG hF) := by
    rwa [hD.fderiv] at hO
  have hOne := trineSpatial_fixedLinearization_index_one_of_decay u hu T hCert
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hδ hδγ (hDecay' u)
    S hTube hMap background U hU hG hF hJet hBg hFred hOnto hIso
  let sec := S.spatialSection background U hU _ _ hG hF
  change (fderiv ℝ sec 0).IsFredholm ∧ Surjective (fderiv ℝ sec 0) ∧ (fderiv ℝ sec 0).index = 1
  dsimp only [sec]
  rw [hD.fderiv]
  exact ⟨hFred, hOnto, hOne⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.trineSpatial_fixedLinearization_index_one_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.trineSpatial_fixedLinearization_index_one_of_decay

/-- info: 'JainFirst.Pairwise.NativeBaseStage.trineHeight_fixedChart_index_one_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.trineHeight_fixedChart_index_one_of_pairAcceptance
