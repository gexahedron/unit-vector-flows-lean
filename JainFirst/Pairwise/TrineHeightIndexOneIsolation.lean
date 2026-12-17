module

public import JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Algebra.Module.Submodule.Defs
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Actual index one gives isolation in the original trine quotient

The literal translation slice of a realized native chart has surjective
Fredholm derivative and index one less than the full derivative. At full
index one its zero is isolated, and the original quotient chart takes that
open singleton to the actual native orbit.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 15000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => ℝ × ℝ
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators} {δ : ℝ}

/-- The inherited norm with precisely the group and topology of the
literal slice subtype used by the native chart. -/
@[instance_reducible] private def trineSliceNormedAddCommGroup
    (C : StripChart D input output 4 δ) : NormedAddCommGroup C.slice.ker := by
  let N := C.slice.ker.normedAddCommGroup
  have htop : (inferInstance : TopologicalSpace C.slice.ker) =
      N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
  exact
    { toNorm := N.toNorm
      toAddCommGroup := C.slice.ker.addCommGroup
      toMetricSpace := N.toMetricSpace.replaceTopology htop
      dist_eq := N.dist_eq }

attribute [local instance] trineSliceNormedAddCommGroup

/-- The inherited real action on the same literal native slice. -/
@[instance_reducible] private def trineSliceNormedSpace
    (C : StripChart D input output 4 δ) : NormedSpace ℝ C.slice.ker := by
  exact
    { __ := C.slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : StripW1p δ C.planes 4) }

attribute [local instance] trineSliceNormedSpace

/-- Full index one at an actual realized chart zero implies an open
singleton in the original native quotient. The index is that of the
same full-state derivative appearing in the original realization. -/
theorem trineStripChart_isolated_of_index_one
    (C : StripChart D input output 4 δ)
    (hC : C.Realized D input output (B false) (B true))
    (b : {x : C.slice.ker // C.sectionMap x.val = 0})
    (hb : b ∈ C.quotientChart.source)
    (hOne : (fderiv ℝ C.sectionMap b.val.val).index = 1) :
    IsOpen ({C.quotientChart b} : Set (Floer.StripModuli input output)) := by
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace C.slice.ker := C.slice.isClosed_ker.completeSpace_coe
  have hSource := hC.2.2.1
  have hbRegion : b.val.val ∈ C.region := by rwa [hSource] at hb
  obtain ⟨_, _, hFD, hSurj, hIndex⟩ := hC.2.2.2.2 b.val.val hbRegion b.property
  obtain ⟨_, _, _, _, hFred, hSliceIndex, _⟩ := hIndex
  let L : C.slice.ker →L[ℝ] StripLp (E := Fibre) 4 :=
    (fderiv ℝ C.sectionMap b.val.val).comp C.slice.ker.subtypeL
  have hInclusion : HasFDerivAt
      (C.slice.ker.subtypeL : C.slice.ker → StripW1p δ C.planes 4)
      C.slice.ker.subtypeL b.val :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) C.slice.ker.subtypeL (x := b.val)
  have hFDslice : HasFDerivAt (fun x : C.slice.ker ↦ C.sectionMap x.val) L b.val := by
    exact HasFDerivAt.comp (𝕜 := ℝ) b.val hFD hInclusion
  have hZero : ContinuousLinearMap.index (𝕜 := ℝ) (E := C.slice.ker)
      (F := StripLp (E := Fibre) 4) L = 0 := by
    rw [hSliceIndex, hOne]
    norm_num
  have hAcc : ¬ AccPt b.val (𝓟 {x : C.slice.ker | C.sectionMap x.val = 0}) :=
    not_accPt_levelSet_of_index_eq_zero hFDslice
      (LinearMap.range_eq_top.mpr hSurj) hFred.finite_ker hZero
  have hIsolated : IsOpen ({b} : Set {x : C.slice.ker // C.sectionMap x.val = 0}) := by
    apply (isOpen_singleton_iff_punctured_nhds b).mpr
    apply (nhds_ne_subtype_eq_bot_iff
      (S := {x : C.slice.ker | C.sectionMap x.val = 0}) (x := b)).mpr
    exact not_neBot.mp hAcc
  simpa only [image_singleton] using C.quotientChart.isOpen_image_of_subset_source
    hIsolated (singleton_subset_iff.mpr hb)

/-- A realized chart whose actual center map is the given strip takes
index-one isolation at zero to that strip's native translation class. -/
theorem trineStripChart_isolated_at_zero_of_index_one
    (C : StripChart D input output 4 δ)
    (hC : C.Realized D input output (B false) (B true))
    (u : Strip D input output) (hu : u.Nonstationary)
    (hRegion : (0 : StripW1p δ C.planes 4) ∈ C.region)
    (hZero : C.sectionMap 0 = 0) (hMap : C.map 0 = u.map)
    (hOne : (fderiv ℝ C.sectionMap 0).index = 1) :
    IsOpen ({NativeInterface.V2.stripPoint D input output ⟨u, hu⟩} :
      Set (Floer.StripModuli input output)) := by
  let b : {x : C.slice.ker // C.sectionMap x.val = 0} := ⟨0, hZero⟩
  let b' : {x : C.slice.ker // x.val ∈ C.region ∧ C.sectionMap x.val = 0} :=
    ⟨0, hRegion, hZero⟩
  have hb : b ∈ C.quotientChart.source := by
    rw [hC.2.2.1]
    exact hRegion
  have hPoint : C.quotientChart b =
      NativeInterface.V2.stripPoint D input output ⟨u, hu⟩ := by
    have hRead := hC.2.2.2.1 b'
    change C.quotientChart b =
      NativeInterface.V2.stripPoint D input output (C.represent b') at hRead
    rw [hRead]
    apply Quotient.sound
    refine ⟨0, fun s t ↦ ?_⟩
    rw [add_zero]
    exact congrArg (fun m ↦ m (stripParameter s, t)) ((hC.2.1 b').trans hMap)
  have hIsolated := trineStripChart_isolated_of_index_one C hC b hb hOne
  rwa [hPoint] at hIsolated

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 80000

/-- One interval precedes the compatible datum. Every regular actual
nonstationary strip with a certified index-one realization is isolated
in the original native quotient at that same weight. The new quotient
chart's derivative is identified with the supplied index through actual
spatial derivative uniqueness and the same-ended relative comparison. -/
theorem exists_trineHeight_family_uniform_isolated_of_actualIndex_one
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
        TrineSpatialSectionHasIndex u T δ 1 → TrineSpatialOffCenterRegularity u δ →
        IsOpen ({NativeInterface.V2.stripPoint D input output ⟨u, hu⟩} :
          Set (Floer.StripModuli input output)) := by
  obtain ⟨κO, hκO, hOpen⟩ :=
    exists_trineHeight_family_uniform_open_spatialSectionCharts ε hε hπ
  obtain ⟨κI, hκI, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨min κO (min κI γ), lt_min hκO (lt_min hκI hγ),
    fun D hH hRound δ hδ hδκ input output u hu T hCert hIndex r ↦ ?_⟩
  have hδO : δ < κO := hδκ.trans_le (min_le_left _ _)
  have hδI : δ < κI :=
    hδκ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδγ : δ < γ :=
    hδκ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T₀, hCert₀, background, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, _,
      hReal, hFD, hFred, hNative⟩ := hOpen D hH hRound input output u hu δ hδ hδO
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  have hOne : (S.spatialLinearization background U hU g f hG hF).index = 1 := by
    obtain ⟨m, n, hm, hn, _, hEnergy⟩ :=
      hRelative D hH hRound δ hδ hδI input output u u T₀ T hCert₀ hCert
    have hnOne : n = 1 := TrineSpatialSectionHasIndex.unique u T hn hIndex
    have hmn : m = n := by
      have hMul : Real.pi * ((m - n : ℤ) : ℝ) = 0 := by
        simpa only [sub_self] using hEnergy.symm
      have hCast : ((m - n : ℤ) : ℝ) = 0 :=
        (mul_eq_zero.mp hMul).resolve_left Real.pi_ne_zero
      have hDiff : m - n = 0 := by exact_mod_cast hCast
      exact sub_eq_zero.mp hDiff
    have hmOne : m = 1 := hmn.trans hnOne
    obtain ⟨background', R, V, hV, hG', hF', hJet', hBg', _, _, _, _, _, _, hm⟩ := hm
    rw [trineSpatialLinearization_eq u T₀ S R background background' U V hU hV
      hG hF hG' hF' hBg hBg' hJet hJet', hm, hmOne]
  have hSurj : Surjective (S.spatialLinearization background U hU g f hG hF) := by
    rw [← hFD.fderiv]
    exact r.centered_derivative_onto T₀ S hδ.le hTube hMap background hJet U hU hG hF hBg
  let rate := (δ + γ) / 2
  have hδrate : δ < rate := by dsimp [rate]; linarith
  have hrateγ : rate < γ := by dsimp [rate]; linarith
  have hrate : 0 < rate := hδ.trans hδrate
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  have hEnds (v : Strip D input output) := exists_trineSpatialAmbientChordJets_of_decay v hrate
    (hDecay D hH hRound input output v rate hrate hrateγ) a ha
  obtain ⟨N, _, hN₀, _, C, hCSection, hC, _⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular u T₀ hu hδ.le hδrate hEnds
      S hTube background hJet U hU hG hF hBg hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, _, r₀, hr₀, _, hMap₀, hCenter⟩ :=
          hNative N₀ hN₀ hN₀₀
        exact ⟨N, hN, hN₀', hSub, r₀, hr₀, hMap₀, hCenter⟩)
  have hZero : c.sectionMap 0 = 0 := S.spatialSection_zero background U hU g f hG hF
  have hIndexFull : (fderiv ℝ c.sectionMap 0).index = 1 := by
    rw [hFD.fderiv]
    exact hOne
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    exact trineStripChart_isolated_at_zero_of_index_one _ hC u hu hN₀ hZero hMap hIndexFull


end JainFirst.Pairwise.TrineAmbient
