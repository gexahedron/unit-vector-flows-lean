module

public import JainFirst.Pairwise.TrineSpatialGluingNativeIndex
public import JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice
public import JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Algebra.Module.Submodule.Defs
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Index two in the actual native translation quotient

The existing native open-chart construction gives a realized quotient
chart at an exact recovered strip. Its full derivative is the original
geometric derivative, whose index is forced to be two by the original
pair class. The derivative of the literal quotient slice is surjective,
Fredholm, and has one-dimensional kernel. No gluing collar is asserted.
-/

public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 140000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}

/-- A realized chart in the original native quotient at the recovered
strip. Its literal full and sliced derivatives have kernel dimensions
two and one. The quotient chart is an actual open partial homeomorphism,
with the original map, weight, branes and endpoint paths. -/
structure TrineSpatialGluingNativeQuotientData (g : Strip D input output) (δ : ℝ) where
  native : TrineSpatialGluingNativeIndexData g δ
  chart : StripChart (I := I₃) (M := TrineProduct) D input output 4 δ
  realized : chart.Realized D input output (trineArcBrane false) (trineArcBrane true)
  point_mem : stripPoint D input output ⟨g, native.nonstationary⟩ ∈ chart.quotientChart.target
  planes_eq : chart.planes = trineSpatialPlanes g.map native.transport (trineSpatialStripEdges g)
  map_zero : chart.map 0 = g.map
  zero_mem : 0 ∈ chart.region
  section_zero : chart.sectionMap 0 = 0
  ends : ∀ b t, chart.map b (chordStart, t) = g.map (chordStart, t) ∧
    chart.map b (chordFinish, t) = g.map (chordFinish, t)
  full_fredholm : (fderiv ℝ chart.sectionMap 0).IsFredholm
  full_surjective : Surjective (fderiv ℝ chart.sectionMap 0)
  full_index : (fderiv ℝ chart.sectionMap 0).index = 2
  full_kernel_dim : Module.finrank ℝ (fderiv ℝ chart.sectionMap 0).ker = 2
  sliced_fredholm : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := chart.slice.ker)
    (F := StripLp (E := Fibre) 4) ((fderiv ℝ chart.sectionMap 0).comp chart.slice.ker.subtypeL)
  sliced_surjective : Surjective ((fderiv ℝ chart.sectionMap 0).comp chart.slice.ker.subtypeL)
  sliced_index : ContinuousLinearMap.index (𝕜 := ℝ) (E := chart.slice.ker)
    (F := StripLp (E := Fibre) 4) ((fderiv ℝ chart.sectionMap 0).comp chart.slice.ker.subtypeL) = 1
  sliced_kernel_dim : Module.finrank ℝ
    ((fderiv ℝ chart.sectionMap 0).comp chart.slice.ker.subtypeL).ker = 1

/-- The actual realized quotient slice has the Fredholm index and
kernel dimension forced by its full native derivative. -/
private theorem gluingNativeQuotientData_of_realized
    {g : Strip D input output} (native : TrineSpatialGluingNativeIndexData g δ)
    (C : StripChart (I := I₃) (M := TrineProduct) D input output 4 δ)
    (hC : C.Realized D input output (trineArcBrane false) (trineArcBrane true))
    (hMem : stripPoint D input output ⟨g, native.nonstationary⟩ ∈ C.quotientChart.target)
    (hPlanes : C.planes = trineSpatialPlanes g.map native.transport (trineSpatialStripEdges g))
    (hMap : C.map 0 = g.map) (hN₀ : 0 ∈ C.region) (hZero : C.sectionMap 0 = 0)
    (hEnds : ∀ b t, C.map b (chordStart, t) = g.map (chordStart, t) ∧
      C.map b (chordFinish, t) = g.map (chordFinish, t))
    (hFred : (fderiv ℝ C.sectionMap 0).IsFredholm)
    (hSurj : Surjective (fderiv ℝ C.sectionMap 0))
    (hFull : (fderiv ℝ C.sectionMap 0).index = 2) :
    Nonempty (TrineSpatialGluingNativeQuotientData g δ) := by
  obtain ⟨_, _, _, _, hSReal⟩ := hC.2.2.2.2 0 hN₀ hZero
  obtain ⟨hNorm, hKernel, _, _, _, _, _⟩ := hSReal
  obtain ⟨hFullKer, hSFred, hSOn, hSOne, hSliceKer⟩ :=
    trineGluing_full_and_sliced_dimensions_of_index_two
      (fderiv ℝ C.sectionMap 0) C.slice _ hFred hSurj hFull hNorm hKernel
  exact ⟨{
    native := native
    chart := C
    realized := hC
    point_mem := hMem
    planes_eq := hPlanes
    map_zero := hMap
    zero_mem := hN₀
    section_zero := hZero
    ends := hEnds
    full_fredholm := hFred
    full_surjective := hSurj
    full_index := hFull
    full_kernel_dim := hFullKer
    sliced_fredholm := hSFred
    sliced_surjective := hSOn
    sliced_index := hSOne
    sliced_kernel_dim := hSliceKer }⟩

/-- A common interval produces an actual native quotient chart with
one-dimensional sliced kernel from the original pair class and retained
generic regularity. Neither a native chart nor its index is assumed. -/
theorem exists_trineHeight_family_uniform_gluingNativeIndexQuotient
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (a b : HamiltonianChord D globalTrine globalEquators) (g : Strip D a b),
        g.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity g δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
      ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
        {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
        (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (g : Strip D input output), g.Nonstationary →
        g.polygonClass = L.representative.polygonClass + R.representative.polygonClass →
        Nonempty (TrineSpatialGluingNativeQuotientData g δ) := by
  obtain ⟨κO, hκO, hOpen⟩ :=
    exists_trineHeight_family_uniform_open_spatialSectionCharts ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨min κO γ, lt_min hκO hγ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R g hg hClass ↦ ?_⟩
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds,
    hReal, hFD, hFred, hNative⟩ :=
    hOpen D hH hRound input output g hg δ hδ (hδκ.trans_le (min_le_left _ _))
  let G := trineSpatialResidualPrincipal g.map D
  let F := trineSpatialResidualZeroth g.map D
  let c := S.spatialSectionChart b U hU G F hG hF D input output
  let A := S.spatialLinearization b U hU G F hG hF
  have hIndex : TrineSpatialSectionHasIndex g T δ A.index :=
    ⟨b, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEnds, hReal, hFD, hFred, rfl⟩
  have hTwo : A.index = 2 :=
    trineSpatial_actualIndex_two_of_original_pair_class hAdd L R g T A.index hCert hIndex hClass
  have hIndexTwo : TrineSpatialSectionHasIndex g T δ 2 := hTwo ▸ hIndex
  obtain ⟨reg⟩ := hRegular input output g hg
  have hReg := reg.regularity_of_nativeIndex T hδ.le hIndexTwo
  have hSurj : Surjective A := hReg b S U hU hG hF hJet hBg
  let native : TrineSpatialGluingNativeIndexData g δ := ⟨hg, T, hCert, hIndexTwo, hReg⟩
  have hδγ : δ < γ := hδκ.trans_le (min_le_right κO γ)
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrγ : rate < γ := by dsimp [rate]; linarith
  have hr : 0 < rate := hδ.trans hδr
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  have hDecayEnds (v : Strip D input output) := exists_trineSpatialAmbientChordJets_of_decay v hr
    (hDecay D hH hRound input output v rate hr hrγ) a ha
  obtain ⟨N, _, hN₀, _, C, hCSection, hC, hMem⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular g T hg hδ.le hδr hDecayEnds
      S hTube b hJet U hU hG hF hBg hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, _, r₀, hr₀, _, hMap₀, hCenter⟩ :=
          hNative N₀ hN₀ hN₀₀
        exact ⟨N, hN, hN₀', hSub, r₀, hr₀, hMap₀, hCenter⟩)
  have hZero : c.sectionMap 0 = 0 := S.spatialSection_zero b U hU G F hG hF
  have hDeriv : fderiv ℝ c.sectionMap 0 = A := hFD.fderiv
  have hFull : (fderiv ℝ c.sectionMap 0).index = 2 := by rw [hDeriv]; exact hTwo
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    exact gluingNativeQuotientData_of_realized native
      ⟨c.restrict N, slice, orbit, represent, quotientChart⟩ hC hMem rfl hMap hN₀ hZero hEnds
      (hDeriv.symm ▸ hFred) (hDeriv.symm ▸ hSurj) hFull

end JainFirst.Pairwise.TrineAmbient
