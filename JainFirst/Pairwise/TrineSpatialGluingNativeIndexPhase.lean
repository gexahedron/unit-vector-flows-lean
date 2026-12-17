module

public import JainFirst.Pairwise.TrineSpatialGluingNativeIndex
public import JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
public import JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Algebra.Module.Submodule.Defs
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The physical translation slice of a recovered gluing

For the actual native derivative of an exact recovery, the constructed
physical translation vector lies in the two-dimensional kernel. A
physical phase normalizes this vector, and restriction to that phase
has a one-dimensional kernel and index one. All operators act on the
same original native chart, with the original weight and end paths.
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
local notation "Maps" => C(ChordInterval × ChordInterval, TrineProduct)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}

/-- An actual native index-two realization, together with its physical
translation vector and phase. The phase restriction is surjective,
Fredholm, and has one-dimensional kernel. This is linear slice data;
no local quotient parametrization is asserted by this record. -/
structure TrineSpatialGluingNativePhaseData (g : Strip D input output) (δ : ℝ) where
  native : TrineSpatialGluingNativeIndexData g δ
  chart : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ
  realized : chart.SectionRealized D input output (trineArcBrane false) (trineArcBrane true)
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
  orbit : StripW1p δ chart.planes 4
  slice : StripW1p δ chart.planes 4 →L[ℝ] ℝ
  translation_jet : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
    stripJet δ (fun z ↦ (chart.frame 0 z : Fibre ≃L[ℝ] Fibre)
      (mfderiv 𝓘(ℝ, Point) I₃ (stripMap g.map) z (1, 0)))
  orbit_ne_zero : orbit ≠ 0
  orbit_kernel : (fderiv ℝ chart.sectionMap 0) orbit = 0
  normalized : slice orbit = 1
  phase : ℝ → Maps → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  phase_continuous : Continuous (uncurry phase)
  phase_deriv_continuous : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1)
  phase_differentiable : ∀ a m, DifferentiableAt ℝ (fun r ↦ phase r m) a
  phase_zero : phase 0 g.map = 0
  phase_normalized : HasDerivAt (fun a ↦ phase a g.map) 1 0
  phase_shift : ∀ a m, phase a m = phase 0 (compactStripShift a m)
  phase_pullback : ∀ b ∈ chart.region, dist (chart.map b) g.map < radius →
    phase 0 (chart.map b) = slice b
  sliced_fredholm : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := slice.ker)
    (F := StripLp (E := Fibre) 4) ((fderiv ℝ chart.sectionMap 0).comp slice.ker.subtypeL)
  sliced_surjective : Surjective ((fderiv ℝ chart.sectionMap 0).comp slice.ker.subtypeL)
  sliced_index : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker)
    (F := StripLp (E := Fibre) 4) ((fderiv ℝ chart.sectionMap 0).comp slice.ker.subtypeL) = 1
  sliced_kernel_dim : Module.finrank ℝ
    ((fderiv ℝ chart.sectionMap 0).comp slice.ker.subtypeL).ker = 1

/-- A physical normalized translation vector in an actual native chart
has an onto phase restriction with index and kernel dimension one. -/
private theorem gluingNativePhaseData_of_physical_chart
    {g : Strip D input output} (A : TrineSpatialGluingNativeIndexData g δ)
    (c : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ)
    (hReal : c.SectionRealized D input output (trineArcBrane false) (trineArcBrane true))
    (hPlanes : c.planes = trineSpatialPlanes g.map A.transport (trineSpatialStripEdges g))
    (hMap : c.map 0 = g.map) (hZeroMem : 0 ∈ c.region) (hZero : c.sectionMap 0 = 0)
    (hEnds : ∀ b t, c.map b (chordStart, t) = g.map (chordStart, t) ∧
      c.map b (chordFinish, t) = g.map (chordFinish, t))
    (hFredL : (fderiv ℝ c.sectionMap 0).IsFredholm)
    (hSurj : Surjective (fderiv ℝ c.sectionMap 0))
    (hIndexL : (fderiv ℝ c.sectionMap 0).index = 2)
    (orbit : StripW1p δ c.planes 4) (slice : StripW1p δ c.planes 4 →L[ℝ] ℝ)
    (hPhys : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (c.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) I₃ (stripMap g.map) z (1, 0))))
    (hNe : orbit ≠ 0) (hKerL : (fderiv ℝ c.sectionMap 0) orbit = 0) (hNorm : slice orbit = 1)
    (F : ℝ → Maps → ℝ) (r : ℝ) (hr : 0 < r) (hFc : Continuous (uncurry F))
    (hDc : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ F a p.2) p.1))
    (hDiff : ∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a)
    (hF₀ : F 0 g.map = 0) (hD₀ : HasDerivAt (fun a ↦ F a g.map) 1 0)
    (hShift : ∀ a m, F a m = F 0 (compactStripShift a m))
    (hPull : ∀ b ∈ c.region, dist (c.map b) g.map < r → F 0 (c.map b) = slice b) :
    Nonempty (TrineSpatialGluingNativePhaseData g δ) := by
  let L := fderiv ℝ c.sectionMap 0
  obtain ⟨hFullKer, hSFred, hSSurj, hSOne, hSliceKer⟩ :=
    trineGluing_full_and_sliced_dimensions_of_index_two L slice orbit hFredL hSurj hIndexL hNorm hKerL
  exact ⟨{
    native := A
    chart := c
    realized := by exact hReal
    planes_eq := by exact hPlanes
    map_zero := by exact hMap
    zero_mem := by exact hZeroMem
    section_zero := by exact hZero
    ends := by exact hEnds
    full_fredholm := by exact hFredL
    full_surjective := by exact hSurj
    full_index := by exact hIndexL
    full_kernel_dim := by exact hFullKer
    orbit := orbit
    slice := slice
    translation_jet := by exact hPhys
    orbit_ne_zero := by exact hNe
    orbit_kernel := by exact hKerL
    normalized := by exact hNorm
    phase := F
    radius := r
    radius_pos := by exact hr
    phase_continuous := by exact hFc
    phase_deriv_continuous := by exact hDc
    phase_differentiable := by exact hDiff
    phase_zero := by exact hF₀
    phase_normalized := by exact hD₀
    phase_shift := by exact hShift
    phase_pullback := by exact hPull
    sliced_fredholm := by exact hSFred
    sliced_surjective := by exact hSSurj
    sliced_index := by exact hSOne
    sliced_kernel_dim := by exact hSliceKer }⟩
/-- The uniform physical translation theorem upgrades the actual
index-two native realization to an actual phase restriction of index
one, with its one-dimensional kernel. -/
theorem exists_trineHeight_uniform_gluingNativePhase
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < γ →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (g : Strip D input output), TrineSpatialGluingNativeIndexData g δ →
        Nonempty (TrineSpatialGluingNativePhaseData g δ) := by
  obtain ⟨γ, hγ, hPhase⟩ := exists_trineHeight_uniform_nativeTranslationPhase ε hε hπ
  refine ⟨γ, hγ, fun D hH hRound δ hδ hδγ input output g A ↦ ?_⟩
  obtain ⟨b, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEnds, hReal, hDeriv,
    hFred, hIndex⟩ := A.index_two
  let c := S.spatialSectionChart b U hU
    (trineSpatialResidualPrincipal g.map D) (trineSpatialResidualZeroth g.map D) hG hF D input output
  let L := fderiv ℝ c.sectionMap 0
  have hFD : L = S.spatialLinearization b U hU
      (trineSpatialResidualPrincipal g.map D) (trineSpatialResidualZeroth g.map D) hG hF :=
    hDeriv.fderiv
  have hSurj : Surjective L := by
    rw [hFD]
    exact A.regular b S U hU hG hF hJet hBg
  have hFredL : L.IsFredholm := hFD.symm ▸ hFred
  have hIndexL : L.index = 2 := hFD.symm ▸ hIndex
  obtain ⟨orbit, slice, F, r, hPhys, hNe, hKer, hNorm, hr, hFc, hDc, hDiff,
    hF₀, hD₀, hShift, hPull⟩ := hPhase D hH hRound input output g A.nonstationary
      A.transport δ hδ hδγ S hTube b U hU hBg hJet hG hF
  have hKerL : L orbit = 0 := by rw [hFD]; exact hKer
  exact gluingNativePhaseData_of_physical_chart A c hReal rfl hMap S.zero_mem_region
    (S.spatialSection_zero b U hU _ _ hG hF) hEnds hFredL hSurj hIndexL
    orbit slice hPhys hNe hKerL hNorm F r hr hFc hDc hDiff hF₀ hD₀ hShift hPull

/-- A common before-datum cap constructs both the actual native index
and its physical phase restriction from the original isolated pair.
Only the retained selected regularity and class-additivity theorem are
used; no native index, kernel, phase or derivative witness is assumed. -/
theorem exists_trineHeight_family_uniform_gluingNativeIndexPhase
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
        Nonempty (TrineSpatialGluingNativePhaseData g δ) := by
  obtain ⟨κ, hκ, hIndex⟩ := exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ
  obtain ⟨γ, hγ, hPhase⟩ := exists_trineHeight_uniform_gluingNativePhase ε hε hπ
  refine ⟨min κ γ, lt_min hκ hγ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R g hg hClass ↦ ?_⟩
  obtain ⟨A⟩ := hIndex D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _))
    hRegular hAdd L R g hg hClass
  exact hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) g A

end JainFirst.Pairwise.TrineAmbient
