module

public import JainFirst.Pairwise.TrineHeightGluingIsolated
public import JainFirst.Pairwise.TrineHeightGluingSpliceTube
import all JainFirst.Native.StripAnalysis.StripDirectionalGauge

/-!
# Physical splice tubes for the original isolated broken-strip carrier

Every matching pair of original isolated quotient points of the selected
regular datum supplies the representatives, certified transports,
phase-normalized component inverses, common normalized chord chart and
actual uniform-radius physical splice tubes. No component chart, end
alignment, decay certificate or fibre radius is supplied by the caller.
The directional inverse interval is allowed to depend on the representative.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 150000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞
local notation "time" b => (ite (b = true) (1 : ℝ) 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}

/-- A representative of the original quotient point, with its exact
energy, physical phase inverse, and actual directional operator family. -/
structure TrineHeightIsolatedGluingData (q : IsolatedStrip input output) (δ : ℝ) where
  representative : Strip D input output
  nonstationary : representative.Nonstationary
  transport : StripProductTransport (trineSpatialIndexedMap representative.map)
  point : stripPoint D input output ⟨representative, nonstationary⟩ = q.val
  energy : representative.energy = q.val.energy
  certified : ∀ i, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap representative.map) i) (transport.coords i).matrix
  index_one : TrineSpatialSectionHasIndex representative transport δ 1
  component : TrineSpatialGluingComponent representative transport δ
  coefficient : Symbol
  directional_radius : ℝ
  directional_radius_pos : 0 < directional_radius
  directional_radius_le : directional_radius ≤ δ
  coefficient_literal : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
    coefficient z j = j.2.1 +
      (trineSpatialResidualLinearCoefficients representative.map D
        (trineSpatialResidualJetAt representative.map transport z)).1 j.2.2 +
      (trineSpatialResidualLinearCoefficients representative.map D
        (trineSpatialResidualJetAt representative.map transport z)).2 j.1
  directional_inverse : ∀ a : ℝ, |a| ≤ directional_radius →
    (stripJetOperator 0 (trineSpatialPlanes representative.map transport
        (trineSpatialStripEdges representative)) 4 (stripDirectionalSymbol coefficient a)).IsFredholm ∧
    ∃ Q : StripLp (E := Fibre) 4 →L[ℝ]
      StripW1p 0 (trineSpatialPlanes representative.map transport (trineSpatialStripEdges representative)) 4,
      (stripJetOperator 0 (trineSpatialPlanes representative.map transport
        (trineSpatialStripEdges representative)) 4 (stripDirectionalSymbol coefficient a)).comp Q =
          ContinuousLinearMap.id ℝ _

/-- All retained representative data are produced from the original
isolated carrier and the selected datum's off-center regularity. -/
theorem exists_trineHeight_family_uniform_isolatedGluingData
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set Target, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (q : IsolatedStrip input output), Nonempty (TrineHeightIsolatedGluingData q δ) := by
  obtain ⟨κ,hκ,hRep⟩ := exists_trineHeight_family_uniform_isolatedGluingRepresentative ε hε hπ
  refine ⟨κ,hκ,fun D hH hRound δ hδ hδκ hReg input output q ↦ ?_⟩
  obtain ⟨u,hu,T,hPoint,hEnergy,hCert,hIndex,⟨C⟩,M,ρ,hρ,hρδ,hM,hI⟩ :=
    hRep D hH hRound δ hδ hδκ hReg input output q
  exact ⟨{
    representative := u
    nonstationary := hu
    transport := T
    point := hPoint
    energy := hEnergy
    certified := hCert
    index_one := hIndex
    component := C
    coefficient := M
    directional_radius := ρ
    directional_radius_pos := hρ
    directional_radius_le := hρδ
    coefficient_literal := hM
    directional_inverse := hI }⟩

/-- The actual physical splice around a matching pair, with all coordinate
choices and the uniform radius retained as constructed data. This asserts
pregluing geometry; it does not assert a corrected Cauchy--Riemann zero. -/
structure TrineHeightIsolatedPairSplice
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ) where
  chart : Chart
  center_mem : middle.val chordStart ∈ chart.source
  centered : chart (middle.val chordStart) = 0
  normalized : partialChartFrame chart (middle.val chordStart) center_mem =
    tangentSpaceCastModel I₃ (middle.val chordStart)
  planes : Bool → Submodule ℝ Fibre
  lower : chart.toOpenPartialHomeomorph.IsImage globalTrine (planes false)
  upper : chart.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (planes true)
  left_alignment : Fibre ≃L[ℝ] Fibre
  right_alignment : Fibre ≃L[ℝ] Fibre
  radius : ℝ
  radius_pos : 0 < radius
  left_radius : MapsTo left_alignment (ball 0 radius) (ball 0 L.component.tube.radius)
  right_radius : MapsTo right_alignment (ball 0 radius) (ball 0 R.component.tube.radius)
  eventual_tube : ∀ᶠ ℓ : ℝ in atTop,
    ∃ C : SpatialStripTube I₃ (M := Target) δ
        (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate chart
          L.component.tube R.component.tube left_alignment right_alignment planes ℓ),
      C.radius = radius ∧
      C.compactTube = chordFlowSplicedCompactTube D isSymplectic_trineProductForm.isNondegenerate chart
        L.component.tube R.component.tube left_alignment right_alignment ℓ ∧
      EqOn C.tube (chordFlowSplicedTube D isSymplectic_trineProductForm.isNondegenerate chart
        L.component.tube R.component.tube left_alignment right_alignment ℓ) (Floer.closedStrip ×ˢ univ) ∧
      EqOn (stripMap (C.map 0))
        (chordFlowChartPreglue D isSymplectic_trineProductForm L.representative R.representative chart ℓ)
        Floer.closedStrip ∧
      ∀ side : Bool, ∀ s : ℝ, ∀ x ∈ ball (0 : Fibre) radius,
        x ∈ chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate chart
          L.component.tube R.component.tube left_alignment right_alignment planes ℓ side s →
        C.tube ((s,time side),x) ∈ stripLabels globalTrine globalEquators side

/-- At one regularity-weight interval selected before the datum, the full
original matching isolated pair supplies its physical pregluing tubes.
Both component phases and directional inverses remain accessible in the
returned data, with the exact original quotient points and energies. -/
theorem exists_trineHeight_family_uniform_isolatedPairSplice
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set Target, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
        (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
        ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ),
          Nonempty (TrineHeightIsolatedPairSplice L R) := by
  obtain ⟨κ,hκ,hData⟩ := exists_trineHeight_family_uniform_isolatedGluingData ε hε hπ
  refine ⟨κ,hκ,fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  obtain ⟨L⟩ := hData D hH hRound δ hδ hδκ hReg middle output q₀
  obtain ⟨R⟩ := hData D hH hRound δ hδ hδκ hReg input middle q₁
  obtain ⟨ψ,hx,Q₀,Q₁,hzero,hFrame,hLower,hUpper⟩ :=
    exists_normalized_prescribedHeightChordChart D ε hH hε hπ middle
  let B (side : Bool) : Submodule ℝ Fibre := if side then Q₁ else Q₀
  have hB₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false) := hLower
  have hB₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true) := hUpper
  have hzeroT : (0 : Fibre) ∈ ψ.target := hzero ▸ ψ.map_source hx
  obtain ⟨rChart,hrChart,hChart⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzeroT)
  obtain ⟨eL,eR,r,W,hr,_hW,heL,heR,_hDiff,hTubes⟩ :=
    exists_trineHeight_actual_spliceTube ε hε hπ D hH hRound
      L.representative R.representative L.transport R.transport L.certified R.certified
      L.component.tube R.component.tube L.component.tube_literal R.component.tube_literal
      hδ.le ψ B hx hzero hFrame hB₀ hB₁ L.component.map_zero R.component.map_zero hrChart hChart
  refine ⟨L,R,⟨{
    chart := ψ
    center_mem := hx
    centered := hzero
    normalized := hFrame
    planes := B
    lower := hB₀
    upper := hB₁
    left_alignment := eL
    right_alignment := eR
    radius := r
    radius_pos := hr
    left_radius := heL
    right_radius := heR
    eventual_tube := ?_ }⟩⟩
  filter_upwards [hTubes] with ℓ hℓ
  obtain ⟨C,hRadius,hCompact,hTube,hMap,_hNeck,_hJac,_hPlanes,hTrace⟩ := hℓ
  exact ⟨C,hRadius,hCompact,hTube,hMap,hTrace⟩

end JainFirst.Pairwise.TrineAmbient
