module

public import JainFirst.Unconditional.Polygon.Index.SelectedStripCappedWinding
public import JainFirst.Unconditional.Polygon.Spec.PairRegularity
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! The integer index and longitudinal translation on the same native mixed strip chart. -/

public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice
  JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 1800

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)
    (a : V5.Native.HamiltonianSeedParameters)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "D" => (selectedGeometry G φ a)
local notation "P" => (selectedPair G φ X Y)
local notation "δ" => (selectedWeight G φ)
local notation "B" Z:max => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- At any actual nonstationary selected strip with different geometric labels, the
realized translation chart reads the exact capped class and both chosen chord indices.
Its slice removes the nonzero longitudinal orbit of that same section. -/
theorem exists_selectedMixedStripChart_exactIndex
    (hMixed : V2.decoration X ≠ V2.decoration Y)
    (input output : (D).Generators X Y) (u : Strip input output) (hu : u.Nonstationary) :
    ∃ c : StripChart ((D).pairData X Y) input output 4 δ,
      c.Realized ((D).pairData X Y) input output (B X) (B Y) ∧
      stripPoint ((D).pairData X Y) input output ⟨u, hu⟩ ∈ c.quotientChart.target ∧
      ∃ (_ : (0 : StripW1p δ c.planes 4) ∈ c.core)
        (hregion : (0 : StripW1p δ c.planes 4) ∈ c.region) (hzero : c.sectionMap 0 = 0),
        c.map 0 = u.map ∧
        let full := fderiv ℝ c.sectionMap 0
        let sliced := full.comp c.slice.ker.subtypeL
        let orbit := c.orbit ⟨0, hregion, hzero⟩
        let index := roundGraphWinding G φ (stripClassWithLabels D X Y u) +
          (selectedChordIndex G φ X Y a input - selectedChordIndex G φ X Y a output)
        HasFDerivAt c.sectionMap full 0 ∧ full.IsFredholm ∧ Surjective full ∧ full.index = index ∧
        (full.index : ZMod 2) = (D).degree X Y input - (D).degree X Y output ∧
        ((orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
          stripJet δ (fun w ↦ c.frame 0 w
            (mfderiv 𝓘(ℝ, Point) Iₛ (Floer.stripMap (c.map 0)) w (1, 0)))) ∧
        c.slice orbit ≠ 0 ∧ Surjective sliced ∧
        StripIndexRealization full c.slice ((c.slice orbit)⁻¹ • orbit)
          (ContinuousLinearEquiv.refl ℝ _) sliced (index - 1) := by
  let u' : Strip P input output := u
  have hHeight : ¬ SelectedHeightAt G X Y := by
    rintro (⟨hX, hY⟩ | ⟨rfl, rfl, hDisj⟩)
    · exact hMixed (hX.trans hY.symm)
    · exact (isEmpty_selectedPair_of_disjoint G φ hDisj).false input
  have hVertex : ¬ (X = some .vertex ∧ Y = some .vertex) := by
    rintro ⟨rfl, rfl⟩
    exact hMixed rfl
  have hSpatial : SpatialChartAt G φ (selectedPair G φ) X Y u' δ
      (fun _ T ↦ Surjective T) :=
    spatialChartAt_of_eq G φ (selectedPair_of_not_heightAt G φ hHeight hVertex)
      (selectedRelativePair_spatialSurjective G φ X Y) input output u' hu
  obtain ⟨T, hCert, bg, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, hSurj⟩ := hSpatial
  let ref (b : Bool) := selectedStripReference G φ X Y (if b then input else output)
  let R₀ := harmonicAffineEndRadii normalizedTriangle le_rfl
  obtain ⟨C, _, hIndex, hParity⟩ := exists_spatialLinearization_index_eq_cappedMaslov G φ u' ref R₀
    T hCert bg hJet S U hU hG hF hBg hTube hMap
  have hRaw := hIndex.trans
    (selectedStripCappingData_index_eq_rawClass G φ X Y a u' input output u rfl rfl rfl C)
  have hW := selectedWeight_heightWeightFacts G φ
  obtain ⟨N, _, h0N, _, Q, hQ, hQreal, hTarget⟩ :=
    hW.2.2.2.1 (selectedPair G φ) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) X Y input output u' hu T hCert S hTube hMap bg hJet
      U hU hG hF hBg hReal hFr hSurj
  let central := S.spatialSectionChart bg U hU _ _ hG hF P input output
  change Q.toStripSectionChart = central.restrict N at hQ
  obtain ⟨Q₀, slice, orbit, represent, qc⟩ := Q
  dsimp only at hQ
  subst hQ
  let Q : StripChart P input output 4 δ := ⟨central.restrict N, slice, orbit, represent, qc⟩
  have h0Core : (0 : StripW1p δ Q.planes 4) ∈ Q.core := ⟨S.zero_mem_core, h0N⟩
  have h0Reg : (0 : StripW1p δ Q.planes 4) ∈ Q.region := h0N
  have h0Zero : Q.sectionMap 0 = 0 := S.spatialSection_zero bg U hU _ _ hG hF
  have hFD : fderiv ℝ Q.sectionMap 0 = S.spatialLinearization bg U hU _ _ hG hF :=
    (S.spatialSection_hasFDerivAt_zero bg U hU _ _ hG hF hBg).fderiv
  let index := roundGraphWinding G φ (stripClassWithLabels D X Y u) +
    (selectedChordIndex G φ X Y a input - selectedChordIndex G φ X Y a output)
  have hRead : (fderiv ℝ Q.sectionMap 0).index = index := by
    rw [hFD, hRaw, selectedRawClassIndex, relativeClassIndex, Fin.sum_univ_one]
    rfl
  have hRealized : Q.Realized P input output (B X) (B Y) := hQreal
  obtain ⟨hOrbit, hSliceNonzero, hDeriv, hSlicedOn, hSliced⟩ := hRealized.2.2.2.2 0 h0Reg h0Zero
  refine ⟨Q, hRealized, hTarget, h0Core, h0Reg, h0Zero, hMap, hDeriv, ?_, ?_, hRead,
    ?_, hOrbit, hSliceNonzero, hSlicedOn, ?_⟩
  · rw [hFD]
    exact hFr
  · rw [hFD]
    exact hSurj
  · rw [hFD]
    exact hParity
  · let full := fderiv ℝ Q.sectionMap 0
    let orbit := Q.orbit ⟨0, h0Reg, h0Zero⟩
    exact (congrArg (fun k : ℤ ↦ StripIndexRealization full Q.slice
      ((Q.slice orbit)⁻¹ • orbit) (ContinuousLinearEquiv.refl ℝ _)
      (full.comp Q.slice.ker.subtypeL) (k - 1)) hRead).mp hSliced

end JainFirst.Unconditional.Polygon.Index
