module

public import JainFirst.Unconditional.Polygon.Orbit.StripIsolation
public import JainFirst.Unconditional.Polygon.Orbit.SpatialIndex
public import JainFirst.NativeInterface.V2.SelectedGraphUnaryRealization
public import JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The unary orbit law of the selected geometry (package 2 of gate2-orbit)

For `D⋆ a = selectedGeometry G φ a` and every seed parameter `a`, from the torus input
`TorusStripRegularity G φ` only:

* `stripChartRestrict`, `stripChartRestrict_realized`, `stripChartRestrict_target`: a realized strip
  chart restricted to an open subregion is realized, and keeps every quotient point represented by a
  zero of the subregion;
* `selectedPair_regularParity hT X Y`: `PairRegularParity` for all sixteen selected pairs at the
  selected weight `δ⋆`, on ONE chart: at a strip `u` the onto spatial chart
  (`selectedPair_spatialSurjective`) gives the realized chart of clause (e) of
  `HeightWeightFacts G φ δ⋆` (a restriction of the spatial section chart), whose centre derivative is
  the spatial linearization, of parity `degree input - degree output`
  (`spatialLinearization_index_parity`); the chart is restricted to the open set where the
  full-state derivative is Fredholm of the centre index;
* `unaryOrbitLaw_selected hT a : Chart.UnaryOrbitLaw (selectedGeometry G φ a)`, through
  `unaryOrbitLaw_of_pairRegularParity` and the unary moduli realization
  `NativeInterface.V2.selectedGraph_unaryStripRealization`.

INTERMEDIATE: the only hypothesis is `TorusStripRegularity G φ` (Gate 7). The seed parameter `a` is
arbitrary (the seed changes neither pair data nor degrees).
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Polygon.Chart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

section Restrict

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}

/-- A strip with the same compactified map is the same strip. -/
theorem strip_eq_of_map {u v : NativeInterface.Strip input output} (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

/-- **Restriction of a strip chart** to an open subregion `N` of its region: the same section,
slice, orbit and representation, the quotient chart restricted to the zeros over `N`. -/
@[expose] def stripChartRestrict (C : StripChart A input output p δ)
    (N : Set (StripW1p δ C.planes p)) (hN : IsOpen N) (hsub : N ⊆ C.region) :
    StripChart A input output p δ where
  toStripSectionChart := C.toStripSectionChart.restrict N
  slice := C.slice
  orbit b := C.orbit ⟨b.val, hsub b.property.1, b.property.2⟩
  represent b := C.represent ⟨b.val, hsub b.property.1, b.property.2⟩
  quotientChart := C.quotientChart.restrOpen {b | b.val.val ∈ N}
    (hN.preimage (continuous_subtype_val.comp continuous_subtype_val))

/-- The restriction of a realized strip chart to an open subregion is realized. -/
theorem stripChartRestrict_realized {lower upper : BraneData I M}
    (C : StripChart A input output p δ) (hC : C.Realized A input output lower upper)
    (N : Set (StripW1p δ C.planes p)) (hN : IsOpen N) (hsub : N ⊆ C.region) :
    (stripChartRestrict C N hN hsub).Realized A input output lower upper := by
  obtain ⟨hsec, hrep, hsource, hquot, hzero⟩ := hC
  refine ⟨StripSectionChart.SectionRealized.restrict hsec hN hsub,
    fun b ↦ hrep ⟨b.val, hsub b.property.1, b.property.2⟩, ?_,
    fun b ↦ hquot ⟨b.val, hsub b.property.1, b.property.2⟩,
    fun b hb hz ↦ hzero b (hsub hb) hz⟩
  change C.quotientChart.source ∩ {b | b.val.val ∈ N} = {b | b.val.val ∈ N}
  rw [hsource]
  ext b
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩

/-- A quotient point represented by a zero over the subregion stays in the restricted target. -/
theorem stripChartRestrict_target {lower upper : BraneData I M}
    (C : StripChart A input output p δ) (hC : C.Realized A input output lower upper)
    (N : Set (StripW1p δ C.planes p)) (hN : IsOpen N) (hsub : N ⊆ C.region)
    (b₀ : C.slice.ker) (hb₀ : b₀.val ∈ N) (hz₀ : C.sectionMap b₀.val = 0) :
    C.quotientChart ⟨b₀, hz₀⟩ ∈ (stripChartRestrict C N hN hsub).quotientChart.target := by
  have hs : (⟨b₀, hz₀⟩ : {b : C.slice.ker // C.sectionMap b.val = 0}) ∈
      (stripChartRestrict C N hN hsub).quotientChart.source := by
    change _ ∈ C.quotientChart.source ∩ {b | b.val.val ∈ N}
    rw [hC.2.2.1]
    exact ⟨hsub hb₀, hb₀⟩
  exact (stripChartRestrict C N hN hsub).quotientChart.map_source hs


/-- **Realized chart of constant full-state index** around the centre of a realized chart that is
the restriction of a section chart `c` to an open `N ∋ 0`, whose centre `0` is a zero representing
the strip `u` with Fredholm derivative: restricting further to the open set where the derivative
is Fredholm of the centre index keeps realization and the quotient point of `u`. -/
theorem exists_realized_constIndex_of_restrict [CompleteSpace E] {lower upper : BraneData I M}
    {c : StripSectionChart A input output p δ} {N : Set (StripW1p δ c.planes p)}
    (C : StripChart A input output p δ) (hCeq : C.toStripSectionChart = c.restrict N)
    (hC : C.Realized A input output lower upper) (h0 : (0 : StripW1p δ c.planes p) ∈ N)
    (hz : c.sectionMap 0 = 0) (hFr : (fderiv ℝ c.sectionMap 0).IsFredholm)
    (u : NativeInterface.Strip input output) (hu : u.Nonstationary) (hmap : c.map 0 = u.map) :
    ∃ C' : StripChart A input output p δ, C'.Realized A input output lower upper ∧
      stripPoint A input output ⟨u, hu⟩ ∈ C'.quotientChart.target ∧
      ∀ w ∈ C'.region, C'.sectionMap w = 0 →
        (fderiv ℝ C'.sectionMap w).index = (fderiv ℝ c.sectionMap 0).index := by
  obtain ⟨C₀, slice, orbit, represent, qc⟩ := C
  dsimp only at hCeq
  subst hCeq
  have : CompleteSpace (StripW1p δ c.planes p) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨hsec, hrep, hsource, hquot, hzero⟩ := hC
  have hN : IsOpen N := hsec.2.2.2.2.1
  have hSm : ContDiffOn ℝ ∞ c.sectionMap N := hsec.2.2.2.2.2.2.2.1
  have hcont : ContinuousOn (fderiv ℝ c.sectionMap) N :=
    hSm.continuousOn_fderiv_of_isOpen hN (by simp)
  let Vset := interior {T' : StripW1p δ c.planes p →L[ℝ] StripLp (E := E) p |
    T'.IsFredholm ∧ T'.index = (fderiv ℝ c.sectionMap 0).index}
  have hV0 : fderiv ℝ c.sectionMap 0 ∈ Vset := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hFr.eventually_isFredholm_and_index_eq] with T' hT'
    exact ⟨hT'.1, hT'.2⟩
  let N₁ := N ∩ fderiv ℝ c.sectionMap ⁻¹' Vset
  have hN₁ : IsOpen N₁ := hcont.isOpen_inter_preimage hN isOpen_interior
  let C : StripChart A input output p δ := ⟨c.restrict N, slice, orbit, represent, qc⟩
  have hCreal : C.Realized A input output lower upper := ⟨hsec, hrep, hsource, hquot, hzero⟩
  have hN₁sub : N₁ ⊆ C.region := inter_subset_left
  have h0N₁ : (0 : StripW1p δ c.planes p) ∈ N₁ := ⟨h0, hV0⟩
  have hz₀ : C.sectionMap (0 : C.slice.ker).val = 0 := hz
  refine ⟨stripChartRestrict C N₁ hN₁ hN₁sub, stripChartRestrict_realized C hCreal N₁ hN₁ hN₁sub,
    ?_, ?_⟩
  · have hrep0 : C.represent ⟨0, h0, hz₀⟩ = ⟨u, hu⟩ :=
      Subtype.ext (strip_eq_of_map ((hrep ⟨0, h0, hz₀⟩).trans hmap))
    have hq : C.quotientChart ⟨0, hz₀⟩ = stripPoint A input output ⟨u, hu⟩ := by
      rw [← hrep0]
      exact hquot ⟨0, h0, hz₀⟩
    have ht := stripChartRestrict_target C hCreal N₁ hN₁ hN₁sub 0 h0N₁ hz₀
    rw [hq] at ht
    exact ht
  · intro w hw _
    exact (interior_subset hw.2).2

end Restrict

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Regularity and parity on the same chart for every selected pair** at `δ⋆`, from the torus
input. -/
theorem selectedPair_regularParity (hT : TorusStripRegularity G φ) (X Y : Label) :
    PairRegularParity (selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) (B X) (B Y) 4
      (selectedWeight G φ) (selectedDegree G φ X Y) := by
  intro input output q _
  refine Quotient.inductionOn q ?_
  rintro ⟨u, hu⟩
  have hH := selectedPair_hamiltonian G φ
  have hRound := selectedPair_roundNeighborhoods G φ
  have hW := selectedWeight_heightWeightFacts G φ
  have hδ := selectedWeight_pos G φ
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, hSurj⟩ :=
    selectedPair_spatialSurjective G φ hT X Y input output u hu
  have hPar := spatialLinearization_index_parity G φ hδ hW (selectedPair G φ) hH hRound X Y
    input output u T hCert b hJet S U hU hG hF hBg hTube hMap
  have hD0 := (S.spatialSection_hasFDerivAt_zero b U hU _ _ hG hF hBg).fderiv
  obtain ⟨N, -, h0N, -, C, hCeq, hCreal, -⟩ :=
    hW.2.2.2.1 (selectedPair G φ) hH hRound X Y input output u hu T hCert S hTube hMap b hJet
      U hU hG hF hBg hReal hFr hSurj
  obtain ⟨C', hC', hT', hidx⟩ := exists_realized_constIndex_of_restrict C hCeq hCreal h0N
    (S.spatialSection_zero b U hU _ _ hG hF) (hD0 ▸ hFr) u hu hMap
  refine ⟨C', hC', hT', fun w hw hz ↦ ?_⟩
  rw [hidx w hw hz]
  change ((fderiv ℝ (S.spatialSection b U hU _ _ hG hF) 0).index : ZMod 2) = _
  rw [hD0]
  exact hPar

/-- **The unary orbit law of the selected geometry**, for every seed parameter, from the torus
input. INTERMEDIATE: hypothesis `TorusStripRegularity G φ` (Gate 7). -/
theorem unaryOrbitLaw_selected (hT : TorusStripRegularity G φ)
    (a : V5.Native.HamiltonianSeedParameters) :
    Chart.UnaryOrbitLaw (selectedGeometry G φ a) := by
  refine unaryOrbitLaw_of_pairRegularParity (selectedGeometry G φ a)
    (NativeInterface.V2.selectedGraph_unaryStripRealization G φ (selectedPair G φ)
      (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E))
      (selectedDegree G φ) (selectedSeed E) (selectedSeed_smooth E) a) ?_
  intro X Y
  exact ⟨B X, B Y, 4, inferInstance, selectedWeight G φ, selectedPair_regularParity G φ hT X Y⟩

end JainFirst.Unconditional.Polygon.Orbit
