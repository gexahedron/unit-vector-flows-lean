module

public import JainFirst.Unconditional.Polygon.Capping.ExactZeros
public import JainFirst.Unconditional.Polygon.Cover.LocalReduction
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.NativeInterface.V2.Application

/-!
# The shared selected native chart (lemma target 1 of gate2-capping)

`SelectedNativeChart G φ a hn X d₀ x z u` is the chart used both for centre parity (C3) and for
tube recovery: its field `model : SelectedLocalModel …` retains every witness and clause of
`V4.exists_graphPolygonSeed_localModel` (reference field `A`, value tube `T` with `T.tube = A.tube`
and the vertical bounds, the literal section in quasilinear feature form, the residual identity on
the region, native polygons at zeros); `valueRadius` shrinks the region by a VALUE bound
(`‖T.read b.1‖ < valueRadius`, not Sobolev smallness) on which zeros are exact (`exact`); `U` is the
universal neighbourhood (joint smoothness and surjectivity, Fredholm state and fixed derivatives of
constant index).

* `SelectedLocalModel.centre_nativeBodyRow`: the literal fixed centre derivative acts by the native
  body row (`exists_graphPolygonAffine_center_nativeBodyRow` at the model's own data).
* `SelectedLocalModel.fixed_isFredholm`: it is Fredholm (C2, end models at every end).
* `SelectedLocalModel.exists_universal`: universal neighbourhoods inside any open subregion.
* `exists_selectedNativeChart`: a chart exists at every centre.
* `SelectedNativeChart.toUniversalChart`, `toUniversalChart_centredAt`,
  `toUniversalChart_exactZeros`.
* `SelectedNativeChart.CentreParity` (OPEN, package C3) and
  `selectedExactParityCharts_of_nativeParity`: parity for every native chart gives
  `Cover.SelectedExactParityCharts G φ`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance fourThirds_atLeastOne : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

private theorem four_eq_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num

local instance fourThirds_conjugate_four : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff]
  rw [four_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "κ⋆" => Polygon.selectedSeedCoefficient E

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "B" => (Fin (n - 2) → ℝ)
local notation "labels" => FloerGeometry.sideLabels X
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ (δ⋆)
  (P⋆) X (J₀) (hJ)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ (δ⋆)

namespace SelectedLocalModel

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **The native body row of the literal centre derivative** (at the model's own data). -/
theorem centre_nativeBodyRow :
    EqOn ((Src).discTransport (Center)) id d₀.val.surface ∧
    EqOn ((Src).discTransportInverse (Center)) id d₀.val.surface ∧
    ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      (∀ w ∈ d₀.val.surface, Jc w * Jc w = -1) ∧
      ∀ v : M.W, (M.centreDerivative v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦
        PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
            ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w) (v.val w) := by
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, -, -, hSq, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ (δ⋆) M.A (P⋆) (J₀) (hJ)
      (selectedDegree G φ) X (κ⋆) M.T M.tube_eq M.j M.jet_eq M.isOpen_base M.r_pos M.guard
      M.window M.centre_mem M.h₀ M.h₁ M.hH₁ a M.χ M.χ_smooth M.window_eq
  have hzU : (a, ((0 : M.W), Center)) ∈ (univ : Set Λ) ×ˢ M.region := ⟨mem_univ _, M.centre_mem⟩
  have hd := ((M.smooth _ hzU).contDiffAt
    ((isOpen_univ.prod M.isOpen_region).mem_nhds hzU)).differentiableAt (by simp)
  refine ⟨hτ, hσ, C, Jc, Bc, hJc, hBc, hC, hCJ, hSq, fun v ↦ ?_⟩
  have hEq : M.centreDerivative = (fderiv ℝ (fun b ↦ M.sectionMap (a, b)) ((0 : M.W), Center)).comp
      (ContinuousLinearMap.inl ℝ M.W B) := by
    rw [fderiv_slice_eq hd]
  rw [hEq]
  exact hRow v

/-- **C2 for the model: the literal fixed centre derivative is Fredholm.** -/
theorem fixed_isFredholm :
    ((fderiv ℝ (fun b ↦ M.sectionMap (a, b)) ((0 : M.W), Center)).comp
      (ContinuousLinearMap.inl ℝ M.W B)).IsFredholm := by
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, hJExact, hBExact, -, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ (δ⋆) M.A (P⋆) (J₀) (hJ)
      (selectedDegree G φ) X (κ⋆) M.T M.tube_eq M.j M.jet_eq M.isOpen_base M.r_pos M.guard
      M.window M.centre_mem M.h₀ M.h₁ M.hH₁ a M.χ M.χ_smooth M.window_eq
  have hGuard0 : ∀ w ∈ d₀.val.surface,
      graphPolygonResidualInput hn d₀ (δ⋆) M.A (Center) w 0 ∈ (Ω) := by
    intro w hw
    have h := graphPolygonResidualInput_valueAt_mem hn d₀ (δ⋆) M.T M.A M.j M.jet_eq M.centre_mem hw
    have hv : M.T.valueAt 0 w = 0 := by
      rw [M.T.valueAt_eq hw, map_zero]
      rfl
    rw [hv] at h
    exact M.guard h
  obtain ⟨b₀, hb₀, hχEnd⟩ := exists_commonPolygonEndDepth_avoids_tsupport
    (fun i ↦ (Kd).endChart i) M.χ_support
  have hRowEnd : ∀ i : Fin (n + 1), ∀ q ∈ openStrip,
      b₀ < signedStripTailLength (decide (i = 0)) q →
      PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
            ((harmonicNormalizedSource hn d₀).discTransport (Center))
            ((harmonicNormalizedSource hn d₀).discTransportInverse (Center))
            (((Kd).endChart i).toFun q))
          (Jc (((Kd).endChart i).toFun q)) (Bc (((Kd).endChart i).toFun q)) =
        (LC) (graphPolygonResidualInput hn d₀ (δ⋆) M.A (Center) (((Kd).endChart i).toFun q) 0) := by
    intro i q hqO hlen
    have hpos : 0 < signedEndLength i q := by
      rw [Centre.signedEndLength_eq_signedStripTailLength]
      linarith
    have hqI : q ∈ endInterior i := (mem_endInterior_iff_signedEndLength i).2 ⟨hpos, hqO⟩
    have hχ0 : M.χ (((Kd).endChart i).toFun q) = 0 := image_eq_zero_of_notMem_tsupport
      (hχEnd i q (Ioo_subset_Icc_self hqO)
        (by rw [Centre.signedEndLength_eq_signedStripTailLength]; exact hlen.le))
    exact Centre.centreRow_eq_residualCoefficient_on_end (G := G) (φ := φ) (pair := P⋆)
      (degree := selectedDegree G φ) (κ := κ⋆) (hκ := Polygon.selectedSeedCoefficient_smooth E)
      (a := a) (hn := hn) (X := X) (d₀ := d₀) (x := x) (z := z) (u := u)
      (δ := δ⋆) M.A i hτ hσ M.χ hJExact hBExact hqI hχ0
  obtain ⟨cutoff, hcut, hEM⟩ := Centre.polygonEndModels_of_forall_end (Rh) (δ⋆) _ fun i ↦
    Centre.selectedEnd_endModelAt G φ (P⋆) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) (selectedDegree G φ) (κ⋆)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u (δ⋆) i
      (selectedWeight_pos G φ).le (Centre.endModelWeight_selectedWeight G φ) M.A M.j M.jet_eq
      hGuard0 _ _ hRow b₀ (hRowEnd i)
  exact Chart.isFredholm_of_polygonEndModels G φ (labels) M.A u.onSide _ (Rh) hcut M.T
    (harmonicPolygonSobolevData_valid d₀.val hn (δ⋆)) hτ hσ C (fun w _ ↦ hC w) hJc hBc hCJ _ hRow
    hEM

/-- **Universal neighbourhoods inside any open subregion containing the centre.** -/
theorem exists_universal {R' : Set (M.W × B)} (hR'o : IsOpen R') (hR' : R' ⊆ M.region)
    (hc : ((0 : M.W), Center) ∈ R') :
    ∃ U : Set (Λ × (M.W × B)), IsOpen U ∧ (a, ((0 : M.W), Center)) ∈ U ∧
      U ⊆ univ ×ˢ R' ∧ ∀ y ∈ U,
        ContDiffAt ℝ ∞ M.sectionMap y ∧ Surjective (fderiv ℝ M.sectionMap y) ∧
        ((fderiv ℝ M.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (M.W × B))).IsFredholm ∧
        ((fderiv ℝ M.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (M.W × B))).index =
          ((fderiv ℝ M.sectionMap (a, ((0 : M.W), Center))).comp
            (ContinuousLinearMap.inr ℝ Λ (M.W × B))).index ∧
        (((fderiv ℝ M.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (M.W × B))).comp
          (ContinuousLinearMap.inl ℝ M.W B)).IsFredholm ∧
        (((fderiv ℝ M.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (M.W × B))).comp
          (ContinuousLinearMap.inl ℝ M.W B)).index = M.centreDerivative.index := by
  have hSm : ContDiffOn ℝ ∞ M.sectionMap (univ ×ˢ R') := M.smooth.mono (prod_mono subset_rfl hR')
  have hzU : (a, ((0 : M.W), Center)) ∈ (univ : Set Λ) ×ˢ M.region := ⟨mem_univ _, M.centre_mem⟩
  have hd := ((M.smooth _ hzU).contDiffAt
    ((isOpen_univ.prod M.isOpen_region).mem_nhds hzU)).differentiableAt (by simp)
  refine universal_of_parametricSection a _ _ hR'o hc hSm (fun hFull ↦ ?_) ?_
  · exact V5.Native.surjective_graphPolygonAffineSection_joint_of_fredholm G φ (labels) hn d₀
      (δ⋆) M.A (P⋆) (J₀) (hJ) (selectedDegree G φ) X (q := ENNReal.ofReal (4 / 3)) M.T (κ⋆)
      (Polygon.selectedSeedCoefficient_smooth E) M.tube_eq u.smooth M.j M.jet_eq M.isOpen_base
      M.r_pos M.guard M.window M.χ M.χ_smooth M.window_eq M.centre_mem M.h₀ M.h₁ M.hH₁
      (Polygon.selectedSeedField E) (Polygon.selectedSeedWeight E)
      (Polygon.selectedSeedWeight_pos E) (Polygon.selectedSeedField_dense E)
      (Polygon.selectedSeedCoefficient_single E) (by norm_num) (by norm_num) (by norm_num)
      (by simp) a M.centre_residual hFull
  · convert M.fixed_isFredholm using 2
    exact (fderiv_slice_eq hd).symm

/-- The value-controlled region: the model region with `‖T.read b.1‖ < ρ`. -/
abbrev valueRegion (ρ : ℝ) : Set (M.W × B) := M.region ∩ {b | ‖M.T.read b.1‖ < ρ}

theorem isOpen_valueRegion (ρ : ℝ) : IsOpen (M.valueRegion ρ) :=
  M.isOpen_region.inter (isOpen_lt (continuous_norm.comp (M.T.read.continuous.comp continuous_fst))
    continuous_const)

theorem centre_mem_valueRegion {ρ : ℝ} (hρ : 0 < ρ) : ((0 : M.W), Center) ∈ M.valueRegion ρ := by
  refine ⟨M.centre_mem, ?_⟩
  change ‖M.T.read 0‖ < ρ
  rw [map_zero, norm_zero]
  exact hρ

end SelectedLocalModel

variable (G φ a hn X d₀ x z u)

/-- **The shared selected native chart at the centre `(a, d₀, x, z, u)`.** -/
structure SelectedNativeChart where
  /-- The local model with all its certificates. -/
  model : SelectedLocalModel G φ a hn X d₀ x z u
  /-- The value radius of the chart region. -/
  valueRadius : ℝ
  valueRadius_pos : 0 < valueRadius
  /-- Zeros are exact on the value-controlled region. -/
  exact : ∀ b ∈ model.region, ‖model.T.read b.1‖ < valueRadius → ∀ param : Λ,
    ∀ (e : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere))
      (w : Floer.Polygon ((selectedGeometry G φ param).polygonData n X ((Src).domain b.2))
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e),
      EqOn w.toFun (model.T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).domain b.2).surface →
      model.sectionMap (param, b) = 0
  /-- The universal neighbourhood. -/
  U : Set (Λ × (model.W × B))
  isOpen_U : IsOpen U
  centre_mem_U : (a, ((0 : model.W), Center)) ∈ U
  U_subset : U ⊆ univ ×ˢ model.valueRegion valueRadius
  regular : ∀ y ∈ U,
    ContDiffAt ℝ ∞ model.sectionMap y ∧ Surjective (fderiv ℝ model.sectionMap y) ∧
    ((fderiv ℝ model.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (model.W × B))).IsFredholm ∧
    ((fderiv ℝ model.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (model.W × B))).index =
      ((fderiv ℝ model.sectionMap (a, ((0 : model.W), Center))).comp
        (ContinuousLinearMap.inr ℝ Λ (model.W × B))).index ∧
    (((fderiv ℝ model.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (model.W × B))).comp
      (ContinuousLinearMap.inl ℝ model.W B)).IsFredholm ∧
    (((fderiv ℝ model.sectionMap y).comp (ContinuousLinearMap.inr ℝ Λ (model.W × B))).comp
      (ContinuousLinearMap.inl ℝ model.W B)).index = model.centreDerivative.index

/-- **A shared selected native chart exists at every centre.** -/
theorem exists_selectedNativeChart : Nonempty (SelectedNativeChart G φ a hn X d₀ x z u) := by
  obtain ⟨M⟩ := exists_selectedLocalModel G φ a hn X d₀ x z u
  obtain ⟨ρ, hρ, hex⟩ := M.exists_valueRadius
  obtain ⟨U, hUo, hcU, hUsub, hreg⟩ := M.exists_universal (M.isOpen_valueRegion ρ)
    inter_subset_left (M.centre_mem_valueRegion hρ)
  exact ⟨⟨M, ρ, hρ, hex, U, hUo, hcU, hUsub, hreg⟩⟩

variable {G φ a hn X d₀ x z u}

namespace SelectedNativeChart

variable (c : SelectedNativeChart G φ a hn X d₀ x z u)

/-- The universal chart of the native chart (region = the value-controlled region). -/
def toUniversalChart : Centre.SelectedUniversalChart G φ hn X where
  a := a
  d₀ := d₀
  u₀ := u.toFun
  hSide := u.onSide
  A := c.model.A
  x := x
  z := z
  T := c.model.T
  sectionMap := c.model.sectionMap
  region := c.model.valueRegion c.valueRadius
  U := c.U
  tube := c.model.tube_eq
  isOpen_region := c.model.isOpen_valueRegion c.valueRadius
  region_subset := fun _ hb ↦ c.model.region_subset hb.1
  smooth := c.model.smooth.mono (prod_mono subset_rfl inter_subset_left)
  zeros := fun b hb param h0 ↦ (c.model.zeros b hb.1 param h0).2
  isOpen_U := c.isOpen_U
  centre_mem := c.centre_mem_U
  U_subset := c.U_subset
  regular := c.regular

/-- The fixed derivative of the universal chart at its centre is the literal centre derivative
of the model. -/
theorem toUniversalChart_centreDerivative :
    (((fderiv ℝ c.toUniversalChart.sectionMap (c.toUniversalChart.a, c.toUniversalChart.centre)).comp
      (ContinuousLinearMap.inr ℝ Λ (c.toUniversalChart.W × (Fin (n - 2) → ℝ)))).comp
      (ContinuousLinearMap.inl ℝ c.toUniversalChart.W (Fin (n - 2) → ℝ))) =
      c.model.centreDerivative := rfl

/-- **Package C3 for the native chart (OPEN).** -/
abbrev CentreParity : Prop := c.toUniversalChart.CentreParity

/-- The native chart has exact zeros. -/
theorem toUniversalChart_exactZeros : Cover.ChartExactZeros c.toUniversalChart :=
  fun b hb param w hw ↦ c.exact b hb.1 hb.2 param _ w hw

end SelectedNativeChart

/-- The native chart at a universal solution is centred there. -/
theorem SelectedNativeChart.toUniversalChart_centredAt {s : Cover.UniversalSolution G φ hn X}
    (c : SelectedNativeChart G φ s.a hn X s.d s.x s.z s.u) :
    Cover.ChartCentredAt c.toUniversalChart s :=
  ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

variable (G φ) in
/-- **Reduction of `hP` to the parity of the native charts.** If every shared native chart has the
centre parity, then `Cover.SelectedExactParityCharts G φ` holds. -/
theorem selectedExactParityCharts_of_nativeParity
    (h : ∀ (a : Λ) (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
      (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
      (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
      (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
      (c : SelectedNativeChart G φ a hn X d₀ x z u), c.CentreParity) :
    Cover.SelectedExactParityCharts G φ := by
  intro n hn X s
  obtain ⟨c⟩ := exists_selectedNativeChart G φ s.a hn X s.d s.x s.z s.u
  exact ⟨c.toUniversalChart, c.toUniversalChart_centredAt, c.toUniversalChart_exactZeros,
    h s.a n hn X s.d s.x s.z s.u c⟩

end JainFirst.Unconditional.Polygon.Capping
