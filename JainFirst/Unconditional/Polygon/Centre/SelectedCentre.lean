module

public import JainFirst.Unconditional.Polygon.Centre.SelectedEndModels
public import JainFirst.Unconditional.Polygon.Chart.SelectedUniversal
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.NativeInterface.V2.Application

/-!
# The selected universal chart with centre Fredholmness discharged (packages C2 and G2-E)

* `endModelWeight_selectedWeight`: the end-model weight condition at `δ⋆` (spec v1.4 clause (g),
  `selectedWeight_endModels`); `endModelWeightInterval_selectedWeight`: the same with the interval
  of invertibility `|ν| < ε`, `δ⋆ < ε` (node `cap-degree`).
* `exists_selectedUniversalChart_centre`: the universal local model of `Chart.exists_selectedUniversalChart`
  at a native polygon `u` (selected seed family, any pair family with the height Hamiltonian, round
  near the chords and frozen to `J₀` at the boundary times), exported with the reference tube equation
  `T.tube = A.tube`, with the fixed-domain derivative at the centre PROVED Fredholm (C2, from
  `Centre.selectedEnd_endModelAt` and `Chart.isFredholm_of_polygonEndModels`), and hence with the
  open universal neighbourhood (joint surjectivity, Fredholm state and fixed derivatives of constant
  index) unconditionally.
-/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Centre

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

/-- The end-model weight condition holds at the selected weight `δ⋆`. -/
theorem endModelWeight_selectedWeight {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : EndModelWeight G φ (selectedWeight G φ) := by
  intro X Y g
  obtain ⟨ψ, hx, c, hzero, -, hL, hU, hC, hInv, -⟩ := selectedWeight_endModels G φ X Y g
  exact ⟨ψ, hx, c, hzero, hL, hU, hC, hInv⟩

/-- **The end-model weight condition with its invertibility interval at `δ⋆`** (node `cap-degree`;
last component of `selectedWeight_endModels`). -/
theorem endModelWeightInterval_selectedWeight {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : EndModelWeightInterval G φ (selectedWeight G φ) := by
  intro X Y g
  obtain ⟨ψ, hx, c, hzero, -, hL, hU, hC, hInv, hIv⟩ := selectedWeight_endModels G φ X Y g
  exact ⟨ψ, hx, c, hzero, hL, hU, hC, hInv, hIv⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  (a : V5.Native.HamiltonianSeedParameters) {n : ℕ} (hn : 2 ≤ n)
  (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Floer.Polygon
    ((blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X
          (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))

variable (δ : ℝ)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "η" => (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E)
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" y:max => blockSeedParameterGeometry (η) (hη) (Base) y
local notation "labels" => FloerGeometry.sideLabels X
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "Wₕ" A:max => PolygonW1p (Sₕ) d₀.val (planes A) 4

local notation "L" => V2.decoratedLabels G
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ δ
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

include hH hRound x z in
/-- **The selected universal chart at a native polygon, with centre Fredholmness proved.** -/
theorem exists_selectedUniversalChart_centre (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 →
      (pair a b).complexStructure.freezeSmooth t = (J₀))
    (hW : EndModelWeight G φ δ) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (sectionMap : Λ × ((Wₕ A) × B) → PolygonLp (V := Fibre) (Sₕ) 4)
      (region : Set ((Wₕ A) × B)),
      T.tube = A.tube G φ (labels) ∧
      IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧
      region ⊆ T.region (Src).transportParameters ∧
      ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region) ∧ sectionMap (a, ((0 : Wₕ A), Center)) = 0 ∧
      (∀ b ∈ region, ∀ param : Λ, sectionMap (param, b) = 0 →
        ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
        ∃ w : Floer.Polygon ((Selected param).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
      ((fderiv ℝ (fun b ↦ sectionMap (a, b)) ((0 : Wₕ A), Center)).comp
        (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm ∧
      ∃ U : Set (Λ × ((Wₕ A) × B)), IsOpen U ∧ (a, ((0 : Wₕ A), Center)) ∈ U ∧
          U ⊆ univ ×ˢ region ∧ ∀ y ∈ U,
            ContDiffAt ℝ ∞ sectionMap y ∧ Surjective (fderiv ℝ sectionMap y) ∧
            ((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).IsFredholm ∧
            ((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).index =
              ((fderiv ℝ sectionMap (a, ((0 : Wₕ A), Center))).comp
                (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).index ∧
            (((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm ∧
            (((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index =
            (((fderiv ℝ sectionMap (a, ((0 : Wₕ A), Center))).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, -, hJet, hU, hr, -, hGuard, hχC, -, hχSupp,
    hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, hMark, hZero0, -, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree (Polygon.selectedSeedCoefficient E)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u δ hδ hBoundary
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, hJExact, hBExact, -, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X
      (Polygon.selectedSeedCoefficient E) T hTube j hJet hU hr hGuard window hCenter h₀ h₁ hH₁ a χ
      hχC hWindow
  have hGuard0 : ∀ w ∈ d₀.val.surface, graphPolygonResidualInput hn d₀ δ A (Center) w 0 ∈ (Ω) := by
    intro w hw
    have h := graphPolygonResidualInput_valueAt_mem hn d₀ δ T A j hJet hCenter hw
    have hv : T.valueAt 0 w = 0 := by
      rw [T.valueAt_eq hw, map_zero]
      rfl
    rw [hv] at h
    exact hGuard h
  obtain ⟨b₀, hb₀, hχEnd⟩ := exists_commonPolygonEndDepth_avoids_tsupport
    (fun i ↦ (Kd).endChart i) hχSupp
  have hRowEnd : ∀ i : Fin (n + 1), ∀ q ∈ openStrip,
      b₀ < signedStripTailLength (decide (i = 0)) q →
      PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
            ((harmonicNormalizedSource hn d₀).discTransport (Center))
            ((harmonicNormalizedSource hn d₀).discTransportInverse (Center))
            (((Kd).endChart i).toFun q))
          (Jc (((Kd).endChart i).toFun q)) (Bc (((Kd).endChart i).toFun q)) =
        (LC) (graphPolygonResidualInput hn d₀ δ A (Center) (((Kd).endChart i).toFun q) 0) := by
    intro i q hqO hlen
    have hpos : 0 < signedEndLength i q := by
      rw [signedEndLength_eq_signedStripTailLength]
      linarith
    have hqI : q ∈ endInterior i := (mem_endInterior_iff_signedEndLength i).2 ⟨hpos, hqO⟩
    have hχ0 : χ (((Kd).endChart i).toFun q) = 0 := image_eq_zero_of_notMem_tsupport
      (hχEnd i q (Ioo_subset_Icc_self hqO)
        (by rw [signedEndLength_eq_signedStripTailLength]; exact hlen.le))
    exact centreRow_eq_residualCoefficient_on_end (G := G) (φ := φ) (pair := pair) (degree := degree)
      (κ := Polygon.selectedSeedCoefficient E) (hκ := Polygon.selectedSeedCoefficient_smooth E)
      (a := a) (hn := hn) (X := X) (d₀ := d₀) (x := x) (z := z) (u := u)
      (δ := δ) A i hτ hσ χ hJExact hBExact hqI hχ0
  obtain ⟨cutoff, hcut, hEM⟩ := polygonEndModels_of_forall_end (Rh) δ _ fun i ↦
    selectedEnd_endModelAt G φ pair hH hRound degree (Polygon.selectedSeedCoefficient E)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u δ i hδ.le hW A j hJet
      hGuard0 _ _ hRow b₀ (hRowEnd i)
  have hFred := Chart.isFredholm_of_polygonEndModels G φ (labels) A u.onSide _ (Rh) hcut T
    (harmonicPolygonSobolevData_valid d₀.val hn δ) hτ hσ C (fun w _ ↦ hC w) hJc hBc hCJ _ hRow hEM
  refine ⟨A, T, _, _, hTube, hRegion, hCenter, hRegT, hSmooth, hZero0, hZeros, hFred, ?_⟩
  have hzU : (a, ((0 : Wₕ A), Center)) ∈ (univ : Set Λ) ×ˢ _ := ⟨mem_univ _, hCenter⟩
  have hd := ((hSmooth _ hzU).contDiffAt ((isOpen_univ.prod hRegion).mem_nhds hzU)).differentiableAt
    (by simp)
  refine universal_of_parametricSection a _ _ hRegion hCenter hSmooth (fun hFull ↦ ?_) ?_
  swap
  · convert hFred using 2
    exact (fderiv_slice_eq hd).symm
  exact V5.Native.surjective_graphPolygonAffineSection_joint_of_fredholm G φ (labels) hn d₀
      δ A pair (J₀) (hJ) degree X (q := ENNReal.ofReal (4 / 3)) T (Polygon.selectedSeedCoefficient E)
      (Polygon.selectedSeedCoefficient_smooth E) hTube u.smooth j hJet hU hr
      hGuard window χ hχC hWindow hCenter h₀ h₁ hH₁ (Polygon.selectedSeedField E)
      (Polygon.selectedSeedWeight E) (Polygon.selectedSeedWeight_pos E)
      (Polygon.selectedSeedField_dense E) (Polygon.selectedSeedCoefficient_single E)
      (by norm_num) (by norm_num) (by norm_num) (by simp) a hMark hFull

end JainFirst.Unconditional.Polygon.Centre
