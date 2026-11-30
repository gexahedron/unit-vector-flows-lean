module

public import JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart
public import JainFirst.Unconditional.Polygon.Capping.EndFrames
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.NativeInterface.V2.Application

/-!
# End frame data of the literal centre derivative of the shared chart

`SelectedLocalModel.centre_endFrameData`: the literal fixed centre derivative `M.centreDerivative` of
a selected local model acts by its native body row `row`, and at every end the frame data
`EndFrameData (Kd) (Rh) δ⋆ (planes A) i row` hold (frames, invertible full-strip model, exact deep
identity). These are the end identifications used by Lemma 2 (deep replacement) and Lemma 4
(excision) of package C3.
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

/-- **Body row and end frame data of the literal centre derivative.** -/
theorem centre_endFrameData :
    ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      (∀ v : M.W, (M.centreDerivative v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦
        PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
            ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w) (v.val w)) ∧
      ∀ i : Fin (n + 1), EndFrameData (Kd) (Rh) (δ⋆)
        (GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide) i
        (fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
            ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w)) := by
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, hJExact, hBExact, -, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ (δ⋆) M.A (P⋆) (J₀) (hJ)
      (selectedDegree G φ) X (κ⋆) M.T M.tube_eq M.j M.jet_eq M.isOpen_base M.r_pos M.guard
      M.window M.centre_mem M.h₀ M.h₁ M.hH₁ a M.χ M.χ_smooth M.window_eq
  have hzU : (a, ((0 : M.W), Center)) ∈ (univ : Set Λ) ×ˢ M.region := ⟨mem_univ _, M.centre_mem⟩
  have hd := ((M.smooth _ hzU).contDiffAt
    ((isOpen_univ.prod M.isOpen_region).mem_nhds hzU)).differentiableAt (by simp)
  have hEq : M.centreDerivative = (fderiv ℝ (fun b ↦ M.sectionMap (a, b)) ((0 : M.W), Center)).comp
      (ContinuousLinearMap.inl ℝ M.W B) := by
    rw [fderiv_slice_eq hd]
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
  refine ⟨C, Jc, Bc, hJc, hBc, hC, hCJ, fun v ↦ ?_, fun i ↦ ?_⟩
  · rw [hEq]
    exact hRow v
  · exact selectedEnd_endFrameData G φ (P⋆) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) (selectedDegree G φ) (κ⋆)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u (δ⋆) i
      (Centre.endModelWeight_selectedWeight G φ) M.A M.j M.jet_eq hGuard0 _ b₀ (hRowEnd i)

end SelectedLocalModel

end JainFirst.Unconditional.Polygon.Capping
