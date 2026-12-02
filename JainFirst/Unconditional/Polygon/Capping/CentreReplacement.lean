module

public import JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart
public import JainFirst.Unconditional.Polygon.Capping.EndFrameModels
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.NativeInterface.V2.Application

/-!
# Lemma 2 of C3 for the literal centre derivative of the shared chart

* `SelectedLocalModel.centre_endFrameModels`: the literal fixed centre derivative acts by its native
  body row, and every end carries a strengthened `EndFrameModel` with the plane identifications of
  its transverse constant model.
* `SelectedLocalModel.exists_centreDeepReplacement` (**Lemma 2**): an operator `D'` on the SAME
  completed source, Fredholm with `D'.index = M.centreDerivative.index`, acting by an explicit row
  equal to the centre row off the deep collars, whose deep symbol in the frames of every end equals
  the end symbol up to depth `a i` and the constant symbol `∂s + J_i ∂t` beyond `a i + 1`, with
  identity `∂s` coefficient and a smooth genuine complex structure as `∂t` coefficient throughout
  (small-norm deep replacement, Tau Ceti `exists_pos_isFredholm_and_index_eq_of_norm_sub_lt`).
  It also exports (for the gauge of the linear excision, node `linear-excision`) the collar formula
  `sym' = replaceJet sym J_i β_i` beyond depth `a i - 1` with `‖J_i‖ ‖sym - const‖ ≤ 1` there, a
  total-reality margin `θ` of the end planes with `(2‖J_i‖² + 1) ‖sym - const‖ ≤ θ / 2` there, and the
  body form `row = nativeBodyJetRow _ Jc Bc` of the centre row (`Jc` compatible with the constant
  model form, `Jc`, `Bc` smooth on the surface).
* (node `cap-degree`) the per-end clause of both theorems ends with three components passed through
  from `selectedEnd_endFrameModel`: the chosen chord is the end chord of the generators
  (`endPaths X x z i = g.val`), the constant model is invertible on `|ν| < ε` with `δ⋆ < ε`, and the
  source frame `C` is the fibre derivative of the end chart tube.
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
open JainFirst.Native.Slice.Block (stripFibreJetField)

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

/-- **Body row and strengthened end frame models of the literal centre derivative.** -/
theorem centre_endFrameModels :
    ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      (∀ v : M.W, (M.centreDerivative v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦
        PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
            ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w) (v.val w)) ∧
      ∀ i : Fin (n + 1), ∃ m : EndFrameModel (Kd) (Rh) (δ⋆)
        (GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide) i
        (fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
            ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w)),
        ∃ (ψ : PartialDiffeomorph (sphereProductModel Dt) 𝓘(ℝ, Fibre) (Dt → UnitSphere) Fibre ∞)
          (g : HamiltonianChord (FloerGeometry.stripDataAtEnd (Base) X i)
            (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
            (V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))),
          g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
          ψ.toOpenPartialHomeomorph.IsImage
            (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)) m.c.lowerPlane ∧
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow (FloerGeometry.stripDataAtEnd (Base) X i) 0 1 ⁻¹'
            V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))
            m.c.upperPlane ∧
          (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = m.c.principal 0 ∧
          m.sym = stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X i)
            (u.toFun ∘ ((Kd).endChart i).toFun)) ∧
          (selectedGeometry G φ a).endPaths X x z i = g.val ∧
          (∃ ε > δ⋆, ∀ ν : ℝ, |ν| < ε →
            (Native.Slice.Block.stripConstantPrincipal (m.c.principal 0) ν m.c.planes 4).IsInvertible) ∧
          m.C = fun q ↦ chartFibreFDeriv (polygonEndChartTube (FloerGeometry.stripDataAtEnd (Base) X i) ψ
            (StripLikeEnd.toFun (AffineEndRadii.chart (Rh) i)) (M.A.tube G φ (labels))) q 0 := by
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
  · exact selectedEnd_endFrameModel G φ (P⋆) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) (selectedDegree G φ) (κ⋆)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u (δ⋆) i
      (Centre.endModelWeightInterval_selectedWeight G φ) M.A M.j M.jet_eq hGuard0 _ b₀ (hRowEnd i)

/-- **Lemma 2 of C3 (deep replacement) for the literal centre derivative of the shared chart.** -/
theorem exists_centreDeepReplacement :
    ∃ (row : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre)
      (m : ∀ i : Fin (n + 1), EndFrameModel (Kd) (Rh) (δ⋆)
        (GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide) i row),
      (∀ v : M.W, (M.centreDerivative v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ row w (v.val w)) ∧
      (∀ i : Fin (n + 1), ∃ (ψ : PartialDiffeomorph (sphereProductModel Dt) 𝓘(ℝ, Fibre) (Dt → UnitSphere) Fibre ∞)
          (g : HamiltonianChord (FloerGeometry.stripDataAtEnd (Base) X i)
            (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
            (V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))),
          g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
          ψ.toOpenPartialHomeomorph.IsImage
            (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)) (m i).c.lowerPlane ∧
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow (FloerGeometry.stripDataAtEnd (Base) X i) 0 1 ⁻¹'
            V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))
            (m i).c.upperPlane ∧
          (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = (m i).c.principal 0 ∧
          (m i).sym = stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X i)
            (u.toFun ∘ ((Kd).endChart i).toFun)) ∧
          (selectedGeometry G φ a).endPaths X x z i = g.val ∧
          (∃ ε > δ⋆, ∀ ν : ℝ, |ν| < ε →
            (Native.Slice.Block.stripConstantPrincipal ((m i).c.principal 0) ν (m i).c.planes 4).IsInvertible) ∧
          (m i).C = fun q ↦ chartFibreFDeriv (polygonEndChartTube (FloerGeometry.stripDataAtEnd (Base) X i) ψ
            (StripLikeEnd.toFun (AffineEndRadii.chart (Rh) i)) (M.A.tube G φ (labels))) q 0) ∧
      ∃ (D' : M.W →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4)
        (row' : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre) (a' : Fin (n + 1) → ℝ)
        (sym' : Fin (n + 1) → ℝ × ℝ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre),
        D'.IsFredholm ∧ D'.index = M.centreDerivative.index ∧
        (∀ v : M.W, (D' v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ row' w (v.val w)) ∧
        (∀ z, (∀ k, ∀ q ∈ endInterior k, ((Kd).endChart k).toFun q = z →
          signedStripTailLength (decide (k = 0)) q ≤ a' k) → row' z = row z) ∧
        (∀ k, (m k).start + 3 ≤ a' k ∧
          (∀ q ∈ openStrip, (m k).start < signedStripTailLength (decide (k = 0)) q → ∀ j,
            sym' k q (stripFibreJetField (m k).C q j) =
              (m k).T q (row' (((Kd).endChart k).toFun q) j)) ∧
          (∀ q ∈ openStrip, signedStripTailLength (decide (k = 0)) q ≤ a' k →
            sym' k q = (m k).sym q) ∧
          (∀ q ∈ openStrip, a' k + 1 ≤ signedStripTailLength (decide (k = 0)) q →
            sym' k q = stripTailConstantSymbol ((m k).c.principal 0)) ∧
          (∀ q b, sym' k q (0, b, 0) = b) ∧
          (∀ q ∈ openStrip, (m k).start < signedStripTailLength (decide (k = 0)) q →
            jetPrincipal (sym' k q) * jetPrincipal (sym' k q) = -1) ∧
          ContDiffOn ℝ ∞ (sym' k)
            {q | q ∈ openStrip ∧ (m k).start < signedStripTailLength (decide (k = 0)) q} ∧
          (∀ q ∈ openStrip, a' k - 1 < signedStripTailLength (decide (k = 0)) q →
            sym' k q = replaceJet ((m k).sym q) ((m k).c.principal 0)
              (stripTailModelCutoff (decide (k = 0)) (a' k) q) ∧
            ‖(m k).c.principal 0‖ *
              ‖(m k).sym q - stripTailConstantSymbol ((m k).c.principal 0)‖ ≤ 1) ∧
          (∃ θ > (0 : ℝ), (∀ P : Fibre →L[ℝ] Fibre, ‖P - (m k).c.principal 0‖ ≤ θ →
              ∀ b s, Disjoint ((m k).c.planes b s) (((m k).c.planes b s).map (P : Fibre →ₗ[ℝ] Fibre))) ∧
            ∀ q ∈ openStrip, a' k - 1 < signedStripTailLength (decide (k = 0)) q →
              (2 * ‖(m k).c.principal 0‖ ^ 2 + 1) *
                ‖(m k).sym q - stripTailConstantSymbol ((m k).c.principal 0)‖ ≤ θ / 2)) ∧
        ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
          ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
          (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
          EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
          row = fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
            (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport (Center))
              ((Src).discTransportInverse (Center)) w) (Jc w) (Bc w) := by
  obtain ⟨C, Jc, Bc, hJc', hBc', hCc', hCJ', hD, hm⟩ := M.centre_endFrameModels
  choose m hpl using hm
  have hzU : (a, ((0 : M.W), Center)) ∈ (univ : Set Λ) ×ˢ M.region := ⟨mem_univ _, M.centre_mem⟩
  have hd := ((M.smooth _ hzU).contDiffAt
    ((isOpen_univ.prod M.isOpen_region).mem_nhds hzU)).differentiableAt (by simp)
  have hEq : M.centreDerivative = (fderiv ℝ (fun b ↦ M.sectionMap (a, b)) ((0 : M.W), Center)).comp
      (ContinuousLinearMap.inl ℝ M.W B) := by
    rw [fderiv_slice_eq hd]
  have hF : M.centreDerivative.IsFredholm := by
    rw [hEq]
    exact M.fixed_isFredholm
  obtain ⟨ε, hε, hstab⟩ := hF.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  obtain ⟨hS, hC⟩ := blockFloerGeometry_harmonicSobolev (P⋆) (J₀) (hJ) (selectedDegree G φ) X d₀.val
    hn (δ⋆)
  obtain ⟨D', row', a', sym', hnorm, hx, hoff, hk⟩ :=
    exists_deepReplacement hS hC M.centreDerivative _ hD m (half_pos hε)
  obtain ⟨hF', hI⟩ := hstab D' (hnorm.trans_lt (half_lt_self hε))
  exact ⟨_, m, hD, hpl, D', row', a', sym', hF', hI, hx, hoff, hk, C, Jc, Bc, hJc', hBc', hCc',
    hCJ', rfl⟩

end SelectedLocalModel

end JainFirst.Unconditional.Polygon.Capping
