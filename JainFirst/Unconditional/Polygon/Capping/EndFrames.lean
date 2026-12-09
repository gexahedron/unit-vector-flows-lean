module

public import JainFirst.Unconditional.Polygon.Centre.SelectedEndModels
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd

/-!
# End frame data of the selected centre derivative, exported (for Lemmas 2 and 4 of C3)

* `EndFrameData K R δ F i row`: the deep-end frames `C Ci T Ti`, strip planes `Q`, side indices,
  depth `start`, frame bound, an invertible full-strip model `stripJetOperator δ Q 4 model` and the
  exact deep identity `model q (jetField C q j) = T q (row (e q) j)`: exactly the hypotheses of
  `Centre.exists_polygonEndModel` that do not mention the operator.
* `EndFrameData.endModelAt`: frame data and `D` acting by `row` give the end models `EndModelAt`.
* `selectedEnd_endFrameData`: a copy of `Centre.selectedEnd_endModelAt` that EXPORTS the frame
  data (actual chart frames, model of `exists_roundGraphPolygonEnd_nativeModel'`).
The frame data depends only on the row deep in the end, so it transfers to every operator whose
row agrees with the centre row beyond the depth (Lemma 2 of C3).
-/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)
open JainFirst.Analysis

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (K : Perturbation (form := form) d) {S : SobolevData}
  (R : AffineEndRadii d hn) (δ : ℝ) (F : Fin (n + 1) → ℂ → Submodule ℝ V) (i : Fin (n + 1))

local notation "out" => decide (i = 0)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart K i)

/-- **End frame data** at end `i` for a jet row: the hypotheses of `Centre.exists_polygonEndModel`
that do not mention the operator. -/
@[expose] def EndFrameData (row : ℂ → (V × V × V) →L[ℝ] V) : Prop :=
  ∃ (Q : Bool → ℝ → Submodule ℝ V) (side : Bool → Fin (n + 1)) (start : ℝ)
    (C Ci T Ti : Point → V →L[ℝ] V) (Mb : ℝ) (model : Lp ((V × V × V) →L[ℝ] V) ∞ μ),
    EqOn (e) (R.chart i).toFun (endHalfStrip (out)) ∧
    (∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      (e) (s, if b then 1 else 0) ∈ d.side (side b)) ∧
    0 ≤ start ∧
    ContDiffOn ℝ ∞ C (endDeep (out) start) ∧ ContDiffOn ℝ ∞ Ci (endDeep (out) start) ∧
    ContDiffOn ℝ ∞ T (endDeep (out) start) ∧ ContDiffOn ℝ ∞ Ti (endDeep (out) start) ∧
    (∀ q ∈ endDeep (out) start, ∀ w, Ci q (C q w) = w ∧ C q (Ci q w) = w) ∧
    (∀ q ∈ endDeep (out) start, ∀ w, Ti q (T q w) = w) ∧
    0 ≤ Mb ∧
    (∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖C q‖ + ‖fderiv ℝ C q‖ + (‖Ci q‖ + ‖fderiv ℝ Ci q‖) + (‖T q‖ + ‖Ti q‖) ≤ Mb) ∧
    (∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (out) →
      start < signedStripTailLength (out) (s, if b then 1 else 0) → ∀ v,
        (C (s, if b then 1 else 0) v ∈ Q b s ↔ v ∈ F (side b) ((e) (s, if b then 1 else 0)))) ∧
    (stripJetOperator δ Q 4 model).IsInvertible ∧
    (∀ᵐ q ∂μ, start < signedStripTailLength (out) q → ∀ j,
      model q (stripFibreJetField C q j) = T q (row ((e) q) j))

variable {K R δ F i}

/-- **Frame data give end models** for every operator acting by the row. -/
theorem EndFrameData.endModelAt [FiniteDimensional ℝ V] {row : ℂ → (V × V × V) →L[ℝ] V}
    (h : EndFrameData K R δ F i row) (hS : S.Valid d) (hC : CylindricalOnEnds K S δ) (hδ : 0 ≤ δ)
    (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4)
    (hD : ∀ x : PolygonW1p S d F 4, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ row z (x.val z)) :
    ∃ (Q : Bool → ℝ → Submodule ℝ V) (start : ℝ), ∀ cutoff : ℝ, start < cutoff →
      EndModelAt R δ D i cutoff Q := by
  obtain ⟨Q, side, start, C, Ci, T, Ti, Mb, model, hEnd, hSide, hstart, hCs, hCis, hTs, hTis,
    hCinv, hTinv, hM, hBound, hTrace, hModel, hId⟩ := h
  exact ⟨Q, start + 1, fun cutoff hcut ↦ exists_polygonEndModel K R i hS hC F Q hEnd side hSide
    hstart C Ci T Ti hCs hCis hTs hTis hCinv hTinv hM hBound hTrace hδ D row hD model hModel hId
    hcut⟩

end Generic

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Λ →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Λ →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Floer.Polygon
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X
          (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))

variable (δ : ℝ)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "L" => V2.decoratedLabels G
local notation "η" => (fun r y w q ↦ κ r w q y)
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" y:max => blockSeedParameterGeometry (η) (hη) (Base) y
local notation "labels" => FloerGeometry.sideLabels X
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (Dt → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "Wₕ" A:max => PolygonW1p (Sₕ) d₀.val (planes A) 4
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ δ


section End

variable (i : Fin (n + 1))

local notation "Pair" => FloerGeometry.stripDataAtEnd (Base) X i
local notation "lower" => Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i
local notation "upper" => Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i
local notation "eK" => StripLikeEnd.toFun (PolygonData.endChart (Kd) i)
local notation "eR" => StripLikeEnd.toFun (AffineEndRadii.chart (Rh) i)
local notation "out" => decide (i = 0)

include hH hRound x z in
/-- **End frame data at one end of a native polygon of the block-seed geometry** (the frames,
model and deep identity of `Centre.selectedEnd_endModelAt`, exported), for any row that equals the
residual linear coefficient deep in the end. -/
theorem selectedEnd_endFrameData (hW : EndModelWeight G φ δ)
    (A : GraphPolygonReferenceField d₀.val u.toFun) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₕ) A.features w.val)
    (hGuard : ∀ w ∈ d₀.val.surface, graphPolygonResidualInput hn d₀ δ A (Center) w 0 ∈ (Ω))
    (row : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre)
    (s₀ : ℝ)
    (hRowEnd : ∀ q ∈ openStrip, s₀ < signedStripTailLength (out) q →
      row ((eK) q) = (LC) (graphPolygonResidualInput hn d₀ δ A (Center) ((eK) q) 0)) :
    EndFrameData (Kd) (Rh) δ (planes A) i row := by
  classical
  have hPairEq : (Pair) = pair (lower) (upper) := by
    unfold FloerGeometry.stripDataAtEnd
    rw [blockFloerGeometry_pairData]
    cases i using Fin.cases <;> rfl
  have hHam : (Pair).hamiltonian = (roundGraphHeightPairData G φ (lower) (upper)).hamiltonian := by
    rw [hPairEq]
    exact hH _ _
  obtain ⟨g, hg⟩ := exists_endChord (G := G) (pair := pair) (degree := degree) (κ := κ) (hκ := hκ)
    (a := a) (X := X) (x := x) (z := z) i
  let gH : HamiltonianChord (roundGraphHeightPairData G φ (lower) (upper)) ((L) (lower))
      ((L) (upper)) := ⟨g.val, by rw [← hHam]; exact g.property⟩
  obtain ⟨ψ, hx, c, hzero, hLowH, hUpH, hCenter, hInv⟩ := hW (lower) (upper) gH
  have hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (Pair) 0 1 ⁻¹' (L) (upper))
      c.upperPlane := by
    have hF : chordFlow (Pair) 0 1 = chordFlow (roundGraphHeightPairData G φ (lower) (upper)) 0 1 :=
      funext (chordFlow_congr_hamiltonian' _ _ hHam 0 1)
    rw [hF]
    exact hUpH
  have hSel := blockSeedParameterGeometry_matchesEnds pair (J₀) (hJ) degree (η) (hη) a
  have hPairs : (Selected a).pairData = pair := by
    rw [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData, blockFloerGeometry_pairData]
  have hChart : ((Selected a).polygonData n X d₀.val).endChart i = (Kd).endChart i := by
    rw [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  obtain ⟨st₃, -, model, hModel, hNat⟩ := exists_roundGraphPolygonEnd_nativeModel' G φ hn d₀ δ pair
    (J₀) (hJ) degree X (Selected a) u A i hSel hPairs hChart hH hRound hGuard g hg ψ hx hzero c
    hCenter hInv
  have hEndK : ∀ q ∈ closedStrip, (eK) q = (eR) q :=
    fun q hq ↦ blockFloerGeometry_chart d₀.val hn pair X (J₀) (hJ) degree i hq
  have hAs : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u.toFun ((eR) (s, t))) g.val
      (endFilter (out)) univ := by
    have h := u.asymptotic i
    rw [hg] at h
    have hfun : (fun s (t : ChordInterval) ↦
        u.toFun ((((Selected a).polygonData n X d₀.val).endChart i).toFun (s, t))) =
        fun s (t : ChordInterval) ↦ u.toFun ((eR) (s, t)) := by
      funext s t
      rw [hChart, hEndK (s, t) t.2]
    rwa [hfun] at h
  have hLimR := chordFlowRawEnd_tendsto (Pair) (sphereProductForm_isSymplectic Dt).isNondegenerate
    g (u := u.toFun ∘ (eR)) hAs
  obtain ⟨st₁, -, B₁, hB₁, hCs, hCis, hCinvt, hψs, hB₁b⟩ :=
    exists_bounded_graphPolygonEndChartFrame G φ (labels) hn d₀ δ A (Pair) i ψ j hJet hx hzero hLimR
  obtain ⟨st₂, -, B₂, hB₂, hTs, hTis, hTinvt, hB₂b⟩ :=
    exists_bounded_graphPolygonEndTargetFrames' G φ (labels) hn d₀ δ A (Pair) i ψ (J₀) u.smooth j
      hJet hx hzero hLimR
  let C : ℝ × ℝ → Fibre →L[ℝ] Fibre := fun q ↦
    chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eR) (A.tube G φ (labels))) q 0
  let AR := stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eR)))
  let T : ℝ × ℝ → Fibre →L[ℝ] Fibre := fun q ↦ (AR q).comp (C q)
  let Ti : ℝ × ℝ → Fibre →L[ℝ] Fibre := fun q ↦ (C q).inverse.comp (-AR q)
  let start : ℝ := max (max st₁ st₂) (max st₃ (max s₀ 0))
  have hsub : ∀ s, s ≤ start → endDeep (out) start ⊆
      {q | s < signedStripTailLength (out) q} ∩ closedStrip :=
    fun s hs q hq ↦ ⟨lt_of_le_of_lt hs hq.1, hq.2⟩
  have h1 : st₁ ≤ start := le_max_of_le_left (le_max_left _ _)
  have h2 : st₂ ≤ start := le_max_of_le_left (le_max_right _ _)
  have h3 : st₃ ≤ start := le_max_of_le_right (le_max_left _ _)
  have h4 : s₀ ≤ start := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h5 : 0 ≤ start := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hCinv : ∀ q ∈ endDeep (out) start, ∀ w, (C q).inverse (C q w) = w ∧ C q ((C q).inverse w) = w :=
    fun q hq w ↦ ⟨(hCinvt q (hsub st₁ h1 hq)).inverse_apply_self w,
      (hCinvt q (hsub st₁ h1 hq)).self_apply_inverse w⟩
  have hTinv : ∀ q ∈ endDeep (out) start, ∀ w, Ti q (T q w) = w := by
    intro q hq w
    obtain ⟨hI, hEq⟩ := hTinvt q (hsub st₂ h2 hq)
    have h := hI.inverse_apply_self w
    rw [hEq] at h
    exact h
  have hBound : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      ‖C q‖ + ‖fderiv ℝ C q‖ + (‖(C q).inverse‖ + ‖fderiv ℝ (fun q ↦ (C q).inverse) q‖) +
        (‖T q‖ + ‖Ti q‖) ≤ B₁ + B₂ := by
    intro q hq hlen
    have a1 := hB₁b q hq (lt_of_le_of_lt h1 hlen)
    have a2 := hB₂b q hq (lt_of_le_of_lt h2 hlen)
    linarith
  have hTrace : ∀ b s, (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) →
      start < signedStripTailLength (out) (s, if b then (1 : ℝ) else 0) → ∀ v,
        (C (s, if b then 1 else 0) v ∈ c.planes b s ↔
          v ∈ (planes A) (harmonicEndSideIndex i b) ((eK) (s, if b then 1 else 0))) := by
    intro b s hs hlen v
    rw [hEndK _ hs.2]
    exact harmonicGraphEndChartFrame_mem_plane G φ hn d₀ X A u.onSide pair (J₀) (hJ) degree i ψ c
      hLowH hUpper b hs (hψs _ ⟨lt_of_le_of_lt h1 hlen, hs.2⟩) v
  have hSide : ∀ b s, (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) →
      (eK) (s, if b then 1 else 0) ∈ d₀.val.side (harmonicEndSideIndex i b) := by
    intro b s hs
    rw [hEndK _ hs.2]
    exact harmonicGraphEnd_map_side hn d₀ i b hs
  have hEnd : EqOn (eK) ((Rh).chart i).toFun (endHalfStrip (out)) := fun q hq ↦ hEndK q hq.2
  obtain ⟨hS, hC⟩ := blockFloerGeometry_harmonicSobolev pair (J₀) (hJ) degree X d₀.val hn δ
  have hO : MeasurableSet (openStrip : Set (ℝ × ℝ)) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hEqC : EqOn (fun q ↦ chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels)))
      q 0) C closedStrip :=
    graphPolygonEndChartFrame_eqOn_harmonic G φ hn d₀ X A pair (J₀) (hJ) degree i ψ
  have hId : ∀ᵐ q ∂(volume.restrict openStrip : Measure (ℝ × ℝ)),
      start < signedStripTailLength (out) q → ∀ jj,
        model q (stripFibreJetField C q jj) = T q (row ((eK) q) jj) := by
    filter_upwards [hNat, ae_restrict_mem hO] with q hq hqO hlen jj
    have hm : model q (stripFibreJetField (fun z ↦ chartFibreFDeriv
        (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels))) z 0) q jj) =
        stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eK))) q
          (chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels))) q 0
            ((LC) (graphPolygonResidualInput hn d₀ δ A (Center) ((eK) q) 0) jj)) :=
      (hq (le_of_lt (lt_of_le_of_lt h3 hlen))).2 jj
    have hloc : (fun q ↦ chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels)))
        q 0) =ᶠ[𝓝 q] C :=
      Filter.eventuallyEq_of_mem (closedStrip_mem_nhds hqO) hEqC
    have hA : stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eK))) q = AR q := by
      simp only [AR, stripEndChartPrincipal, chordFlowRawEnd, Function.comp_apply,
        hEndK q (Ioo_subset_Icc_self hqO)]
    have hc : chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels))) q 0 = C q :=
      hEqC (Ioo_subset_Icc_self hqO)
    rw [stripFibreJetField_congr hloc, hA, hc, ← hRowEnd q hqO (lt_of_le_of_lt h4 hlen)] at hm
    exact hm
  exact ⟨c.planes, harmonicEndSideIndex i, start, C, fun q ↦ (C q).inverse, T, Ti, B₁ + B₂, model,
    hEnd, hSide, h5, hCs.mono (hsub st₁ h1), hCis.mono (hsub st₁ h1), hTs.mono (hsub st₂ h2),
    hTis.mono (hsub st₂ h2), hCinv, hTinv, (add_pos hB₁ hB₂).le, hBound, hTrace, hModel, hId⟩

end End

end JainFirst.Unconditional.Polygon.Capping
