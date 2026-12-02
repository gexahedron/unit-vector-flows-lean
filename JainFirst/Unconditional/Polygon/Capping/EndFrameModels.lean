module

public import JainFirst.Unconditional.Polygon.Capping.EndFrames
public import JainFirst.Unconditional.Polygon.Capping.DeepReplacement
public import JainFirst.Unconditional.Polygon.Capping.EndNativeModelDecay
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd

/-!
# Strengthened end frame models of the selected geometry (Lemma 2 of C3)

`selectedEnd_endFrameModel`: a copy of `selectedEnd_endFrameData` producing the strengthened
`EndFrameModel` (transverse constant model `c` of `EndModelWeight`, explicit deep symbol
`stripEndChartJetSymbol J₀ ψ (chordFlowRawEnd Pair (u ∘ e))` with decay, smoothness, genuine complex
structure and the pointwise deep identity), together with the plane identifications
`ψ.IsImage (L lower) c.lowerPlane`, `ψ.IsImage (chordFlow⁻¹ (L upper)) c.upperPlane`,
`ψ (chord start) = 0` and `J₀.chartPushforward ψ 0 = c.principal 0`.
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
/-- **Strengthened end frame model at one end of a native polygon of the block-seed geometry**,
with the plane identifications of the constant model. The last three components (node `cap-degree`,
appended so that the earlier ones keep their positions) export what the proof already has: the chord
`g` is the end chord of the generators (`exists_endChord`), the constant model is invertible on an
interval `|ν| < ε` with `δ < ε` (`EndModelWeightInterval`), and the source frame `C` is the fibre
derivative of the end chart tube. -/
theorem selectedEnd_endFrameModel (hW : EndModelWeightInterval G φ δ)
    (A : GraphPolygonReferenceField d₀.val u.toFun) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₕ) A.features w.val)
    (hGuard : ∀ w ∈ d₀.val.surface, graphPolygonResidualInput hn d₀ δ A (Center) w 0 ∈ (Ω))
    (row : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre)
    (s₀ : ℝ)
    (hRowEnd : ∀ q ∈ openStrip, s₀ < signedStripTailLength (out) q →
      row ((eK) q) = (LC) (graphPolygonResidualInput hn d₀ δ A (Center) ((eK) q) 0)) :
    ∃ m : EndFrameModel (Kd) (Rh) δ (planes A) i row,
      ∃ (ψ : PartialDiffeomorph (Iₛ) 𝓘(ℝ, Fibre) (Dt → UnitSphere) Fibre ∞)
        (g : HamiltonianChord (Pair) ((L) (lower)) ((L) (upper))),
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ψ.toOpenPartialHomeomorph.IsImage ((L) (lower)) m.c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (Pair) 0 1 ⁻¹' (L) (upper)) m.c.upperPlane ∧
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = m.c.principal 0 ∧
        m.sym = stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eK))) ∧
        (Selected a).endPaths X x z i = g.val ∧
        (∃ ε > δ, ∀ ν : ℝ, |ν| < ε →
          (Native.Slice.Block.stripConstantPrincipal (m.c.principal 0) ν m.c.planes 4).IsInvertible) ∧
        m.C = fun q ↦ chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eR) (A.tube G φ (labels))) q 0 := by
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
  obtain ⟨ψ, hx, c, hzero, hLowH, hUpH, hCenter, hInv, hIv⟩ := hW (lower) (upper) gH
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
  obtain ⟨st₃, -, model, hModel, hEqM, hDec, hSm, hPt⟩ :=
    exists_roundGraphPolygonEnd_nativeModel_decay G φ hn d₀ δ pair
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
  let sym := stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eK)))
  have hDeep : ∀ q ∈ openStrip, start < signedStripTailLength (out) q → ∀ jj,
      sym q (stripFibreJetField C q jj) = T q (row ((eK) q) jj) := by
    intro q hqO hlen jj
    obtain ⟨-, -, hm⟩ := hPt q hqO (le_of_lt (lt_of_le_of_lt h3 hlen))
    have hm' := hm jj
    beta_reduce at hm'
    have hloc : (fun q ↦ chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels)))
        q 0) =ᶠ[𝓝 q] C :=
      Filter.eventuallyEq_of_mem (closedStrip_mem_nhds hqO) hEqC
    have hA : stripEndChartPrincipal (J₀) ψ (chordFlowRawEnd (Pair) (u.toFun ∘ (eK))) q = AR q := by
      simp only [AR, stripEndChartPrincipal, chordFlowRawEnd, Function.comp_apply,
        hEndK q (Ioo_subset_Icc_self hqO)]
    have hc : chartFibreFDeriv (polygonEndChartTube (Pair) ψ (eK) (A.tube G φ (labels))) q 0 = C q :=
      hEqC (Ioo_subset_Icc_self hqO)
    rw [stripFibreJetField_congr hloc, hA, hc, ← hRowEnd q hqO (lt_of_le_of_lt h4 hlen)] at hm'
    exact hm'
  have hModelEq : ∀ᵐ q ∂(volume.restrict openStrip : Measure (ℝ × ℝ)),
      start < signedStripTailLength (out) q → model q = sym q := by
    filter_upwards [hEqM] with q hq hlen
    exact hq (le_of_lt (lt_of_le_of_lt h3 hlen))
  have hsq : ∀ q ∈ openStrip, start < signedStripTailLength (out) q →
      jetPrincipal (sym q) * jetPrincipal (sym q) = -1 := fun q hq hlen ↦
    jetPrincipal_stripEndChartJetSymbol_mul_self (J₀) ψ _
      (hPt q hq (le_of_lt (lt_of_le_of_lt h3 hlen))).1
  have hsm : ContDiffOn ℝ ∞ sym {q | q ∈ openStrip ∧ start < signedStripTailLength (out) q} :=
    hSm.mono fun q hq ↦ ⟨hq.1, lt_of_le_of_lt h3 hq.2⟩
  let m : EndFrameModel (Kd) (Rh) δ (planes A) i row :=
    { c := c, side := harmonicEndSideIndex i, start := start, C := C, Ci := fun q ↦ (C q).inverse,
      T := T, Ti := Ti, Mb := B₁ + B₂, model := model, sym := sym, end_eq := hEnd,
      side_mem := hSide, start_nonneg := h5, C_smooth := hCs.mono (hsub st₁ h1),
      Ci_smooth := hCis.mono (hsub st₁ h1), T_smooth := hTs.mono (hsub st₂ h2),
      Ti_smooth := hTis.mono (hsub st₂ h2), C_inv := hCinv, T_inv := hTinv,
      Mb_nonneg := (add_pos hB₁ hB₂).le, bound := hBound, trace := hTrace,
      model_invertible := hModel, const_invertible := hInv, model_eq := hModelEq,
      sym_ds := fun q b ↦ stripEndChartJetSymbol_ds (J₀) ψ _ q b, sym_sq := hsq, sym_smooth := hsm,
      decay := hDec, deep := hDeep }
  exact ⟨m, ψ, g, hx, hzero, hLowH, hUpper, hCenter, rfl, hg, hIv, rfl⟩

end End

end JainFirst.Unconditional.Polygon.Capping
