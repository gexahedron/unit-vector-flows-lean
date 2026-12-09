module

public import JainFirst.Unconditional.Polygon.Centre.EndModels
public import JainFirst.Unconditional.Polygon.Centre.EndModelWeight
public import JainFirst.Unconditional.Polygon.Chart.CentreFredholm
public import JainFirst.Unconditional.Polygon.Centre.EndTargetFrames
public import JainFirst.Unconditional.Polygon.Centre.EndNativeModel
public import JainFirst.NativeInterface.V2.BlockSeedEndGeometry
public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
public import JainFirst.NativeInterface.V2.GraphPolygonEndJetIntertwining
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenEndZero
public import JainFirst.Floer.V4.PolygonCharts.HarmonicGraphEndSourceMaps
public import JainFirst.NativeInterface.V2.GraphPolygonAffineTubeRegion
public import JainFirst.NativeInterface.V2.GraphPolygonAffineNativeBodyRow
public import JainFirst.NativeInterface.PolygonEndSupportThreshold
public import JainFirst.NativeInterface.PolygonInteriorLinearization
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd

/-!
# End models of the literal centre derivative of the selected chart (package C2)

`selectedEnd_endModelAt`: at one end of a native polygon `u` on a normalized stable domain of the
block-seed geometry, for any operator `D` acting by a pointwise row that equals the residual linear
coefficient `LC (Q (e q))` deep in the end, the end data `EndModelAt` exist beyond some depth. The
frames are the actual chart frames (`exists_bounded_graphPolygonEndChartFrame`,
`exists_bounded_graphPolygonEndTargetFrames`), the model and the exact conjugation identity come
from `exists_roundGraphPolygonEnd_nativeModel`, the constant chord inverse from `EndModelWeight`.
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
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)
open JainFirst.Analysis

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

omit [Fintype V] in
include x z in
/-- The chord at an end, as a chord of the strip datum at that end. -/
theorem exists_endChord (i : Fin (n + 1)) :
    ∃ g : HamiltonianChord (FloerGeometry.stripDataAtEnd (Base) X i)
        ((L) (Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i))
        ((L) (Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i)),
      (Selected a).endPaths X x z i = g.val := by
  cases i using Fin.cases with
  | zero => exact ⟨z, rfl⟩
  | succ j => exact ⟨x j, rfl⟩

/-- Equal Hamiltonians give equal chord flows. -/
theorem chordFlow_congr_hamiltonian' (P Q : StripData (I := Iₛ) (sphereProductForm Dt))
    (h : P.hamiltonian = Q.hamiltonian) (s t : ℝ) (y : Dt → UnitSphere) :
    chordFlow P s t y = chordFlow Q s t y := by
  unfold chordFlow chordVectorField
  rw [h]

omit [Fintype V] in
/-- At the centre the partner coordinates are `(0, 1)` on every end of the block polygon. -/
theorem polygonPartnerCoordinates_center_end (i : Fin (n + 1)) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d₀.val.surface) (hσ : EqOn σ id d₀.val.surface) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
    polygonPartnerCoordinates (Sₕ) d₀.val d₀.val τ σ (((Kd).endChart i).toFun q) = (0, 1) := by
  obtain ⟨hS, hC⟩ := blockFloerGeometry_harmonicSobolev pair (J₀) (hJ) degree X d₀.val hn δ
  have hw : ((Kd).endChart i).toFun q ∈ d₀.val.surface :=
    ((Kd).endChart i).mapsTo_surface (interior_subset hq)
  have h1 := sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hw
  obtain ⟨hfirst, hsecond, -, -⟩ := hC i q hq
  have hconf := ((Kd).endChart i).conformal q hq
  have h2 : (Sₕ).sourceFrame (((Kd).endChart i).toFun q) (0, 1) =
      Complex.I * (Sₕ).first (((Kd).endChart i).toFun q) := by
    rw [SobolevData.sourceFrame_apply]
    simp only [zero_smul, one_smul, zero_add]
    rw [hsecond, hfirst, hconf]
  obtain ⟨e, he⟩ := (Sₕ).sourceFrame_isInvertible hS hw
  apply e.injective
  have he' : ∀ v, e v = (Sₕ).sourceFrame (((Kd).endChart i).toFun q) v := fun v ↦ by
    rw [← he]; rfl
  rw [he', he', h1, h2]

omit [Fintype V] in
/-- **The centre body row equals the residual linear coefficient deep in every end**: the
partner coordinates are `(0, 1)`, the seed window vanishes, and the residual principal part is the
tube principal part on the end. -/
theorem centreRow_eq_residualCoefficient_on_end (A : GraphPolygonReferenceField d₀.val u.toFun)
    (i : Fin (n + 1)) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d₀.val.surface) (hσ : EqOn σ id d₀.val.surface)
    {Jc Bc seed : ℂ → Fibre →L[ℝ] Fibre} (χ : ℂ → ℝ)
    (hJExact : EqOn Jc (fun w ↦ graphPolygonResidualComplex G φ (labels) (u.toFun 0) hn d₀ pair X
      (J₀) (hJ) (graphPolygonResidualInput hn d₀ δ A (Center) w 0)) d₀.val.surface)
    (hBExact : EqOn Bc (fun w ↦ fiberHadamardFactor (graphPolygonResidualFrozen G φ (labels)
      (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)) (graphPolygonResidualInput hn d₀ δ A (Center) w 0) +
        χ w • seed w) d₀.val.surface)
    {q : ℝ × ℝ} (hq : q ∈ interior (endHalfStrip (decide (i = 0))))
    (hχ : χ (((Kd).endChart i).toFun q) = 0) :
    PolygonBodyLocalization.nativeBodyJetRow
        (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val τ σ (((Kd).endChart i).toFun q))
        (Jc (((Kd).endChart i).toFun q)) (Bc (((Kd).endChart i).toFun q)) =
      (LC) (graphPolygonResidualInput hn d₀ δ A (Center) (((Kd).endChart i).toFun q) 0) := by
  have hw : ((Kd).endChart i).toFun q ∈ d₀.val.surface :=
    ((Kd).endChart i).mapsTo_surface (interior_subset hq)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [PolygonBodyLocalization.nativeBodyJetRow_apply, hJExact hw, hBExact hw]
  beta_reduce
  have h0 : (0 : ℝ) • seed (((Kd).endChart i).toFun q) = 0 :=
    ContinuousLinearMap.ext fun w ↦ by simp
  rw [hχ, h0, add_zero, polygonPartnerCoordinates_center_end (G := G) (pair := pair)
    (degree := degree) (hn := hn) (X := X) (d₀ := d₀) (δ := δ) i hτ hσ hq]
  change _ = graphPolygonResidualPrincipal G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)
      (graphPolygonResidualInput hn d₀ δ A (Center) (((Kd).endChart i).toFun q) 0) v +
    fiberHadamardFactor (graphPolygonResidualFrozen G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ))
      (graphPolygonResidualInput hn d₀ δ A (Center) (((Kd).endChart i).toFun q) 0) v.1
  rw [graphPolygonResidualPrincipal_center_end G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X i
    (interior_subset hq) (0 : Fibre)]

section End

variable (i : Fin (n + 1))

local notation "Pair" => FloerGeometry.stripDataAtEnd (Base) X i
local notation "lower" => Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i
local notation "upper" => Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i
local notation "eK" => StripLikeEnd.toFun (PolygonData.endChart (Kd) i)
local notation "eR" => StripLikeEnd.toFun (AffineEndRadii.chart (Rh) i)
local notation "out" => decide (i = 0)

include hH hRound x z in
/-- **End data at one end of a native polygon of the block-seed geometry**, for any operator
acting by a pointwise row that equals the residual linear coefficient deep in the end. -/
theorem selectedEnd_endModelAt (hδ : 0 ≤ δ) (hW : EndModelWeight G φ δ)
    (A : GraphPolygonReferenceField d₀.val u.toFun) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₕ) A.features w.val)
    (hGuard : ∀ w ∈ d₀.val.surface, graphPolygonResidualInput hn d₀ δ A (Center) w 0 ∈ (Ω))
    (D : (Wₕ A) →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4)
    (row : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre)
    (hD : ∀ v : Wₕ A, (D v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ row w (v.val w))
    (s₀ : ℝ)
    (hRowEnd : ∀ q ∈ openStrip, s₀ < signedStripTailLength (out) q →
      row ((eK) q) = (LC) (graphPolygonResidualInput hn d₀ δ A (Center) ((eK) q) 0)) :
    ∃ (Q : Bool → ℝ → Submodule ℝ Fibre) (start : ℝ), ∀ cutoff : ℝ, start < cutoff →
      EndModelAt (Rh) δ D i cutoff Q := by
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
  refine ⟨c.planes, start + 1, fun cutoff hcut ↦ ?_⟩
  exact exists_polygonEndModel (Kd) (Rh) i hS hC (planes A) c.planes hEnd (harmonicEndSideIndex i)
    hSide h5 C (fun q ↦ (C q).inverse) T Ti (hCs.mono (hsub st₁ h1)) (hCis.mono (hsub st₁ h1))
    (hTs.mono (hsub st₂ h2)) (hTis.mono (hsub st₂ h2)) hCinv hTinv (add_pos hB₁ hB₂).le hBound
    hTrace hδ D row hD model hModel hId hcut

end End

include hH hRound x z in
/-- **C2: the literal centre derivative of the selected native chart is Fredholm.** At every
native polygon `u` on a normalized stable domain of the block-seed geometry, the chart data of the
native local model (`V4.exists_graphPolygonSeed_localModel`, including the reference tube equation
`T.tube = A.tube`) has a fixed-domain derivative at the centre that is Fredholm, given the
end-model weight condition at `δ`. -/
theorem exists_selectedCentreChart_isFredholm (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 → (pair a b).complexStructure.freezeSmooth t = (J₀))
    (hW : EndModelWeight G φ δ) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (N : (Wₕ A) × (Fin (n - 2) → ℝ) → PolygonLp (V := Fibre) (Sₕ) 4)
      (region : Set ((Wₕ A) × (Fin (n - 2) → ℝ))),
      T.tube = A.tube G φ (labels) ∧ IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧
      N (0, Center) = 0 ∧ region ⊆ T.region (harmonicNormalizedSource hn d₀).transportParameters ∧
      ContDiffOn ℝ ∞ N region ∧
      (∀ b ∈ region, N b = 0 →
        ∃ w : Floer.Polygon ((Selected a).polygonData n X ((harmonicNormalizedSource hn d₀).domain b.2))
          ((L) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (harmonicNormalizedSource hn d₀).discTransportInverse b.2) ∧
      ((fderiv ℝ N (0, Center)).comp
        (ContinuousLinearMap.inl ℝ (Wₕ A) (Fin (n - 2) → ℝ))).IsFredholm := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, -, hJet, hU, hr, -, hGuard, hχC, -, hχSupp,
    hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, -, hZero0, -, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree κ hκ a hn X d₀ x z u δ hδ hBoundary
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, hJExact, hBExact, -, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X
      κ T hTube j hJet hU hr hGuard window hCenter h₀ h₁ hH₁ a χ hχC hWindow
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
      (κ := κ) (hκ := hκ) (a := a) (hn := hn) (X := X) (d₀ := d₀) (x := x) (z := z) (u := u)
      (δ := δ) A i hτ hσ χ hJExact hBExact hqI hχ0
  obtain ⟨cutoff, hcut, hEM⟩ := polygonEndModels_of_forall_end (Rh) δ _ fun i ↦
    selectedEnd_endModelAt G φ pair hH hRound degree κ hκ a hn X d₀ x z u δ i hδ.le hW A j hJet
      hGuard0 _ _ hRow b₀ (hRowEnd i)
  refine ⟨A, T, _, _, hTube, hRegion, hCenter, hZero0, hRegT, Chart.contDiffOn_slice a hSmooth,
    fun b hb h0 ↦ (hZeros b hb a h0).2, ?_⟩
  exact Chart.isFredholm_of_polygonEndModels G φ (labels) A u.onSide _ (Rh) hcut T
    (harmonicPolygonSobolevData_valid d₀.val hn δ) hτ hσ C (fun w _ ↦ hC w) hJc hBc hCJ _ hRow hEM

end JainFirst.Unconditional.Polygon.Centre
