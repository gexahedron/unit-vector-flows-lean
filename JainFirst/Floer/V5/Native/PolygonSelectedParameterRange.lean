module

public import JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds
public import JainFirst.Floer.V5.Native.CompactHamiltonianLpAction
public import JainFirst.Floer.V5.Native.IntrinsicPolygonWeightedUniversal
public import JainFirst.Floer.PolygonBlockSeedActions
import JainFirst.NativeInterface.PolygonSmoothCore
import Mathlib.Analysis.Normed.Operator.NormedSpace
import all JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds

/-! The selected parameter's exact singleton slopes and the compact physical
coefficient readback yield density of all intrinsic tests in the actual weighted
target. The topology is that of the original polygon equation. -/

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Distributions ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6

variable {E H M B V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "P" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "Field" k => C^k⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯
local notation "K" => blockBodyCompactSupport d
local notation "R" => PolygonLp (V := B) S p

set_option maxHeartbeats 2400000 in
/-- Native singleton slopes at one exact physical arity approximate the
Hamiltonian action of every smooth test. The compact (C^1) estimate uses the
actual finite-window weighted measure and actual continuous physical features. -/
theorem polygonBlockSeedAction_mem_selectedParameterClosure
    (hn : 2 ≤ n) (hS : S.Valid d)
    (D : PolygonData d σ) (u : ℂ → M) (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (f : ℕ → Field ∞) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (C : P →L[ℝ] R)
    (hSingleton : ∀ j, ⇑(C (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)) =ᵐ[S.measure]
      fun z ↦ w (Nat.pair n j) • polygonBlockSeedAction d S D u frame (f j) z)
    {U : Set V} (hU : IsOpen U) (g : V → OnePoint ℂ × M)
    (hg : ContMDiffOn 𝓘(ℝ,V) Iₛ ∞ g U)
    (v : ℂ → V) (hv : ContinuousOn v K) (hvU : MapsTo v K U)
    (L : ℂ → (V →L[ℝ] F) →L[ℝ] B) (hL : ContinuousOn L K)
    (hCoefficient : ∀ f : Field ∞, ∀ z ∈ K,
      polygonBlockSeedAction d S D u frame f z = L z (fderiv ℝ (f ∘ g) (v z))) :
    ∀ a : Field ∞, ∃ y : R, ⇑y =ᵐ[S.measure] polygonBlockSeedAction d S D u frame a ∧
      y ∈ closure (range C) := by
  let : LocallyCompactSpace (ModelProd ℂ H) := ModelWithCorners.locallyCompactSpace Iₛ
  have hK := isCompact_blockBodyCompactSupport d
  obtain ⟨T,hT,hL⟩ := exists_compactHamiltonianLpAction (I := Iₛ) (p := p)
    hK hK.isClosed.measurableSet (polygonMeasure_lt_top_bodyCompactSupport d hS)
    hU g hg v hv hvU L hL
  have hRead (a : Field ∞) : ⇑(T (hamiltonianSeedToC1 a)) =ᵐ[S.measure]
      polygonBlockSeedAction d S D u frame a := by
    filter_upwards [hL (hamiltonianSeedToC1 a),ae_mem_polygonOpenDisc S] with z hz hzd
    by_cases hzK : z ∈ K
    · simpa only [indicator_of_mem hzK,hCoefficient a z hzK,hamiltonianSeedToC1,ContMDiffMap.coeFn_mk] using hz
    · rw [hz,indicator_of_notMem hzK,polygonBlockSeedAction_zero_off_compact d S hn D u frame a
        (DiscBoundaryExpansion.openDisc_subset_surface d hzd) hzK]
  have hSingleton' (j : ℕ) : C (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1) =
      w (Nat.pair n j) • T (hamiltonianSeedToC1 (f j)) := by
    apply Lp.ext
    filter_upwards [hSingleton j,hRead (f j),Lp.coeFn_smul (w (Nat.pair n j)) (T (hamiltonianSeedToC1 (f j)))]
      with z hz hzT hzSM
    rw [hz,hzSM,Pi.smul_apply,hzT]
  exact fun a ↦ ⟨T (hamiltonianSeedToC1 a),hRead a,
    mem_closure_range_of_hamiltonianSeed_singletons f a (hDense a) C T hT n w hw hSingleton'⟩

set_option maxHeartbeats 2900000 in
/-- The selected parameter operator is onto together with the native map
variation once the literal geometric coefficient and singleton slope are read
back. No derivative-range or test-density premise is needed. -/
theorem surjective_weightedPolygonUniversal_of_selectedParameters
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ B]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hn : 2 ≤ n) (hS : S.Valid d)
    (A : X →L[ℝ] R) (C : P →L[ℝ] R) (hA : A.IsFredholm)
    {J T L₀ : ℂ → B →L[ℝ] B}
    (hJ : ContDiffOn ℝ 3 J openDisc) (hT : ContDiffOn ℝ 2 T openDisc)
    (hJ2 : ∀ z ∈ openDisc, J z * J z = -1)
    (hL₀ : ContDiffOn ℝ 1 L₀ openDisc) (hL₀i : ∀ z ∈ openDisc, (L₀ z).IsInvertible)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ ψ : 𝓓(polygonInteriorOpens,B), ∃ x : X, A x =ᵐ[S.measure] fun z ↦
      L₀ z (fderiv ℝ (ψ : ℂ → B) z 1 + J z (fderiv ℝ (ψ : ℂ → B) z Complex.I) + T z (ψ z)))
    (hσ : σ.IsNondegenerate) (D : PolygonData d σ) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (hFrame : ∀ η : ℂ → B →L[ℝ] ℝ, ContinuousOn η (blockSeedFreeRegion d hn) →
      ContinuousOn (fun z ↦ (⟨u z,(η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle I M))
        (blockSeedFreeRegion d hn))
    (f : ℕ → Field ∞) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (hSingleton : ∀ j, ⇑(C (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)) =ᵐ[S.measure]
      fun z ↦ w (Nat.pair n j) • polygonBlockSeedAction d S D u frame (f j) z)
    {U : Set V} (hU : IsOpen U) (g : V → OnePoint ℂ × M)
    (hg : ContMDiffOn 𝓘(ℝ,V) Iₛ ∞ g U)
    (v : ℂ → V) (hv : ContinuousOn v K) (hvU : MapsTo v K U)
    (L : ℂ → (V →L[ℝ] F) →L[ℝ] B) (hL : ContinuousOn L K)
    (hCoefficient : ∀ f : Field ∞, ∀ z ∈ K,
      polygonBlockSeedAction d S D u frame f z = L z (fderiv ℝ (f ∘ g) (v z))) :
    Surjective (A.coprod C) := by
  let : LocallyCompactSpace (ModelProd ℂ H) := ModelWithCorners.locallyCompactSpace Iₛ
  refine surjective_weightedPolygonUniversal_of_intrinsicInteriorHamiltonians hn hS A C hA
    hJ hT hJ2 hL₀ hL₀i hp hpt hq hqt htest hσ u frame hFrame ?_
  intro H₁ hH₁ _ hSupport
  obtain ⟨a,ha⟩ := exists_polygonBlockSeedAction_eq_intrinsic d S hn hS D u frame H₁ hH₁ hSupport
  obtain ⟨y,hy,hRange⟩ := polygonBlockSeedAction_mem_selectedParameterClosure hn hS
    D u frame f w hw hDense C hSingleton hU g hg v hv hvU L hL hCoefficient a
  exact ⟨y,hy.trans (by
    filter_upwards [ae_mem_polygonOpenDisc S] with z hz
    exact ha z (DiscBoundaryExpansion.openDisc_subset_surface d hz)),hRange⟩

end JainFirst.Floer.V5.Native

