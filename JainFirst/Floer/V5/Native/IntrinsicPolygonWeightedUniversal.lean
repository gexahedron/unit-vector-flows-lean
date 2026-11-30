module

public import JainFirst.Floer.V5.Native.IntrinsicPolygonUniversal
public import JainFirst.NativeInterface.PolygonWeightedCokernel
public import JainFirst.Floer.ConsecutiveBlockSeedWeightedWindow

/-! The intrinsic detector uses the genuine native weighted polygon completion
and its actual free source window. -/

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {X P B E H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  {S : SobolevData} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

set_option maxHeartbeats 1800000 in
/-- The original weighted polygon universal operator is onto whenever the actual
parameter derivative realizes the local smooth intrinsic tests. No Euclidean
symplectic identification of the varying target fibre is required. -/
theorem surjective_weightedPolygonUniversal_of_intrinsicInteriorHamiltonians
    (hn : 2 ≤ n) (hS : S.Valid d)
    (A : X →L[ℝ] PolygonLp (V := B) S p) (C : P →L[ℝ] PolygonLp (V := B) S p)
    (hA : A.IsFredholm) {J T L : ℂ → B →L[ℝ] B}
    (hJ : ContDiffOn ℝ 3 J openDisc) (hT : ContDiffOn ℝ 2 T openDisc)
    (hJ2 : ∀ z ∈ openDisc, J z * J z = -1)
    (hL : ContDiffOn ℝ 1 L openDisc) (hLi : ∀ z ∈ openDisc, (L z).IsInvertible)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ ψ : 𝓓(polygonInteriorOpens,B), ∃ x : X, A x =ᵐ[S.measure] fun z ↦
      L z (fderiv ℝ (ψ : ℂ → B) z 1 + J z (fderiv ℝ (ψ : ℂ → B) z Complex.I) + T z (ψ z)))
    (hσ : σ.IsNondegenerate) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (hFrame : ∀ η : ℂ → B →L[ℝ] ℝ, ContinuousOn η (blockSeedFreeRegion d hn) →
      ContinuousOn (fun z ↦ (⟨u z,(η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle I M))
        (blockSeedFreeRegion d hn))
    (hAction : ∀ H : ℂ → M → ℝ, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry H) →
      HasCompactSupport (uncurry H) → tsupport (uncurry H) ⊆ blockSeedFreeRegion d hn ×ˢ (univ : Set M) →
      ∃ y : PolygonLp (V := B) S p,
        y =ᵐ[S.measure] (fun z ↦ -(frame z) (σ.hamiltonianVectorField (H z) (u z))) ∧
        y ∈ closure (range C)) :
    Surjective (A.coprod C) := by
  let U := blockSeedFreeRegion d hn
  have hU : IsOpen U := isOpen_blockSeedFreeRegion d hn
  have hUDisc : U ⊆ openDisc := blockSeedFreeRegion_subset_openDisc d hn
  refine surjective_polygonUniversal_of_intrinsicInteriorHamiltonians A C hA hσ u frame hU
    (polygonMeasure_blockSeedFreeRegion_lt_top d hn hS)
    (fun _ hV hO hN ↦ polygonMeasure_pos_on_blockSeedFreeRegion d hn hS hV hO hN)
    ?_ hFrame hAction
  intro ℓ hℓ
  obtain ⟨η,hη,_,hRead,hUC⟩ := exists_polygonContinuousCokernel hS A hJ hT hJ2 hL hLi hp hpt hq hqt htest ℓ hℓ
  exact ⟨η,hη.mono hUDisc,hRead,fun h ↦ hUC U hU (blockSeedFreeRegion_nonempty d hn) hUDisc h⟩

end JainFirst.Floer.V5.Native

