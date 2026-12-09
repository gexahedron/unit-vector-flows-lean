module

public import JainFirst.Floer.V5.Native.SphereProductPolygonParameterRange
public import JainFirst.Floer.V5.Native.PolygonBlockSeedResidualSlope
public import JainFirst.Floer.V4.SphereProductCotangentFrames
import all JainFirst.Floer.ConsecutiveBlockSeedCovectors
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

import JainFirst.NativeInterface.PolygonSmoothCore

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The explicit sphere-product frame, signed Hamiltonian coefficients and
separable perturbations give the actual weighted universal surjectivity adapter. -/

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Distributions ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open V4 NativeInterface NativeInterface.V2 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6

theorem blockSeedFreeRegion_subset_bodyCompactSupport
    {n : ℕ} (d : Domain n) (hn : 2 ≤ n) :
    blockSeedFreeRegion d hn ⊆ blockBodyCompactSupport d := by
  rintro _ ⟨ζ,hζ,rfl⟩
  let h₁ : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  let B := ConsecutiveMarkBlock.entire h₁
  let z := blockCoreParameterization d hn ζ
  have hNear : ‖ζ-Complex.I‖ < 1/16 := by simpa only [mem_ball,dist_eq_norm] using hζ
  have hPos := im_pos_of_norm_sub_I_le (show ‖ζ-Complex.I‖ ≤ 1/8 by linarith)
  have hz := DiscBoundaryExpansion.openDisc_subset_surface d
    (blockCoreParameterization_mem_openDisc d hn hPos)
  have hCoord : blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = ζ :=
    blockCoreParameterization_coordinate d hn hPos
  apply mem_blockBodyCompactSupport_of_active d hz B
  have hExt : blockExteriorWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1 :=
    blockExteriorWeight_entire h₁ _ _
  rw [blockBodyWeight,hExt,hCoord,blockCoreBump_one (hNear.le.trans (by norm_num)),mul_one]
  exact one_ne_zero

variable (D : Type) [Fintype D]
  {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {d : Domain n} {S : SobolevData}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

local notation "P" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "Raw" => (D → Vec3)
local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "I₁" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) Iₛ)
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "σ" => sphereProductForm D
local notation "Field" k => C^k⟮I₁, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯
local notation "K" => blockBodyCompactSupport d
local notation "R" => PolygonLp (V := B) S p

set_option maxHeartbeats 3000000 in
/-- The actual selected affine perturbations and the original Fredholm
derivative form an onto operator on the literal weighted polygon target. -/
theorem surjective_sphereProductPolygonUniversal_of_selectedAffineSection
    (hn : 2 ≤ n) (hS : S.Valid d)
    (A : X →L[ℝ] R) (C : P →L[ℝ] R) (hA : A.IsFredholm)
    {J T L : ℂ → B →L[ℝ] B}
    (hJ : ContDiffOn ℝ 3 J openDisc) (hT : ContDiffOn ℝ 2 T openDisc)
    (hJ2 : ∀ z ∈ openDisc, J z * J z = -1)
    (hL : ContDiffOn ℝ 1 L openDisc) (hLi : ∀ z ∈ openDisc, (L z).IsInvertible)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ ψ : 𝓓(polygonInteriorOpens,B), ∃ x : X, A x =ᵐ[S.measure] fun z ↦
      L z (fderiv ℝ (ψ : ℂ → B) z 1 + J z (fderiv ℝ (ψ : ℂ → B) z Complex.I) + T z (ψ z)))
    (Q : PolygonData d σ) (data : P → PolygonData d σ) (hZero : data 0 = Q)
    (u : ℂ → M) (hu : ContinuousOn u K) (frame : ∀ z, TangentSpace Iₛ (u z) ≃L[ℝ] B)
    (J' : ℂ → Raw →L[ℝ] Raw) (R' : ℂ → Raw →L[ℝ] B)
    (hJ' : ContinuousOn J' K) (hR' : ContinuousOn R' K)
    (hJRead : ∀ z ∈ K, ∀ v : TangentSpace Iₛ (u z),
      J' z (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) =
        mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) (Q.complexStructure z (u z) v))
    (hRRead : ∀ z ∈ K, ∀ v : TangentSpace Iₛ (u z),
      R' z (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) = frame z v)
    (f : ℕ → Field ∞) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (base : R)
    (hSection : ∀ a, ⇑(base + C a) =ᵐ[S.measure]
      (fun z ↦ frame z ((data a).residualAlong u z (S.first z))))
    (hFixedJ : ∀ a z, z ∈ openDisc → (data a).complexStructure z = Q.complexStructure z)
    (hSingletonField : ∀ j z, z ∈ openDisc → ∀ x v,
      (data (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)).hamiltonianForm z x v =
        Q.hamiltonianForm z x v + w (Nat.pair n j) *
          blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v) :
    Surjective (A.coprod C) := by
  have hU := blockSeedFreeRegion_subset_bodyCompactSupport d hn
  have hFrame := continuousOn_sphereProduct_of_ambientFrame D u (hu.mono hU) frame
    R' (hR'.mono hU) (fun z hz ↦ hRRead z (hU hz))
  have hSingleton := polygonBlockSeedParameterSingleton_ae hn Q data hZero u frame f w base C
    hSection hFixedJ hSingletonField
  have hRange := polygonBlockSeedAction_mem_selectedParameterClosure_sphereProduct D hn hS Q u hu frame J' R'
    hJ' hR' hJRead hRRead f w hw hDense C hSingleton
  refine surjective_weightedPolygonUniversal_of_intrinsicInteriorHamiltonians hn hS A C hA
    hJ hT hJ2 hL hLi hp hpt hq hqt htest (sphereProductForm_isSymplectic D).isNondegenerate u frame hFrame ?_
  intro H hH _ hSupport
  obtain ⟨a,ha⟩ := exists_polygonBlockSeedAction_eq_intrinsic d S hn hS Q u frame H hH hSupport
  obtain ⟨y,hy,hC⟩ := hRange a
  exact ⟨y,hy.trans (by
    filter_upwards [ae_mem_polygonOpenDisc S] with z hz
    exact ha z (DiscBoundaryExpansion.openDisc_subset_surface d hz)),hC⟩

end JainFirst.Floer.V5.Native

