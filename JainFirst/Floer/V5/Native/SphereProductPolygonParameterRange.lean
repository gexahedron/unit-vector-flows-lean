module

public import JainFirst.Floer.V5.Native.PolygonSelectedParameterRange
public import JainFirst.Floer.V4.SphereProductPolygonSeedPullback
import TauCeti.Geometry.Manifold.IsManifold.Pi

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The actual sphere-product feature calculation supplies the compact
(C^1) continuity used to approximate every intrinsic seed action. -/

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6

variable (D : Type) [Fintype D]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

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

set_option maxHeartbeats 2000000 in
/-- The original sphere-product weighted (L^p) range closure contains the
action of every smooth compactified seed. The fixed graph tube yields the
physical frame and conjugated structure readbacks in the hypotheses. -/
theorem polygonBlockSeedAction_mem_selectedParameterClosure_sphereProduct
    (hn : 2 ≤ n) (hS : S.Valid d) (Q : PolygonData d σ)
    (u : ℂ → M) (hu : ContinuousOn u K)
    (frame : ∀ z, TangentSpace Iₛ (u z) ≃L[ℝ] B)
    (J' : ℂ → Raw →L[ℝ] Raw) (R' : ℂ → Raw →L[ℝ] B)
    (hJ' : ContinuousOn J' K) (hR' : ContinuousOn R' K)
    (hJ : ∀ z ∈ K, ∀ v : TangentSpace Iₛ (u z),
      J' z (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) =
        mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) (Q.complexStructure z (u z) v))
    (hR : ∀ z ∈ K, ∀ v : TangentSpace Iₛ (u z),
      R' z (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) = frame z v)
    (f : ℕ → Field ∞) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (C : P →L[ℝ] R)
    (hSingleton : ∀ j, ⇑(C (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)) =ᵐ[S.measure]
      fun z ↦ w (Nat.pair n j) • polygonBlockSeedAction d S Q u frame (f j) z) :
    ∀ a : Field ∞, ∃ y : R, ⇑y =ᵐ[S.measure] polygonBlockSeedAction d S Q u frame a ∧
      y ∈ closure (range C) := by
  let x (z : ℂ) := sphereProductInclusion D (u z)
  let a := polygonBlockSeedDirection d hn S.first
  let b := polygonBlockSeedDirection d hn (fun z ↦ Complex.I * S.first z)
  let v (z : ℂ) := (polygonBlockSeedCoordinate d hn z,x z)
  let L (z : ℂ) := sphereProductSeedLinearCoefficient D (x z) (a z) (b z) (J' z) (R' z)
  have hKd := (blockBodyCompactSupport_subset_openDisc d).trans (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hCoordinate : ContinuousOn (polygonBlockSeedCoordinate d hn) K :=
    fun z hz ↦ (polygonBlockSeedCoordinate_contDiffAt d hn (hKd hz)).continuousAt.continuousWithinAt
  have hx : ContinuousOn x K := (sphereProductInclusion_contMDiff D).continuous.comp_continuousOn hu
  have hxU : MapsTo x K (sphereProductAmbientOpen D : Set Raw) :=
    fun z _ ↦ sphereProductInclusion_mem_ambientOpen D (u z)
  have ha : ContinuousOn a K :=
    (polygonBlockSeedDirection_continuousOn d hn S.first hS.1.continuousOn).mono hKd
  have hb : ContinuousOn b K :=
    (polygonBlockSeedDirection_continuousOn d hn _ (continuousOn_const.mul hS.1.continuousOn)).mono hKd
  have hL : ContinuousOn L K := sphereProductSeedLinearCoefficient_continuousOn D hx hxU ha hb hJ' hR'
  exact polygonBlockSeedAction_mem_selectedParameterClosure hn hS Q u frame f w hw hDense C hSingleton
    (isOpen_sphereProductSeedFeatureSource D) (sphereProductSeedFeature D)
    (sphereProductSeedFeature_contMDiffOn D) v (hCoordinate.prodMk hx) (fun z hz ↦ hxU hz) L hL
    (fun j z hz ↦ polygonBlockSeedAction_eq_sphereProductSeedCoefficient D d hn S Q u frame
      j z (J' z) (R' z) (hJ z hz) (hR z hz))

end JainFirst.Floer.V5.Native

