module

public import JainFirst.Unconditional.FixedContinuationChain.CompactWinding

/-! The angular endpoint corrections of a matched chain telescope in the original compact brane class. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)

open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

open Pairwise.TrineThomChain

namespace Measured

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels


theorem chain_index {N : ℕ} (m : Measured D n) (l : Fin (N+1) → Measured D n)
    (hu₀ : ∀ t, m.map (t,chordStart) ∈ low.support)
    (hu₁ : ∀ t, m.map (t,chordFinish) ∈ high.support)
    (hv₀ : ∀ i t, (l i).map (t,chordStart) ∈ low.support)
    (hv₁ : ∀ i t, (l i).map (t,chordFinish) ∈ high.support)
    (hu : m.Supports low high) (hv : ∀ i, (l i).Supports low high)
    (ho : m.key false = (l 0).key false)
    (hi : m.key true = (l (Fin.last N)).key true)
    (hm : ∀ i : Fin N, (l i.castSucc).key true = (l i.succ).key false)
    (B : (PolygonClass.boundary (X := TopCat.of Target) labels).ker)
    (hB : B.val = signedSquareClass labels false true m.map hu₀ hu₁ -
      ∑ i, signedSquareClass labels false true (l i).map (hv₀ i) (hv₁ i)) :
    m.index - ∑ i, (l i).index = compactMaslov low high h₀ h₁ B := by
  obtain ⟨_,_,hP,tm⟩ := hu
  obtain ⟨ref,cost,hF⟩ := simultaneous_framing (n := n) pair
  obtain ⟨X⟩ := hF m tm
  have t (i) : Boundaries (l i).T labels pair edges (l i).P false true (hv₀ i) (hv₁ i) ∧
      Nonempty ((l i).Framing ref cost) := by
    obtain ⟨_,_,hR,tl⟩ := hv i
    exact ⟨hR,hF (l i) tl⟩
  let Y (i) := Classical.choice (t i).2
  have hw := winding low high h₀ h₁ m l hu₀ hu₁ hv₀ hv₁ hP (fun i ↦ (t i).1)
    X Y ho hi hm B hB
  have ht := sum_end_differences (fun i ↦ cost ((l i).key false)) (fun i ↦ cost ((l i).key true))
    (fun i ↦ congrArg cost (hm i))
  rw [← hi,← ho] at ht
  have hs : (∑ i, ((l i).index : ℝ) * (2 * Real.pi)) =
      (∑ i, complexBoundaryAngle (Y i).E (Y i).hE) -
        (cost (m.key true) - cost (m.key false)) := by
    rw [← ht,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Y i).angle]
    ring
  have hr : ((m.index - ∑ i, (l i).index : ℤ) : ℝ) =
      (compactMaslov low high h₀ h₁ B : ℝ) := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    apply mul_right_cancel₀ hpi.ne'
    push_cast
    rw [sub_mul,Finset.sum_mul,hs,hw,X.angle]
    ring
  exact_mod_cast hr

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
