module

public import JainFirst.Unconditional.FixedContinuationChain.CompactRepresentative

/-! No class matching is assumed. The signed difference is closed and its Maslov number is the index defect for any finite chain. -/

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
local instance compactSummationFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels



theorem matched_indices
    {N : ℕ} {o i : Key} {left right : Fin (N+1) → Key}
    {A : Cl} {B : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : left 0 = o) (hi : right (Fin.last N) = i)
    (hm : ∀ t : Fin N, right t.castSucc = left t.succ)
    (hu : Represents low high o i A k)
    (hv : ∀ t, Represents low high (left t) (right t) (B t) (l t)) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
      Z.val = A - ∑ t, B t ∧ k - ∑ t, l t = compactMaslov low high h₀ h₁ Z := by
  obtain ⟨m,hu₀,hu₁,hs,hmo,hmi,hA,hk⟩ := hu
  unfold Represents at hv
  choose v hv₀ hv₁ ht hvo hvi hB hl using hv
  have heo := hmo.trans (ho.symm.trans (hvo 0).symm)
  have hei := hmi.trans (hi.symm.trans (hvi (Fin.last N)).symm)
  have hem (t : Fin N) := (hvi t.castSucc).trans ((hm t).trans (hvo t.succ).symm)
  have hc : PolygonClass.boundary (X := TopCat.of Target) labels
      (A - ∑ t, B t) = 0 := by
    rw [map_sub,map_sum,← hA,signedSquareClass_boundary_eq_endChain_sub]
    simp only [← hB,signedSquareClass_boundary_eq_endChain_sub]
    change Measured.chainEnd low high m hu₀ hu₁ true - Measured.chainEnd low high m hu₀ hu₁ false -
      ∑ t, (Measured.chainEnd low high (v t) (hv₀ t) (hv₁ t) true -
        Measured.chainEnd low high (v t) (hv₀ t) (hv₁ t) false) = 0
    rw [sum_end_differences (fun t ↦ Measured.chainEnd low high (v t) (hv₀ t) (hv₁ t) false)
      (fun t ↦ Measured.chainEnd low high (v t) (hv₀ t) (hv₁ t) true)
      (fun t ↦ Measured.chainEnd_eq low high _ _ _ _ (hem t)),
      Measured.chainEnd_eq low high hu₀ hu₁ (hv₀ 0) (hv₁ 0) heo,
      Measured.chainEnd_eq low high hu₀ hu₁ (hv₀ (Fin.last N)) (hv₁ (Fin.last N)) hei,sub_self]
  let Z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker := ⟨_,hc⟩
  refine ⟨Z,rfl,?_⟩
  have hz : Z.val = signedSquareClass labels false true m.map hu₀ hu₁ -
      ∑ t, signedSquareClass labels false true (v t).map (hv₀ t) (hv₁ t) := by
    simp only [hA,hB]
    rfl
  have h := Measured.chain_index low high h₀ h₁ m v hu₀ hu₁ hv₀ hv₁ hs ht heo hei hem Z hz
  simpa only [hk,hl] using h

end JainFirst.Unconditional.FixedContinuationChain.Compact
