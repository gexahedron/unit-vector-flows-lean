module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactCommonEnds
public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredZeroModel
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsAnalyticFrame

/-! Measure the normalized compact chart in a fixed Hermitian space, preserving the original state index. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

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

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


def Normalized (u : C(Square,Target)) (P : Planes) (Q : Ends) (k : ℤ) : Prop :=
  let L := stripConstantPrincipal (modelStructure (u := u)) 0 P 4
  L.IsFredholm ∧ k = L.index ∧
  (∀ b s, (modelSymplecticForm u).IsLagrangian (P b s)) ∧
  (∀ d b, (modelSymplecticForm u).IsLagrangian (Q d b)) ∧
  (∀ d, Disjoint (Q d false) (Q d true)) ∧
  ∃ (Y : Bool → ℝ → Endo) (Z : Bool → Bool → Endo) (r : ℝ), 0 < r ∧
    (∀ b s, (Y b s).range = P b s) ∧ (∀ d b, (Z d b).range = Q d b) ∧
    (∀ d b x, Z d b (Z d b x) = Z d b x) ∧ (∀ b, ContDiff ℝ ∞ (Y b)) ∧
    ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Y b s - Z d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|)

def Hermitian {n : ℕ} (u : C(Square,Target)) (e : Fibre ≃L[ℝ] H n) : Prop :=
  (∀ x, e (modelStructure (u := u) x) = Complex.I • e x) ∧
  ∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm u x y

theorem measure_chart {n : ℕ} (hn : Module.finrank ℝ Fibre = 2 * (n+1))
    (P : Planes) (Q : Ends) (k : ℤ) (h : Normalized u P Q k) :
    ∃ (e : Fibre ≃L[ℝ] Model n) (Ω : SymplecticForm (Model n)),
      let P' (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
      let Q' (d b : Bool) := (Q d b).map e.toLinearMap
      Hermitian u e ∧
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧
      Ω.Compatible (AlmostComplexStructure.ofComplexModule (Model n)) ∧
      (∀ d b, Ω.IsLagrangian (Q' d b)) ∧
      (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 P' Q') ∧
      k = (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 P' 4).index := by
  obtain ⟨hF,hk,hP,hQ,hT,Y,Z,r,hr,hY,hZ,hB,hA,hR⟩ := h
  rw [← round_matrix u] at hF hk
  obtain ⟨e,Ω,hΩ,hC,hJ,hσ,hL,hD,hM,hI⟩ :=
    exists_normalizedMeasuredZeroWeightModel (modelSymplecticForm u) (round u)
      (round_compatible u) hn P Q hP hQ hT Y Z hA hY hZ hB hr hR hF
  refine ⟨e,Ω,⟨?_,fun x y ↦ (hΩ (e x) (e y)).trans (hσ x y)⟩,hΩ,hC,hL,hD,hM,hk.trans hI⟩
  intro x
  rw [← round_matrix u]
  exact hJ x


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
