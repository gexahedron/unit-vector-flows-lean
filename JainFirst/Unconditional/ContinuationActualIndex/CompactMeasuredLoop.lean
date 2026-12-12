module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactMeasured
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames

/-! The actual fixed-end compact state-index difference as one relative phase loop with the original limiting planes. -/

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


open Pairwise.TrineAmbient

theorem measured_loop {n : ℕ} (hn : Module.finrank ℝ Fibre = 2 * (n+1))
    (g h : Gauges) (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (Q R : Ends) (L : Bool → Bool → Fibre → Prop)
    (hQ : Tangents T Q L) (hR : Tangents S R L)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (P P' : Planes) (k l : ℤ)
    (h₀ : Normalized u (traces g P) (ends g Q) k)
    (h₁ : Normalized v (traces h P') (ends h R) l) :
    ∃ (e f : Fibre ≃L[ℝ] Model n) (Ω : SymplecticForm (Model n))
      (V : Bool → U (n+1)) (A B : Bool → ChordInterval → Model n ≃L[ℂ] Model n)
      (Γ : Path (1 : Circle) 1),
      Hermitian u e ∧ Hermitian v f ∧ (∀ x y, (inner ℂ x y).im = Ω x y) ∧
      (∀ d x, Matrix.UnitaryGroup.toLinearIsometryEquiv (V d) (e x) = f (compareAt T S d x)) ∧
      (∀ b, Continuous fun t ↦ (A b t : Model n →L[ℂ] Model n)) ∧
      (∀ b, Continuous fun t ↦ (B b t : Model n →L[ℂ] Model n)) ∧
      (∀ b s, trineMaslovFramePlane (A b (stripParameter s)) = (traces g P b s).map e.toLinearMap) ∧
      (∀ b s, trineMaslovFramePlane (B b (stripParameter s)) = (traces h P' b s).map f.toLinearMap) ∧
      (∀ b t, Ω.IsLagrangian (trineMaslovFramePlane (A b t))) ∧
      (∀ b t, Ω.IsLagrangian (trineMaslovFramePlane (B b t))) ∧
      (∀ d b, (trineMaslovFramePlane (A b (face d))).map
          ((stripUnitaryComplexFrame (V d)).toLinearMap.restrictScalars ℝ) =
        trineMaslovFramePlane (B b (face d))) ∧
      (∀ t, Γ t = relativeComplexFramePhase A B t) ∧ k - l = Circle.degree Γ := by
  obtain ⟨e,Ω,he,hΩ,hC,hLag,_,⟨M⟩,hk⟩ := measure_chart hn _ _ _ h₀
  obtain ⟨f,Ω',hf,hΩ',hC',hLag',hD,⟨M'⟩,hl⟩ := measure_chart hn _ _ _ h₁
  obtain ⟨V,hV,hMap⟩ := normalized_unitary_comparison T S g h F hu hv Q R L hQ hR
    hface e f he.1 hf.1 he.2 hf.2
  obtain ⟨A,B,Γ,hA,hB,hAP,hBP,hAL,hBL,hEnd,hΓ,hI⟩ :=
    exists_selectedOrderedEnds_analyticFrameLoop Ω Ω' hC hC' hΩ hΩ' M M' hLag hLag' hD V hMap
  have heq : Ω' = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (hΩ' x y).symm.trans (hΩ x y)
  subst Ω'
  exact ⟨e,f,Ω,V,A,B,Γ,he,hf,hΩ,hV,hA,hB,hAP,hBP,hAL,hBL,hEnd,hΓ,
    (congrArg₂ (· - ·) hk hl).trans hI⟩


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
