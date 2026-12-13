module

public import JainFirst.Unconditional.CompactCompositionInverse.Patches

/-! An invertible comparison on each of the three patches gives a uniform inverse at the retained weight. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)

local instance patchModelFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Each reference operator acts on its own actual trace field. The geometric
length occurs in the identification with the whole strip only. -/
structure SpliceModel (δ : ℝ) (Q : ℝ → Planes) (S : ℝ → Symbol) (i : Fin 3) where
  planes : Planes
  coefficient : Symbol
  ds : ∀ᵐ z ∂ν, ∀ w : V, coefficient z (0,w,0) = w
  invertible : (stripJetOperator 0 planes 4 coefficient).IsInvertible
  patch : SplicePatch δ Q S planes coefficient i

theorem inverse_of_spliceModels [FiniteDimensional ℝ V]
    (δ : ℝ) (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (L : ∀ i, SpliceModel δ Q S i) :
    ∃ M > (0 : ℝ), ∀ᶠ R in atTop,
      ∃ F : StripLp (E := V) 4 →L[ℝ] StripW1p δ (Q R) 4,
        (stripJetOperator δ (Q R) 4 (S R)).comp F = ContinuousLinearMap.id ℝ _ ∧
        F.comp (stripJetOperator δ (Q R) 4 (S R)) = ContinuousLinearMap.id ℝ _ ∧ ‖F‖ ≤ M := by
  let X := fun i ↦ (L i).planes
  let A := fun i ↦ (L i).coefficient
  obtain ⟨B₀,B₁,h₀,h₁,hc⟩ := splice_cutoffs δ Q S hS X A (fun i ↦ (L i).patch) (fun i ↦ (L i).ds)
  have he (i : Fin 3) : ∃ e : StripW1p 0 (X i) 4 ≃L[ℝ] StripLp (E := V) 4,
      e.toContinuousLinearMap = stripJetOperator 0 (X i) 4 (A i) := (L i).invertible
  choose e heq using he
  refine fixedWeight_splice_inverse 4 δ X Q (fun R ↦ ![R,0,-R]) S A
    (fun i ↦ (e i).symm.toContinuousLinearMap) ?_ ?_ hS B₀ B₁ h₀ h₁ ?_
  · intro i
    rw [← heq i]
    exact ContinuousLinearMap.ext fun v ↦ (e i).apply_symm_apply v
  · intro i x
    rw [← heq i]
    exact (e i).symm_apply_apply x
  · intro ε hε
    filter_upwards [hc ε hε] with R hR
    obtain ⟨b,c,_,_,hp,hb,hf,hr⟩ := hR
    exact ⟨b,c,hp,hb,hf,hr⟩

end JainFirst.Native.StripAnalysis
