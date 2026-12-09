module

public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground
public import JainFirst.Pairwise.TrineHeightGluingParameterBackground
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Analysis.BoundedOpenComposition

/-! Smooth compact-neck backgrounds of the retained height-gluing family. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "K" => spatialGluingParameterOffsetWindow

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)

local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- A fixed compact-window extension of the original whole background.
Every value in the unit neck is retained exactly. -/
def trineHeightGluingSmoothParameterBackground (ℓ : ℝ) : Point →ᵇ Whole :=
  spatialGluingSmoothParameterWindowExtend
    (trineSpatialGluingSmoothParameterCompactBackground
      L.representative R.representative L.transport R.transport
      L.component.background R.component.background ℓ)

/-- Native smoothness of the retained representatives proves infinite
differentiability of the compact-window background in the uniform norm. -/
theorem contDiff_trineHeightGluingSmoothParameterBackground :
    ContDiff ℝ ∞ (trineHeightGluingSmoothParameterBackground L R) :=
  (spatialGluingSmoothParameterWindowExtend (F := Whole)).contDiff.comp
    (contDiff_trineSpatialGluingSmoothParameterCompactBackground
      L.representative R.representative L.transport R.transport
      L.component.background R.component.background
      L.component.background_jet R.component.background_jet)

theorem trineHeightGluingSmoothParameterBackground_eq_on (ℓ : ℝ) {z : Point} (hz : z ∈ K) :
    trineHeightGluingSmoothParameterBackground L R ℓ z = background ℓ z := by
  change background ℓ (spatialGluingSmoothParameterWindowClip z : Point) = background ℓ z
  rw [spatialGluingSmoothParameterWindowClip_eq hz]

/-- Compact restriction preserves the original coefficient domain. -/
theorem trineHeightGluingSmoothParameterBackground_closure_range (ℓ : ℝ) :
    closure (range (trineHeightGluingSmoothParameterBackground L R ℓ)) ⊆
      closure (range (background ℓ)) := by
  apply closure_mono
  rintro _ ⟨z,rfl⟩
  exact ⟨spatialGluingSmoothParameterWindowClip z,rfl⟩

variable (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

/-- The existing eventual coefficient domain controls the smooth
compact-window extension without further native or asymptotic premises. -/
theorem TrineHeightGluingInverseFamily.eventually_smoothParameterBackground_domain :
    ∀ᶠ ℓ : ℝ in atTop,
      trineHeightGluingSmoothParameterBackground L R ℓ ∈ boundedCompositionDomain I.whole_data.domain := by
  filter_upwards [I.whole_data.background] with ℓ hℓ
  exact (trineHeightGluingSmoothParameterBackground_closure_range L R ℓ).trans hℓ.2.1

end JainFirst.Pairwise.TrineAmbient
