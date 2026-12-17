module

public import JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground
public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout
public import JainFirst.Pairwise.TrineHeightGluingParameterReadout
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Smooth actual coefficient readouts on the fixed neck

The full original bounded source ball is retained. The principal and
lower-order coefficient operators, restricted to the fixed unit neck,
are jointly smooth in neck length and in the original bounded field.
-/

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
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background
local notation "Domain" => (Set.prod I.whole_data.domain (ball (0 : Fibre) (2 * I.whole_data.radius)))

/-- Principal coefficients of the smooth compact-window extension. -/
def TrineHeightGluingInverseFamily.smoothParameterPrincipal
    (ℓ : ℝ) (x : Point →ᵇ Fibre) : Point →ᵇ (Fibre →L[ℝ] Fibre) :=
  boundedOpenComposition G Domain I.whole_data.principal_smooth.continuousOn
    (spatialGluingParameterPair (trineHeightGluingSmoothParameterBackground L R ℓ) x)

/-- Lower-order coefficients of the smooth compact-window extension. -/
def TrineHeightGluingInverseFamily.smoothParameterResidual
    (ℓ : ℝ) (x : Point →ᵇ Fibre) : Point →ᵇ Fibre :=
  boundedOpenComposition F Domain I.whole_data.residual_smooth.continuousOn
    (spatialGluingParameterPair (trineHeightGluingSmoothParameterBackground L R ℓ) x)

attribute [local irreducible] trineSpatialGluingWholeBackground
  trineHeightGluingParameterBackground trineHeightGluingSmoothParameterBackground
  trineSpatialGluingParameterWholeBackground spatialGluingParameterClosedTranslate

/-- Exact readback of the retained original coefficient operators needs
only the domain already supplied by the inverse family. -/
theorem TrineHeightGluingInverseFamily.eventually_parameterReadout_exact :
    ∀ᶠ ℓ : ℝ in atTop, ∀ x : Point →ᵇ Fibre, ‖x‖ < 2 * I.whole_data.radius →
      ∀ z ∈ Floer.closedStrip,
        I.parameterPrincipal L R ψ B ℓ x z = G (background ℓ z,x z) ∧
        I.parameterResidual L R ψ B ℓ x z = F (background ℓ z,x z) := by
  filter_upwards [I.eventually_parameterBackground_domain L R ψ B] with ℓ hℓ
  intro x hx z hz
  have hx' : x ∈ ball 0 (2 * I.whole_data.radius) := by
    simpa only [mem_ball,dist_zero_right] using hx
  have hG := spatialGluingParameterReadout_apply G I.whole_data.principal_smooth.continuousOn hℓ.2 hx' z
  have hF := spatialGluingParameterReadout_apply F I.whole_data.residual_smooth.continuousOn hℓ.2 hx' z
  rw [trineHeightGluingParameterBackground_eq_on L R ℓ hz] at hG hF
  exact ⟨hG,hF⟩

/-- A produced ray supports smooth compact-window extensions which
agree with the original operators at every point of the unit neck. -/
theorem TrineHeightGluingInverseFamily.exists_smoothParameterReadout_ray :
    ∃ ℓ₀ : ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (Point →ᵇ Fibre) ↦ I.smoothParameterPrincipal L R ψ B p.1 p.2)
        (Ioi ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × (Point →ᵇ Fibre) ↦ I.smoothParameterResidual L R ψ B p.1 p.2)
        (Ioi ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) ∧
      ∀ ℓ ≥ ℓ₀, ∀ x : Point →ᵇ Fibre, ‖x‖ < 2 * I.whole_data.radius →
        ∀ z ∈ K,
          I.parameterPrincipal L R ψ B ℓ x z = I.smoothParameterPrincipal L R ψ B ℓ x z ∧
          I.parameterResidual L R ψ B ℓ x z = I.smoothParameterResidual L R ψ B ℓ x z := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (I.eventually_smoothParameterBackground_domain L R ψ B)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (I.eventually_parameterReadout_exact L R ψ B)
  let c := max a b
  have hDomain (ℓ : ℝ) (hℓ : ℓ ∈ Ioi c) :
      trineHeightGluingSmoothParameterBackground L R ℓ ∈ boundedCompositionDomain I.whole_data.domain :=
    ha ℓ ((le_max_left a b).trans hℓ.le)
  refine ⟨c,?_,?_,?_⟩
  · exact contDiffOn_spatialGluingSmoothParameterReadout G I.whole_data.domain_isOpen
      I.whole_data.principal_smooth (trineHeightGluingSmoothParameterBackground L R)
      (contDiff_trineHeightGluingSmoothParameterBackground L R) (Ioi c) hDomain
  · exact contDiffOn_spatialGluingSmoothParameterReadout F I.whole_data.domain_isOpen
      I.whole_data.residual_smooth (trineHeightGluingSmoothParameterBackground L R)
      (contDiff_trineHeightGluingSmoothParameterBackground L R) (Ioi c) hDomain
  · intro ℓ hℓ x hx z hz
    have hx' : x ∈ ball 0 (2 * I.whole_data.radius) := by
      simpa only [mem_ball,dist_zero_right] using hx
    have hd := ha ℓ ((le_max_left a b).trans hℓ)
    have he := hb ℓ ((le_max_right a b).trans hℓ) x hx z hz.2
    have hG := spatialGluingParameterReadout_apply G I.whole_data.principal_smooth.continuousOn hd hx' z
    have hF := spatialGluingParameterReadout_apply F I.whole_data.residual_smooth.continuousOn hd hx' z
    rw [trineHeightGluingSmoothParameterBackground_eq_on L R ℓ hz] at hG hF
    exact ⟨he.1.trans hG.symm,he.2.trans hF.symm⟩

/-- The actual original coefficient operators, restricted to their
fixed unit neck, are jointly infinitely differentiable on the original
bounded source ball. -/
theorem TrineHeightGluingInverseFamily.exists_contDiff_parameterWindowReadout_ray :
    ∃ ℓ₀ : ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (Point →ᵇ Fibre) ↦
        spatialGluingSmoothParameterWindowRestrict (I.parameterPrincipal L R ψ B p.1 p.2))
        (Ioi ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × (Point →ᵇ Fibre) ↦
        spatialGluingSmoothParameterWindowRestrict (I.parameterResidual L R ψ B p.1 p.2))
        (Ioi ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) := by
  obtain ⟨a,hG,hF,hEq⟩ := I.exists_smoothParameterReadout_ray L R ψ B
  refine ⟨a,?_,?_⟩
  · refine ((spatialGluingSmoothParameterWindowRestrict (X := Fibre →L[ℝ] Fibre)).contDiff.comp_contDiffOn hG).congr ?_
    intro p hp
    apply ContinuousMap.ext
    intro z
    exact (hEq p.1 hp.1.le p.2 (by simpa only [mem_ball,dist_zero_right] using hp.2) z z.property).1
  · refine ((spatialGluingSmoothParameterWindowRestrict (X := Fibre)).contDiff.comp_contDiffOn hF).congr ?_
    intro p hp
    apply ContinuousMap.ext
    intro z
    exact (hEq p.1 hp.1.le p.2 (by simpa only [mem_ball,dist_zero_right] using hp.2) z z.property).2

end JainFirst.Pairwise.TrineAmbient
