module

public import JainFirst.Pairwise.TrineHeightGluingParameterBackground
import all JainFirst.Pairwise.TrineSpatialGluingParameterReadout
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Actual coefficient operators over the neck parameter

On a ray of sufficiently long necks the retained principal and residual
coefficients are jointly continuous in neck length and in the bounded
fibre field. The statement concerns the supremum-norm coefficient
operators and retains literal agreement with the physical coefficients
on the full closed strip.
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

/-- The principal coefficient as an operator on bounded fibre fields,
with the actual finite coefficient domain. -/
def TrineHeightGluingInverseFamily.parameterPrincipal
    (ℓ : ℝ) (x : Point →ᵇ Fibre) : Point →ᵇ (Fibre →L[ℝ] Fibre) :=
  boundedOpenComposition G Domain I.whole_data.principal_smooth.continuousOn
    (spatialGluingParameterPair (trineHeightGluingParameterBackground L R ℓ) x)

/-- The lower-order coefficient as an operator on bounded fibre fields. -/
def TrineHeightGluingInverseFamily.parameterResidual
    (ℓ : ℝ) (x : Point →ᵇ Fibre) : Point →ᵇ Fibre :=
  boundedOpenComposition F Domain I.whole_data.residual_smooth.continuousOn
    (spatialGluingParameterPair (trineHeightGluingParameterBackground L R ℓ) x)

/-- A produced long-neck ray supports jointly continuous actual
coefficient operators. The full bounded fibre field is allowed to vary,
and the exact physical readback holds at both strip boundaries. -/
theorem TrineHeightGluingInverseFamily.exists_parameterReadout_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ,
      ContinuousOn (fun p : ℝ × (Point →ᵇ Fibre) ↦ I.parameterPrincipal L R ψ B p.1 p.2)
        (Ici ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) ∧
      ContinuousOn (fun p : ℝ × (Point →ᵇ Fibre) ↦ I.parameterResidual L R ψ B p.1 p.2)
        (Ici ℓ₀ ×ˢ ball 0 (2 * I.whole_data.radius)) ∧
      ∀ ℓ ≥ ℓ₀, ∀ x : Point →ᵇ Fibre, ‖x‖ < 2 * I.whole_data.radius →
        ∀ z ∈ Floer.closedStrip,
          I.parameterPrincipal L R ψ B ℓ x z = G (background ℓ z, x z) ∧
          I.parameterResidual L R ψ B ℓ x z = F (background ℓ z, x z) := by
  have hb := continuous_trineHeightGluingParameterBackground L R ε hε hπ hH hRound
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (I.eventually_parameterBackground_domain L R ψ B)
  have hAdmissible (ℓ : ℝ) (hℓ : ℓ ∈ Ici ℓ₀) :
      trineHeightGluingParameterBackground L R ℓ ∈ boundedCompositionDomain I.whole_data.domain :=
    (hℓ₀ ℓ hℓ).2
  refine ⟨ℓ₀, ?_, ?_, ?_⟩
  · exact continuousOn_spatialGluingParameterReadout G I.whole_data.domain_isOpen
      I.whole_data.principal_smooth (trineHeightGluingParameterBackground L R) hb (Ici ℓ₀) hAdmissible
  · exact continuousOn_spatialGluingParameterReadout F I.whole_data.domain_isOpen
      I.whole_data.residual_smooth (trineHeightGluingParameterBackground L R) hb (Ici ℓ₀) hAdmissible
  · intro ℓ hℓ x hx z hz
    have hx' : x ∈ ball 0 (2 * I.whole_data.radius) := by
      simpa only [mem_ball, dist_zero_right] using hx
    have hG := spatialGluingParameterReadout_apply G I.whole_data.principal_smooth.continuousOn
      (hAdmissible ℓ hℓ) hx' z
    have hF := spatialGluingParameterReadout_apply F I.whole_data.residual_smooth.continuousOn
      (hAdmissible ℓ hℓ) hx' z
    rw [trineHeightGluingParameterBackground_eq_on L R ℓ hz] at hG hF
    exact ⟨hG, hF⟩

end JainFirst.Pairwise.TrineAmbient
