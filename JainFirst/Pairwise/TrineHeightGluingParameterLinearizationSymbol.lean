module

public import JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationCoefficient
public import JainFirst.Pairwise.TrineHeightGluingParameterReadout
public import JainFirst.Pairwise.TrineHeightGluingInverseOperators
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Native.StripSpatialSection
import all JainFirst.Pairwise.TrineHeightGluingInverse

/-!
# The continuous original center symbol of the retained gluing family

The symbol is read from the actual finite nonlinear equation. Every
admissible physical tube packet has precisely this L-infinity coefficient.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis JainFirst.Native JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Jet" => Fibre × Fibre × Fibre
local notation "Symbol" => Lp (Jet →L[ℝ] Fibre) ∞ μ
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B
local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius ℓ

/-- Smoothness of the exact full raw-jet coefficient on the original
finite feature domain and original twice-radius ball. -/
theorem TrineHeightGluingInverseFamily.parameterLinearizationCoefficient_smooth :
    ContDiffOn ℝ ∞ (spatialJetCoefficient G (fiberHadamardFactor F)) Domain :=
  contDiffOn_spatialGluingParameterLinearizationCoefficient G F I.whole_data.domain_isOpen
    (mul_pos (by norm_num) I.whole_data.radius_pos)
    I.whole_data.principal_smooth I.whole_data.residual_smooth

/-- The canonical L-infinity symbol of the original center derivative.
The raw weighted jet convention is the same one used by every tube packet. -/
def TrineHeightGluingInverseFamily.parameterLinearizationSymbol (ℓ : ℝ) : Symbol :=
  BoundedContinuousFunction.toLpTop μ ℝ
    (boundedOpenComposition (spatialJetCoefficient G (fiberHadamardFactor F)) Domain
      (I.parameterLinearizationCoefficient_smooth L R ψ B).continuousOn
      (spatialGluingParameterPair (trineHeightGluingParameterBackground L R ℓ)
        (0 : Point →ᵇ Fibre)))

attribute [local irreducible] trineSpatialGluingWholeBackground
  trineHeightGluingParameterBackground trineSpatialGluingParameterWholeBackground
  spatialGluingParameterClosedTranslate

/-- The canonical symbol reads the literal principal coefficient and
fiber derivative of the original residual on the physical strip. -/
theorem TrineHeightGluingInverseFamily.parameterLinearizationSymbol_ae
    {ℓ : ℝ} (hℓ : trineHeightGluingParameterBackground L R ℓ ∈
      boundedCompositionDomain I.whole_data.domain) :
    ∀ᵐ z ∂μ, ∀ j : Jet, I.parameterLinearizationSymbol L R ψ B ℓ z j =
      j.2.1 + G (background ℓ z,0) j.2.2 +
        fderiv ℝ (fun x : Fibre ↦ F (background ℓ z,x)) 0 j.1 := by
  let C := spatialJetCoefficient G (fiberHadamardFactor F)
  let c : Point →ᵇ (Jet →L[ℝ] Fibre) := boundedOpenComposition C Domain
    (I.parameterLinearizationCoefficient_smooth L R ψ B).continuousOn
    (spatialGluingParameterPair (trineHeightGluingParameterBackground L R ℓ) 0)
  have hr : 0 < 2 * I.whole_data.radius := mul_pos (by norm_num) I.whole_data.radius_pos
  have hread (z : Point) : c z = C (trineHeightGluingParameterBackground L R ℓ z,0) := by
    have hmem : spatialGluingParameterPair (trineHeightGluingParameterBackground L R ℓ)
        (0 : Point →ᵇ Fibre) ∈ boundedCompositionDomain Domain :=
      spatialGluingParameterPair_mem_domain hℓ
        (mem_ball_self hr : (0 : Point →ᵇ Fibre) ∈ ball 0 (2 * I.whole_data.radius))
    dsimp only [c]
    rw [boundedOpenComposition_apply C Domain
      (I.parameterLinearizationCoefficient_smooth L R ψ B).continuousOn hmem]
    rfl
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ) c,Floer.openStrip_ae]
    with z hz hzS j
  change (BoundedContinuousFunction.toLpTop μ ℝ c) z j = _
  rw [hz,hread z,trineHeightGluingParameterBackground_eq_on L R ℓ (Ioo_subset_Icc_self hzS)]
  exact congrArg (fun A : Fibre →L[ℝ] Fibre ↦ j.2.1 + G (background ℓ z,0) j.2.2 + A j.1)
    (fiberHadamardFactor_zero F (background ℓ z))

/-- Every original physical tube packet has exactly the canonical symbol. -/
theorem TrineHeightGluingInverseFamily.parameterLinearizationSymbol_eq_packet
    {ℓ : ℝ} (C : Packet ℓ) :
    I.parameterLinearizationSymbol L R ψ B ℓ = C.coefficient := by
  have hDomain : trineHeightGluingParameterBackground L R ℓ ∈
      boundedCompositionDomain I.whole_data.domain := by
    unfold trineHeightGluingParameterBackground
    exact (trineSpatialGluingParameterWholeBackground_closure_range
      L.representative R.representative L.transport R.transport
      L.component.background R.component.background ℓ).trans C.background_mem
  apply Lp.ext
  filter_upwards [I.parameterLinearizationSymbol_ae L R ψ B hDomain,C.coefficient_ae] with z hI hC
  apply ContinuousLinearMap.ext
  intro j
  exact (hI j).trans (hC j).symm

/-- The retained center derivative is the original jet operator with the
canonical symbol, on the same weighted spliced trace domain. -/
theorem TrineHeightGluingInverseFamily.parameterLinearization_eq_packet
    {ℓ : ℝ} (C : Packet ℓ) :
    stripJetOperator δ (Planes ℓ) 4 (I.parameterLinearizationSymbol L R ψ B ℓ) =
      C.tube.spatialLinearization (background ℓ) I.whole_data.domain
        I.whole_data.domain_isOpen G F C.principal_smooth C.residual_smooth := by
  rw [I.parameterLinearizationSymbol_eq_packet L R ψ B C,
    C.tube.spatialLinearization_eq_centreJetOperator]
  rfl

/-- Native tail decay and the smooth finite equation give norm continuity
of the actual whole-strip center symbol on a produced long-neck ray. -/
theorem TrineHeightGluingInverseFamily.exists_continuous_parameterLinearizationSymbol_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, ContinuousOn (I.parameterLinearizationSymbol L R ψ B) (Ici ℓ₀) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (I.eventually_parameterBackground_domain L R ψ B)
  have hb := continuous_trineHeightGluingParameterBackground L R ε hε hπ hH hRound
  have hC := continuousOn_spatialGluingParameterReadout
    (spatialJetCoefficient G (fiberHadamardFactor F)) I.whole_data.domain_isOpen
    (I.parameterLinearizationCoefficient_smooth L R ψ B)
    (trineHeightGluingParameterBackground L R) hb (Ici a) (fun ℓ hℓ ↦ (ha ℓ hℓ).2)
  have hr : 0 < 2 * I.whole_data.radius := mul_pos (by norm_num) I.whole_data.radius_pos
  have hc := hC.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun ℓ (hℓ : ℓ ∈ Ici a) ↦ ⟨hℓ,mem_ball_self hr⟩)
  exact ⟨a,(BoundedContinuousFunction.toLpTop μ ℝ).continuous.comp_continuousOn hc⟩

end JainFirst.Pairwise.TrineAmbient
