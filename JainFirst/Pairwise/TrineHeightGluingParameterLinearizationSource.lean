module

public import JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSymbol
public import JainFirst.Pairwise.TrineHeightGluingSplicedSource
import all JainFirst.Native.StripAnalysis.JetOperatorCore

/-!
# Norm-continuous original center derivatives on a fixed weighted source

The actual center derivative is transported by the retained full spliced
source equivalence. Its ambient factorization uses the original raw jets,
the original L-infinity symbol and the same weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Jet" => Fibre × Fibre × Fibre
local notation "Symbol" => Lp (Jet →L[ℝ] Fibre) ∞ μ
local notation "Y" => StripLp (E := Fibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B
local notation "symbol" => I.parameterLinearizationSymbol L R ψ B
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background
local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius ℓ

namespace TrineHeightGluingSplicedSourceData

variable (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)

/-- The original center operator on its actual moving source, pulled
back by the retained exact source equivalence to the base source. -/
def parameterLinearization (a : Ici S.neck) (b : (S.gauges a).neighborhood) :
    StripW1p δ (Planes a) 4 →L[ℝ] Y :=
  (stripJetOperator δ (Planes b.val) 4 (symbol b.val)).comp
    (S.sourceEquiv hδ a b).toContinuousLinearMap

/-- The fixed ambient factorization retains all three original raw slots. -/
theorem parameterLinearization_ambient (a : Ici S.neck) (b : (S.gauges a).neighborhood) :
    S.parameterLinearization hδ a b =
      (Lp.operatorMultiplication 4 (symbol b.val)).comp
        (((S.gauges a).forwardAmbient 4 b).comp (StripW1p δ (Planes a) 4).subtypeL) := by
  simp only [parameterLinearization,stripJetOperator,ContinuousLinearMap.comp_assoc]
  rw [S.sourceEquiv_readback hδ a b]

/-- The family is literally the center derivative of every original
physical tube packet, transported through the same actual source gauge. -/
theorem parameterLinearization_eq_packet
    (a : Ici S.neck) (b : (S.gauges a).neighborhood) (C : Packet (b.val : ℝ)) :
    S.parameterLinearization hδ a b =
      (C.tube.spatialLinearization (background b.val) I.whole_data.domain
        I.whole_data.domain_isOpen G F C.principal_smooth C.residual_smooth).comp
          (S.sourceEquiv hδ a b).toContinuousLinearMap := by
  rw [parameterLinearization,I.parameterLinearization_eq_packet L R ψ B C]

/-- The selected source identification is the identity at its base neck,
so the transported derivative retains the original base operator exactly. -/
theorem parameterLinearization_base (a : Ici S.neck) :
    S.parameterLinearization hδ a ⟨a,(S.gauges a).base_mem⟩ =
      stripJetOperator δ (Planes a) 4 (symbol a) := by
  change (stripJetOperator δ (Planes a) 4 (symbol a)).comp
    (((S.gauges a).gauge ⟨a,(S.gauges a).base_mem⟩).sourceEquiv δ hδ 4).toContinuousLinearMap = _
  rw [(S.gauges a).sourceEquiv_base δ hδ 4]
  exact ContinuousLinearMap.comp_id _

/-- Continuity of the actual symbol combines with the already constructed
source-gauge reader to give continuity in the operator norm. -/
theorem continuousOn_parameterLinearization_of_symbol
    {ℓ₀ : ℝ} (hSymbol : ContinuousOn symbol (Ici ℓ₀)) (a : Ici S.neck) :
    ContinuousOn (S.parameterLinearization hδ a)
      {b : (S.gauges a).neighborhood | ℓ₀ ≤ (b.val : ℝ)} := by
  have hReal : Continuous (fun b : (S.gauges a).neighborhood ↦ (b.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hC : ContinuousOn (fun b : (S.gauges a).neighborhood ↦ symbol (b.val : ℝ))
      {b : (S.gauges a).neighborhood | ℓ₀ ≤ (b.val : ℝ)} :=
    hSymbol.comp hReal.continuousOn (fun b hb ↦ hb)
  have hOp := (Lp.operatorMultiplication (𝕜 := ℝ) («μ» := μ)
    (E := Jet) («F» := Fibre) (4 : ℝ≥0∞)).continuous.comp_continuousOn hC
  have hRaw := (S.continuous_ambient a).1.clm_comp
    (continuous_const (y := (StripW1p δ (Planes a) 4).subtypeL))
  exact (hOp.clm_comp hRaw.continuousOn).congr
    (fun b _ ↦ S.parameterLinearization_ambient hδ a b)

/-- The native height and end hypotheses produce one ray on which the
actual transported center derivatives vary continuously in operator norm.
No continuity of the desired derivative family is supplied as a premise. -/
theorem exists_continuous_parameterLinearization_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, ∀ a : Ici S.neck,
      ContinuousOn (S.parameterLinearization hδ a)
        {b : (S.gauges a).neighborhood | ℓ₀ ≤ (b.val : ℝ)} ∧
      (ℓ₀ < (a : ℝ) → ContinuousAt (S.parameterLinearization hδ a)
        ⟨a,(S.gauges a).base_mem⟩) := by
  obtain ⟨ℓ₀,hSymbol⟩ := I.exists_continuous_parameterLinearizationSymbol_ray L R ψ B
    ε hε hπ hH hRound
  refine ⟨ℓ₀,fun a ↦ ⟨S.continuousOn_parameterLinearization_of_symbol hδ hSymbol a,?_⟩⟩
  intro ha
  have hReal : Continuous (fun b : (S.gauges a).neighborhood ↦ (b.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (S.continuousOn_parameterLinearization_of_symbol hδ hSymbol a).continuousAt
    (hReal.continuousAt.preimage_mem_nhds (Ici_mem_nhds ha))

end TrineHeightGluingSplicedSourceData
end JainFirst.Pairwise.TrineAmbient
