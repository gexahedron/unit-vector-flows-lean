module

public import JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSource
public import JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationInverse
import all JainFirst.Pairwise.TrineHeightGluingInverse

/-!
# Local continuous right inverses of the original transported derivatives

One inverse supplied by the retained family is kept exactly at the base
neck. Nearby inverses are constructed by correcting its target error.
These are new local choices for the same actual operators; they are not
identified with unrelated choices of inverses at neighboring necks.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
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

/-- The locally corrected inverse, read in the fixed original base source. -/
def parameterRightInverse (a : Ici S.neck)
    (Q : Y →L[ℝ] StripW1p δ (Planes a) 4) (b : (S.gauges a).neighborhood) :
    Y →L[ℝ] StripW1p δ (Planes a) 4 :=
  spatialGluingParameterLinearizationRightInverse (S.parameterLinearization hδ a) Q b

/-- A right inverse of the transported derivative gives a right inverse
of every actual packet derivative on its own original moving source. -/
theorem parameterRightInverse_packet
    (a : Ici S.neck) (Q : Y →L[ℝ] StripW1p δ (Planes a) 4)
    (b : (S.gauges a).neighborhood) (C : Packet (b.val : ℝ))
    (hQ : (S.parameterLinearization hδ a b).comp (S.parameterRightInverse hδ a Q b) =
      ContinuousLinearMap.id ℝ Y) :
    (C.tube.spatialLinearization (background b.val) I.whole_data.domain
      I.whole_data.domain_isOpen G F C.principal_smooth C.residual_smooth).comp
        ((S.sourceEquiv hδ a b).toContinuousLinearMap.comp (S.parameterRightInverse hδ a Q b)) =
          ContinuousLinearMap.id ℝ Y := by
  rw [← ContinuousLinearMap.comp_assoc,← S.parameterLinearization_eq_packet hδ a b C]
  exact hQ

/-- A continuous inverse family in the fixed source has a continuous
ambient reader after the actual source transport. -/
theorem continuousOn_parameterRightInverse_ambient
    (a : Ici S.neck) (Q : Y →L[ℝ] StripW1p δ (Planes a) 4)
    {U : Set (S.gauges a).neighborhood}
    (hQ : ContinuousOn (S.parameterRightInverse hδ a Q) U) :
    ContinuousOn (fun b : (S.gauges a).neighborhood ↦
      (StripW1p δ (Planes b.val) 4).subtypeL.comp
        ((S.sourceEquiv hδ a b).toContinuousLinearMap.comp
          (S.parameterRightInverse hδ a Q b))) U := by
  have hReader : Continuous (fun b : (S.gauges a).neighborhood ↦
      (StripW1p δ (Planes b.val) 4).subtypeL.comp (S.sourceEquiv hδ a b).toContinuousLinearMap) :=
    (S.gauges a).continuous_sourceEquiv_reader δ hδ 4
  exact (hReader.continuousOn.clm_comp hQ).congr
    (fun b _ ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm)

/-- Construction on a fixed original source, separated from its ambient readback. -/
private theorem exists_continuous_parameterRightInverse_core
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, ∀ a : Ici S.neck, ℓ₀ < (a : ℝ) →
      ∃ Q : Y →L[ℝ] StripW1p δ (Planes a) 4,
        ‖Q‖ ≤ I.inverse_bound ∧
        (stripJetOperator δ (Planes a) 4 (symbol a)).comp Q = ContinuousLinearMap.id ℝ Y ∧
        ∃ U : Set (S.gauges a).neighborhood, IsOpen U ∧
          (⟨a,(S.gauges a).base_mem⟩ : (S.gauges a).neighborhood) ∈ U ∧
          ContinuousOn (S.parameterRightInverse hδ a Q) U ∧
          S.parameterRightInverse hδ a Q ⟨a,(S.gauges a).base_mem⟩ = Q ∧
          ∀ b ∈ U, Nonempty (Packet (b.val : ℝ)) ∧
            (S.parameterLinearization hδ a b).comp (S.parameterRightInverse hδ a Q b) =
            ContinuousLinearMap.id ℝ Y := by
  obtain ⟨c,hc⟩ := S.exists_continuous_parameterLinearization_ray hδ ε hε hπ hH hRound
  obtain ⟨d,hd⟩ := eventually_atTop.1 I.eventual_inverse
  refine ⟨max c d,?_⟩
  intro a ha
  have had : d ≤ (a : ℝ) := (le_max_right c d).trans ha.le
  obtain ⟨C⟩ := (hd a had).1
  obtain ⟨Q,hQ,hBound⟩ := (hd a had).2 C
  have hCanonical : (stripJetOperator δ (Planes a) 4 (symbol a)).comp Q =
      ContinuousLinearMap.id ℝ Y := by
    rw [I.parameterLinearization_eq_packet L R ψ B C]
    exact hQ
  have hBase : (S.parameterLinearization hδ a ⟨a,(S.gauges a).base_mem⟩).comp Q =
      ContinuousLinearMap.id ℝ Y := by
    rw [S.parameterLinearization_base hδ a]
    exact hCanonical
  let O : Set (S.gauges a).neighborhood := {b | max c d < (b.val : ℝ)}
  have hReal : Continuous (fun b : (S.gauges a).neighborhood ↦ (b.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hO : IsOpen O := isOpen_Ioi.preimage hReal
  have hOp : ContinuousOn (S.parameterLinearization hδ a) O :=
    ((hc a).1).mono (by
      intro b hb
      change max c d < (b.val : ℝ) at hb
      change c ≤ (b.val : ℝ)
      exact (le_max_left c d).trans hb.le)
  obtain ⟨U,hU,haU,hUO,hContinuous,hExact,hRight⟩ :=
    exists_spatialGluingParameterLinearizationRightInverse (S.parameterLinearization hδ a)
      hO hOp ha Q hBase
  refine ⟨Q,hBound,hCanonical,U,hU,haU,hContinuous,hExact,?_⟩
  intro b hb
  have hbO : max c d < (b.val : ℝ) := hUO hb
  have hbLong : d ≤ (b.val : ℝ) := (le_max_right c d).trans hbO.le
  exact ⟨(hd b.val hbLong).1,hRight b hb⟩


/-- A produced ray supports local continuous right-inverse choices for
the actual derivatives. The original chosen inverse and its original
bound are retained at the base neck, and every moving-source inverse has
an exact physical packet identity and a norm-continuous ambient reader. -/
theorem exists_continuous_parameterRightInverse_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, ∀ a : Ici S.neck, ℓ₀ < (a : ℝ) →
      ∃ Q : Y →L[ℝ] StripW1p δ (Planes a) 4,
        ‖Q‖ ≤ I.inverse_bound ∧
        (stripJetOperator δ (Planes a) 4 (symbol a)).comp Q = ContinuousLinearMap.id ℝ Y ∧
        ∃ U : Set (S.gauges a).neighborhood, IsOpen U ∧
          (⟨a,(S.gauges a).base_mem⟩ : (S.gauges a).neighborhood) ∈ U ∧
          ContinuousOn (S.parameterRightInverse hδ a Q) U ∧
          S.parameterRightInverse hδ a Q ⟨a,(S.gauges a).base_mem⟩ = Q ∧
          ContinuousOn (fun b : (S.gauges a).neighborhood ↦
            (StripW1p δ (Planes b.val) 4).subtypeL.comp
              ((S.sourceEquiv hδ a b).toContinuousLinearMap.comp
                (S.parameterRightInverse hδ a Q b))) U ∧
          ∀ b ∈ U, Nonempty (Packet (b.val : ℝ)) ∧
            (S.parameterLinearization hδ a b).comp (S.parameterRightInverse hδ a Q b) =
            ContinuousLinearMap.id ℝ Y ∧
            ∀ C : Packet (b.val : ℝ),
              (C.tube.spatialLinearization (background b.val) I.whole_data.domain
                I.whole_data.domain_isOpen G F C.principal_smooth C.residual_smooth).comp
                  ((S.sourceEquiv hδ a b).toContinuousLinearMap.comp
                    (S.parameterRightInverse hδ a Q b)) = ContinuousLinearMap.id ℝ Y  := by
  obtain ⟨ℓ₀,hℓ₀⟩ := S.exists_continuous_parameterRightInverse_core hδ ε hε hπ hH hRound
  refine ⟨ℓ₀,?_⟩
  intro a ha
  obtain ⟨Q,hBound,hBase,U,hU,haU,hContinuous,hExact,hRight⟩ := hℓ₀ a ha
  refine ⟨Q,hBound,hBase,U,hU,haU,hContinuous,hExact,
    S.continuousOn_parameterRightInverse_ambient hδ a Q hContinuous,?_⟩
  intro b hb
  exact ⟨(hRight b hb).1,(hRight b hb).2,
    fun C ↦ S.parameterRightInverse_packet hδ a Q b C (hRight b hb).2⟩

end TrineHeightGluingSplicedSourceData
end JainFirst.Pairwise.TrineAmbient
