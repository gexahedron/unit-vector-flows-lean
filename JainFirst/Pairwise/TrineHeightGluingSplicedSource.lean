module

public import JainFirst.Pairwise.TrineHeightGluingSplicedProfiles
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators

/-!
# Continuous identifications of the full weighted splice sources

The original retained nonlinear gluing family supplies local source
gauges on one ray of neck lengths. Their forward and inverse first jets
are continuous in the supremum norm, and their induced operators are
continuous on the common raw-jet completion. Each operator restricts to
an equivalence of the literal spliced trace domains at the original weight.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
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
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- Source identifications for the exact retained splice family, with
continuous choices and inverse first jets at every base neck. -/
structure TrineHeightGluingSplicedSourceData where
  neck : ℝ
  neck_lower : 6 ≤ neck
  gauges : ∀ a : Ici neck,
    ContinuousWeightedSourceGaugeFamily (fun b : Ici neck ↦ Planes b) a

/-- No projector, source identification or parameter-continuity premise
is supplied: all are constructed from the original native data. -/
theorem TrineHeightGluingInverseFamily.exists_splicedSourceData
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    Nonempty (TrineHeightGluingSplicedSourceData I) := by
  obtain ⟨ℓ₀,hℓ₀,p,dp,hp,hdp,hs,hder,hIdem,hPlane⟩ :=
    I.exists_splicedProjectionProfiles ε hε hπ hH hRound
  exact ⟨{
    neck := ℓ₀
    neck_lower := hℓ₀
    gauges := fun a ↦ projectionContinuousWeightedSourceGaugeFamily
      (fun b : Ici ℓ₀ ↦ Planes b) p dp hp hdp hs hder hIdem hPlane a }⟩

variable {I}

/-- The literal original weighted source equivalence, including both
nonlinear-splice trace planes and the unchanged positive exponent. -/
@[expose] def TrineHeightGluingSplicedSourceData.sourceEquiv
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    (a : Ici S.neck) (b : (S.gauges a).neighborhood) :
    StripW1p δ (Planes a) 4 ≃L[ℝ] StripW1p δ (Planes b.val) 4 :=
  ((S.gauges a).gauge b).sourceEquiv δ hδ 4

/-- The common ambient operator is the exact readout of the original
weighted source equivalence on all three completed jet slots. -/
theorem TrineHeightGluingSplicedSourceData.sourceEquiv_readback
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    (a : Ici S.neck) (b : (S.gauges a).neighborhood) :
    (StripW1p δ (Planes b.val) 4).subtypeL.comp (S.sourceEquiv hδ a b).toContinuousLinearMap =
      ((S.gauges a).forwardAmbient 4 b).comp (StripW1p δ (Planes a) 4).subtypeL :=
  (S.gauges a).sourceEquiv_forwardAmbient b δ hδ 4

/-- Both forward and inverse raw-jet operators depend continuously on
the neck parameter in operator norm. -/
theorem TrineHeightGluingSplicedSourceData.continuous_ambient
    (S : TrineHeightGluingSplicedSourceData I) (a : Ici S.neck) :
    Continuous ((S.gauges a).forwardAmbient 4) ∧
      Continuous ((S.gauges a).inverseAmbient 4) :=
  (S.gauges a).continuous_ambient 4

end JainFirst.Pairwise.TrineAmbient
