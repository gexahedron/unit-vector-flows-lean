module

public import JainFirst.Unconditional.DiscAlignedPreglue.Geometry
public import JainFirst.Unconditional.DiscResidual.Faces
public import JainFirst.Unconditional.DiscRightInverse.Nodal

/-!
# Residuals of pregluings built from the retained analytic disc chart

The disc is the literal centre of the supplied `DiscFaceChart`.  It is not the independent
`Quotient.out` representative used by `fibrePreglue`.  The universal physical residual estimate
therefore applies to the same representative as the disc operator and its endpoint evaluation.

For a complete ordinary-stage face carrier, one constant is chosen before the node, insertion
scale and weight.  The weighted estimate keeps its explicit dependence on the node; no bound
uniform over all real node positions is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Pairwise OrdinaryStage DiscRightInverse DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}
  {J : SmoothAlmostComplexStructure I M}
  {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}
  {a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)}
  {brane : BraneData I M} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Full physical residual control for the preglue at the SAME analytic disc centre. -/
theorem DiscRightInverse.DiscFaceChart.exists_alignedResidualControl
    (c : DiscFaceChart brane J a q) (hω : form.IsNondegenerate)
    (hJ : A.complexStructure.freezeSmooth (sideTime upper) = J) :
    ∃ C : ℝ, ResidualControl A upper (fun node _ hε ↦ c.alignedPreglue hω node hε) C :=
  exists_residualControl hω c.attachedDisc (c.attachedDisc_frozenHolomorphic hJ)

end Generic

namespace DiscAlignedPreglue

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "J₀" => potentialProductStructure (Dart E)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- The literal chart disc, with its own holomorphicity, as input to the universal residual
theorem.  The original full chord, side and datum are unchanged. -/
def ordinaryAlignedMember {s : Finset E} (face : OrdinaryFaceCarrier P s)
    (c : DiscFaceChart (faceBrane G φ s face.2.1) J₀ face.2.2 discExponent) :
    HolomorphicAttachedDisc (P.data s) G.vertexConstraint (edgeStage s) :=
  ⟨face.1, face.2.1, c.attachedDisc, c.attachedDisc_ordinaryPhysicalHolomorphic⟩

/-- One residual constant for the complete original carrier at any stage, including the empty
stage, for any once-specified family of analytic charts. -/
theorem exists_common_ordinary_alignedResidualControl {s : Finset E}
    (chart : ∀ face : OrdinaryFaceCarrier P s,
      DiscFaceChart (faceBrane G φ s face.2.1) J₀ face.2.2 discExponent) :
    ∃ C : ℝ, ∀ face : OrdinaryFaceCarrier P s,
      ResidualControl (P.data s) face.2.1
        (fun node _ hε ↦ (chart face).alignedPreglue hω node hε) C := by
  have := finite_ordinaryFaceCarrier (P := P) s
  exact exists_common_residualControl hω (fun face ↦ ordinaryAlignedMember face (chart face))

end DiscAlignedPreglue

end JainFirst.Unconditional
