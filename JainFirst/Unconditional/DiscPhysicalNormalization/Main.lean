module

public import JainFirst.Unconditional.DiscPhysicalNormalization.NormalizedSlices

/-!
# Original disc physical position and scale normalizations

This is the original-carrier application for
`face-pregluing--disc-physical-normalization`.

The family is chosen explicitly by `trinePhysicalNormalization`,
`trineNormalization`, and `trineNormalizationKernel`. It retains the
original datum, marked representatives, physical rotations, tube,
full radius, boundary planes, weight, norms, and full ends of W.

The theorem quantifies over the complete original carrier and any fixed
assignment of attaching nodes. It proves exact physical pullback on every
original regional state, closedness of the same selected kernels, and
operator-norm continuity of the rows and local kernel projections in the
original source identifications at every positive base scale.

The later slice inverse-growth estimate and the normalization of approaching
strips remain separate statements. Neither is assumed here.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace
open JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)

/-- The complete original-carrier physical normalization construction.
It applies simultaneously to every original face after any finite node
assignment, and at every strictly positive scale. The rows are in fact
onto, a stronger property than the action requires. -/
theorem original_disc_physical_normalizations
    (nodes : RetainedOriginalTrineDiscCarrier F aL → ℝ) :
    (∀ (c : RetainedOriginalTrineDiscCarrier F aL) (a : Pos),
      Surjective (trineNormalization W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a) ∧
      IsClosed (↑(trineNormalizationKernel W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a) :
        Set (FaceConformalW1p c.2.1 (nodes c) a.val δ
          (W.trineMeasured c.1 c.2.1 c.2.2 (nodes c) a.val a.property).native.chart.planes))) ∧
    (∀ (c : RetainedOriginalTrineDiscCarrier F aL) (a₀ : Pos),
      Continuous (trineTransportedNormalization W hεL hπ c.1 c.2.1 c.2.2 (nodes c) hδ a₀) ∧
      TrineNormalizationKernelsContinuous W hεL hπ c.1 c.2.1 c.2.2 (nodes c) hδ a₀) ∧
    (∀ (c : RetainedOriginalTrineDiscCarrier F aL) (a : Pos)
      (u : FaceConformalW1p c.2.1 (nodes c) a.val δ
        (W.trineMeasured c.1 c.2.1 c.2.2 (nodes c) a.val a.property).native.chart.planes)
      (hu : u ∈ (W.trineMeasured c.1 c.2.1 c.2.2 (nodes c) a.val a.property).region),
      trinePhysicalNormalization W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a
        ⟨(W.trineMeasured c.1 c.2.1 c.2.2 (nodes c) a.val a.property).map u,
          measuredMap_mem_physicalDomain
            (W.trineMeasured c.1 c.2.1 c.2.2 (nodes c) a.val a.property) u hu⟩ =
      trineNormalization W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a u) := by
  refine ⟨fun c a ↦ ⟨?_, ?_⟩, (fun c a₀ ↦ ⟨?_, ?_⟩), ?_⟩
  · exact trineNormalization_surjective W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a
  · exact trineNormalizationKernel_closed W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a
  · exact continuous_trineTransportedNormalization W hεL hπ c.1 c.2.1 c.2.2 (nodes c) hδ a₀
  · exact trineNormalization_kernels_continuous W hεL hπ c.1 c.2.1 c.2.2 (nodes c) hδ a₀
  · intro c a u hu
    exact trinePhysicalNormalization_pullback W hεL hπ c.1 c.2.1 c.2.2 (nodes c) a u hu

end JainFirst.Unconditional.DiscPhysicalNormalization
