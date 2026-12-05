module

public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame

/-!
# Package SA, step 1: the certified sphere-product frame with the common form (agent `isa`)

Plan: `research/agents/cyl_end_data/image_end/survey/PLAN.md` §3 ("Weighted Fredholm charts": frames by
`exists_cobordismFixedBoundary_certifiedSphereProductFrame`, its frame being the private
`fixedBoundary_certFrameSphereProduct`, with the symplectic constancy `StripProductTransport.tangentFromModel_eval₂`).

`exists_sphereProductFrame_commonForm`: a smooth compactified strip of the sphere product with constant end faces and
end readout jets at the rate `r` has one ambient frame (the very certified product-rotation frame of
`exists_cobordismFixedBoundary_certifiedSphereProductFrame`) whose matrix has the quantitative profile at the rate
`r` on both ends **and** which carries the sphere-product form at every strip point to the form at the midpoint (the
`_hCommon` input of `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`). The proof is the proof of
`exists_cobordismFixedBoundary_certifiedSphereProductFrame` (copied, the end readout jets read through
`CobordismFixedBoundaryEndReadoutJets.firstJet` as in `exists_cobordismFixedBoundary_certifiedAmbientFrame`) plus the
rotation invariance of the form.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint
local notation "R³" => (Fin 3 → ℝ)
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

variable {D : Type} [Fintype D]

/-- **The certified sphere-product frame with the common form.** For a smooth compactified strip `u` of the sphere
product with constant end faces `a` and end readout jets at the rate `r > 0`, the certified product-rotation frame
has the matrix profile at the rate `r` on both ends and carries the form at every point to the form at the
midpoint. -/
theorem exists_sphereProductFrame_commonForm (u : C(Square, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) S)
    (a : Bool → D → UnitSphere) (ha : ∀ positive t, u (side positive, t) = a positive)
    {r : ℝ} (hr : 0 < r)
    (hJets : ∀ positive : Bool, CobordismFixedBoundaryEndReadoutJets (sphereProductModel D) (stripMap u)
      (a positive) (!positive) r) :
    ∃ F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u,
      (∀ (q : Square) (v w : D → EuclideanSpace ℝ (Fin 2)),
        (sphereProductForm D).eval₂ (u q) (F.frame q v) (F.frame q w) =
          (sphereProductForm D).eval₂ (u (mid, mid)) v w) ∧
      ∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
  have hj (d : D) : ContMDiff (sphereProductModel D) 𝓘(ℝ, R³) ∞ (fun x : D → UnitSphere ↦ raw (x d)) :=
    contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))
  have hRaw (positive : Bool) (d : D) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap u z d)) S (s, t) ∧
        ‖raw (stripMap u (s, t) d) - raw (a positive d)‖ +
        ‖fderivWithin ℝ (fun z ↦ raw (stripMap u z d)) S (s, t)‖ ≤ C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet (fun x : D → UnitSphere ↦ raw (x d)) (hj d) hu
    cases positive <;> exact H
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified u hu
  let F := fixedBoundary_certFrameSphereProduct u T
  refine ⟨F, fun q v w ↦ ?_, fun positive ↦ ?_⟩
  · change (sphereProductForm D).eval₂ (u q) (T.tangentFromModel q v) (T.tangentFromModel q w) = _
    rw [StripProductTransport.tangentFromModel_eval₂ u T, StripProductTransport.modelSymplecticForm,
      SymplecticForm.transport_apply, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    rfl
  · have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
    have hn : ∀ᶠ s in tail positive, 0 ≤ Real.exp (-r * |s|) :=
      Eventually.of_forall (fun _ ↦ Real.exp_nonneg _)
    have h : CobordismFixedBoundaryMatrixProfile T.matrixMap positive (fun s ↦ Real.exp (-r * |s|)) :=
      T.exists_certified_end_C1 hCert positive (ha positive) hρ hn (hRaw positive)
    exact h.comp T.matrixMap_smooth _ (contDiff_fixedBoundary_readProductRotation _) hρ

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
