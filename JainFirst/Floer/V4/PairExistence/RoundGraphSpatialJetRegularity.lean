module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2TraceBound

/-!
# Smoothness of the actual graph-strip feature background
-/

public noncomputable section

open Manifold Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

/-- Both actual within-derivative slots are smooth on the closed strip. -/
theorem contDiffOn_roundGraphSpatialJetAt :
    ContDiffOn ℝ ∞ (roundGraphSpatialJetAt G φ u T) closedStrip := by
  let f := roundGraphSpatialFeatureMap G φ u T
  have hf := contDiffOn_roundGraphSpatialFeatureMap G φ u T
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ f closedStrip) closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1 hf).2
  exact hf.prodMk ((hD.clm_apply (contDiffOn_const (c := (1, 0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0, 1)))))

/-- The actual bounded background inherits smoothness from its exact
closed-strip readout by the genuine feature jet. -/
theorem contDiffOn_roundGraphSpatialJetBackground
    (b : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ u T w) :
    ContDiffOn ℝ ∞ b closedStrip :=
  (contDiffOn_roundGraphSpatialJetAt G φ u T).congr hJet

/-- The same background is smooth on the open strip used for the weak
interior equation. -/
theorem contDiffOn_roundGraphSpatialJetBackground_open
    (b : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ u T w) :
    ContDiffOn ℝ ∞ b openStrip :=
  (contDiffOn_roundGraphSpatialJetBackground G φ u T b hJet).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)

end JainFirst.Floer.V4
