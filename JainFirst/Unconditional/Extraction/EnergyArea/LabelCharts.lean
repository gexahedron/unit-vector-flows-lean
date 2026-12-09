module

public import JainFirst.NativeInterface.V2.Data
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Manifold structure on the actual support of a brane presentation

A `BraneData` presents a boundary label as the image of a smooth topological embedding of a
compact manifold (`carrier`). The area evaluation of labelled polygon classes (`PolygonArea.lean`,
`EnergyArea/AreaFamily.lean`) needs the label itself, a subset of the ambient manifold, to carry
a smooth atlas for which the inclusion is smooth and pulls the symplectic form back to zero. This
file pulls the carrier atlas back along the homeomorphism `support ≃ₜ carrier`, so the label is a
genuine smooth manifold diffeomorphic to the carrier, and proves both properties from a
Lagrangian embedding of the carrier. These are the label atlases of the energy identity,
Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g (8.12).
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false

open JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (b : BraneData I M) {L : Set M} (hL : range b.embedding = L)
  (hb : Topology.IsEmbedding b.embedding)

/-- The actual support with its subspace topology is homeomorphic to the carrier. -/
def supportHomeomorph : L ≃ₜ b.carrier :=
  (hb.toHomeomorph.trans (Homeomorph.setCongr hL)).symm

omit [ChartedSpace H M] [IsManifold I ∞ M] in
theorem embedding_supportHomeomorph (p : L) : b.embedding (supportHomeomorph b hL hb p) = p.val := by
  have h := congrArg Subtype.val ((supportHomeomorph b hL hb).symm_apply_apply p)
  simpa only [supportHomeomorph, Homeomorph.symm_symm, Homeomorph.trans_apply,
    Topology.IsEmbedding.toHomeomorph_apply_coe, Homeomorph.setCongr_apply] using h

/-- The carrier atlas pulled back to the actual support. -/
@[instance_reducible] def supportCharts : ChartedSpace b.chartSpace L :=
  (supportHomeomorph b hL hb).pullbackChartedSpace

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- With the pulled-back atlas the support is a smooth manifold. -/
theorem support_isManifold [IsManifold b.model ∞ b.carrier] :
    letI := supportCharts b hL hb
    IsManifold b.model ∞ L :=
  (supportHomeomorph b hL hb).pullback_isManifold b.model ∞

/-- With the pulled-back atlas the support is diffeomorphic to the carrier. -/
def supportDiffeomorph [IsManifold b.model ∞ b.carrier] :
    letI := supportCharts b hL hb
    L ≃ₘ⟮b.model, b.model⟯ b.carrier :=
  (supportHomeomorph b hL hb).pullbackDiffeomorph b.model ∞

omit [ChartedSpace H M] [IsManifold I ∞ M] in
theorem supportDiffeomorph_val [IsManifold b.model ∞ b.carrier] :
    letI := supportCharts b hL hb
    b.embedding ∘ supportDiffeomorph b hL hb = (Subtype.val : L → M) := by
  funext p
  simp only [supportDiffeomorph, Homeomorph.coe_pullbackDiffeomorph, Function.comp_apply]
  exact embedding_supportHomeomorph b hL hb p

omit [IsManifold I ∞ M] in
/-- The inclusion of the support is smooth for the pulled-back atlas. -/
theorem contMDiff_support_val [IsManifold b.model ∞ b.carrier]
    (hsm : ContMDiff b.model I ∞ b.embedding) :
    letI := supportCharts b hL hb
    ContMDiff b.model I ∞ (Subtype.val : L → M) := by
  let := supportCharts b hL hb
  have := support_isManifold b hL hb
  rw [← supportDiffeomorph_val b hL hb]
  exact hsm.comp (supportDiffeomorph b hL hb).contMDiff

/-- If the presentation pulls a two-form back to zero, so does the inclusion of the support. -/
theorem mpullback_support_val_eq_zero [IsManifold b.model ∞ b.carrier]
    (hsm : ContMDiff b.model I ∞ b.embedding) (σ : SmoothForm I M ℝ 2)
    (hσ : mpullback b.model I b.embedding σ.val = 0) :
    letI := supportCharts b hL hb
    mpullback b.model I (Subtype.val : L → M) σ.val = 0 := by
  let := supportCharts b hL hb
  have := support_isManifold b hL hb
  rw [← supportDiffeomorph_val b hL hb,
    mpullback_comp ((supportDiffeomorph b hL hb).contMDiff.mdifferentiable (by simp))
      (hsm.mdifferentiable (by simp)), hσ, mpullback_zero]

omit [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A compact support is sigma-compact. -/
theorem support_sigmaCompact (hc : IsCompact L) : SigmaCompactSpace L := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc
  infer_instance

end JainFirst.Unconditional.Extraction.EnergyArea
