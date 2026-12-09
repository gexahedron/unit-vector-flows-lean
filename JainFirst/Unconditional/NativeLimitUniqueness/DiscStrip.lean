module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscStripExclusion
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscArea

/-!
# Excluding a strip profile from an original disc reading

The compact mass of the nonstationary strip and the exhausting mass of the
disc are both integrals of the same original Hamiltonian density. The limit
strip may have any full chord ends over the same branes. This covers both an
interior limit and either nonstationary component of a broken limit.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness NativeDiscFacePreglue DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x i o : HamiltonianChord A L₀ L₁}
  {w : ℕ → {u : Strip A x x // u.Nonstationary}}

/-- One nonstationary strip profile excludes a native disc reading of the
same source sequence, at either boundary and at arbitrary original nodes. -/
theorem not_strip_reading_and_discReading
    (hMass : CompactMassReadback A L₀ L₁)
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (v : Strip A i o) (shift : ℕ → ℝ) (hv : v.Nonstationary)
    (hread : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).val.map (z + (shift n,0)))
        (stripMap v.map) atTop K)
    {upper : Bool} {disc : ℂ → M} {area : ℝ}
    (R : StripDiscReading I x upper disc area w)
    (hd : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ disc boundaryHalfPlane)
    (hI : IntegrableOn (boundaryAreaDensity form disc boundaryHalfPlane) boundaryHalfPlane)
    (harea : (∫ z in boundaryHalfPlane,
      boundaryAreaDensity form disc boundaryHalfPlane z) = area) : False := by
  exact not_strip_reading_and_disc_exhaustion hMass (fun n ↦ (w n).val) v shift hv hread
    upper R.node R.scale R.scale_tendsto
    (discReading_exteriorMass_small hω he he' R hd hI harea)

/-- The marked-disc version discharges the area and smoothness clauses on
the actual disc attached to the original native face. -/
theorem not_strip_reading_and_originalMarkedDiscReading
    (hMass : CompactMassReadback A L₀ L₁)
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (v : Strip A i o) (shift : ℕ → ℝ) (hv : v.Nonstationary)
    (hread : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).val.map (z + (shift n,0)))
        (stripMap v.map) atTop K)
    {upper : Bool} (d : AttachedDisc x upper)
    (R : StripDiscReading I x upper
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) (d.disc.area form) w) : False := by
  exact not_strip_reading_and_disc_exhaustion hMass (fun n ↦ (w n).val) v shift hv hread
    upper R.node R.scale R.scale_tendsto
    (originalMarkedDiscReading_exteriorMass_small hω he he' d R)

end JainFirst.Unconditional.NativeLimitUniqueness
