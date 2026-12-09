module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscArea
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompareCore

/-!
# Two readings of the same original strip sequence

Each reading supplies its own original node, shrinking scale, physical
jets, and total energy.  Compact-core capture and total-area exhaustion
force the two cores to overlap.  The resulting relative-position bound
then gives a positive affine change between the actual disc limits.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness NativeDiscFacePreglue
  DiscNativeConvergence DiscCollarPreglueCloseness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "HP" => boundaryHalfPlane

/-- The lightweight comparison uses the identical native source. -/
theorem comparisonHalfPlane_eq : comparisonHalfPlane = boundaryHalfPlane := rfl

/-- The lightweight comparison uses the identical native physical chart. -/
theorem comparisonBoundaryAffine_eq (upper : Bool) (a ε : ℝ) (z : ℂ) :
    comparisonBoundaryAffine upper a ε z = boundaryAffine upper a ε z := rfl

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper lower : Bool}
  {v₁ v₂ : ℂ → M} {area₁ area₂ : ℝ}
  {w : ℕ → {u : Strip A x x // u.Nonstationary}}

/-- Two native disc readings of the same original sequence have the same
boundary side and differ by a positive affine half-plane coordinate.
Only the first area needs a positivity premise: the original common
energy sequence identifies the second area with it. -/
theorem discReadings_positive_affine
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (R₁ : StripDiscReading I x upper v₁ area₁ w)
    (R₂ : StripDiscReading I x lower v₂ area₂ w)
    (hv₁ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v₁ HP)
    (hv₂ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v₂ HP)
    (hI₁ : IntegrableOn (boundaryAreaDensity form v₁ HP) HP)
    (hI₂ : IntegrableOn (boundaryAreaDensity form v₂ HP) HP)
    (harea₁ : (∫ z in HP, boundaryAreaDensity form v₁ HP z) = area₁)
    (harea₂ : (∫ z in HP, boundaryAreaDensity form v₂ HP z) = area₂)
    (hpos : 0 < area₁) :
    upper = lower ∧ ∃ r > (0 : ℝ), ∃ d : ℝ,
      ∀ z ∈ HP, v₂ z = v₁ ((r : ℂ) * z + (d : ℂ)) := by
  have hareas : area₁ = area₂ := tendsto_nhds_unique R₁.energy R₂.energy
  have hpos₂ : 0 < area₂ := hareas ▸ hpos
  obtain ⟨R, hR, hcore⟩ := discReading_positiveCore hω he he' R₁ hv₁ hI₁ harea₁ hpos
  obtain ⟨S, hS, hout⟩ := discReading_exteriorMass_small hω he he' R₂ hv₂ hI₂ harea₂
    (area₁ / 2) (half_pos hpos)
  obtain ⟨hside, C, _, hbound⟩ := side_and_node_bound_of_captured_mass
    (fun n U ↦ ∫ z in U, (w n).val.complexDensity z)
    upper lower R₁.node R₂.node R₁.scale R₂.scale
    R₁.scale_pos R₂.scale_pos R₁.scale_tendsto R₂.scale_tendsto
    hR hS (area₁ / 2) hcore hout
  refine ⟨hside, ?_⟩
  subst lower
  have hread (n : ℕ) (a ε : ℝ) (z : ℂ) :
      (w n).val.complexMap (comparisonBoundaryAffine upper a ε z) =
        stripMap (w n).val.map (rescaledPoint upper a ε z) := by
    rw [comparisonBoundaryAffine_eq]
    change stripMap (w n).val.map
      ((boundaryAffine upper a ε z).re, (boundaryAffine upper a ε z).im) = _
    rw [boundaryAffine_real_read]
  have hval₁ : ∀ K : Set ℂ, IsCompact K → K ⊆ comparisonHalfPlane →
      TendstoUniformlyOn (fun n z ↦ (w n).val.complexMap
        (comparisonBoundaryAffine upper (R₁.node n) (R₁.scale n) z)) v₁ atTop K := by
    simpa only [hread, comparisonHalfPlane_eq] using R₁.disc_conv.1
  have hval₂ : ∀ K : Set ℂ, IsCompact K → K ⊆ comparisonHalfPlane →
      TendstoUniformlyOn (fun n z ↦ (w n).val.complexMap
        (comparisonBoundaryAffine upper (R₂.node n) (R₂.scale n) z)) v₂ atTop K := by
    simpa only [hread, comparisonHalfPlane_eq] using R₂.disc_conv.1
  exact disc_rescaled_limits_positive_affine R₁.scale_pos R₂.scale_pos hval₁ hval₂
    hv₁.continuousOn hv₂.continuousOn
    (halfPlane_nonconstant_of_positive_area harea₁ hpos)
    (halfPlane_nonconstant_of_positive_area harea₂ hpos₂) hbound

/-- For the actual marked attached discs, their native area identity
supplies the smoothness and integrability used in the comparison. -/
theorem originalMarkedDiscReadings_positive_affine
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (d₁ : AttachedDisc x upper) (d₂ : AttachedDisc x lower)
    (R₁ : StripDiscReading I x upper
      (fun z ↦ d₁.disc ((d₁.mark : ℂ) * standardCayley z)) (d₁.disc.area form) w)
    (R₂ : StripDiscReading I x lower
      (fun z ↦ d₂.disc ((d₂.mark : ℂ) * standardCayley z)) (d₂.disc.area form) w)
    (hpos : 0 < d₁.disc.area form) :
    upper = lower ∧ ∃ r > (0 : ℝ), ∃ d : ℝ, ∀ z ∈ HP,
      d₂.disc ((d₂.mark : ℂ) * standardCayley z) =
        d₁.disc ((d₁.mark : ℂ) * standardCayley ((r : ℂ) * z + (d : ℂ))) := by
  obtain ⟨hv₁, hI₁, harea₁⟩ := actualMarkedDisc_halfPlane_smooth_area (form := form) d₁
  obtain ⟨hv₂, hI₂, harea₂⟩ := actualMarkedDisc_halfPlane_smooth_area (form := form) d₂
  exact discReadings_positive_affine hω he he' R₁ R₂ hv₁ hv₂ hI₁ hI₂ harea₁ harea₂ hpos

end JainFirst.Unconditional.NativeLimitUniqueness
