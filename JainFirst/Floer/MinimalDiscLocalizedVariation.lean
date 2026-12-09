module

public import JainFirst.Floer.MinimalDiscSourceGeometry
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Variation
public import TauCeti.Topology.FiberBundle.Separation

/-!
# Localized compatible variations along an actual simple disc

Simplicity provides immersed singleton fibres of the *closed* source. Its
compactness ensures that target-local support near one such interior point is
also localized in the source. If a disc leaves a closed frozen region, the
interior injective points outside it are nonempty. The compatible variations
below are ordinary target variations fixed on that region, not equivariant ones.

The pairing statement is for continuous adjoint representatives. It does not
assert adjoint regularity, unique continuation, or a Sard–Smale theorem for the
nonlinear disc section.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Set M} {u : Disc I L}

variable [T2Space M]

/-- The actual area measure on the open unit-disc source. -/
@[expose] def openDiscVolume : Measure (↥openDisc) :=
  Measure.comap Subtype.val (volume : Measure ℂ)

variable [IsManifold I ∞ M]

omit [T2Space M] in
private theorem Disc.continuous_interiorTangent (u : Disc I L) :
    Continuous (fun z : openDisc ↦
      (⟨u z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I⟩ : TangentBundle I M)) := by
  let lift : openDisc → TangentBundle 𝓘(ℝ, ℂ) ℂ := fun z ↦ ⟨z, Complex.I⟩
  have hlift : Continuous lift := by
    change Continuous ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm ∘
      (fun z : openDisc ↦ ((z : ℂ), Complex.I)))
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hD : closedDisc ∈ 𝓝 (z : ℂ) :=
    mem_of_superset (isOpen_ball.mem_nhds z.property) ball_subset_closedBall
  have hs := (u.smooth z (ball_subset_closedBall z.property)).contMDiffAt hD
  have ht := hs.continuousAt_tangentMap (x₀ := lift z) (by simp)
  exact ht.comp hlift.continuousAt

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
  {J : SmoothAlmostComplexStructure I M}

/-- A smooth compatible target variation supported outside a closed frozen set
detects any continuous adjoint covector which is nonzero somewhere in the free
part of a simple native disc. The variation term is Y(u) du(i). -/
theorem Disc.Simple.exists_compatibleVariation_integral_pos (hu : u.Simple)
    (hJσ : σ.Invariant J) (hJ : σ.Tames J) {K : Set M} (hK : IsClosed K)
    {η : (z : openDisc) → TangentSpace I (u z) →L[ℝ] ℝ}
    (hη : Continuous (fun z : openDisc ↦ (⟨u z, η z⟩ : CotangentBundle I M)))
    (hne : ∃ z : openDisc, u z ∉ K ∧ η z ≠ 0) :
    ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport ∧ Y.tsupport ⊆ Kᶜ ∧
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hJ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
          (J.almostComplexStructureAt x)) ∧
      0 < ∫ z : openDisc,
        η z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) ∂openDiscVolume := by
  obtain ⟨z, hzK, hzne⟩ := hne
  have hzero : Continuous (fun z : openDisc ↦ (⟨u z, 0⟩ : CotangentBundle I M)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp u.continuous_interior
  have hηne : {w : openDisc | η w ≠ 0} ∈ 𝓝 z := by
    have hcl : IsClosed {w : openDisc | η w = 0} := by
      convert isClosed_eq hη hzero using 1
      ext w
      change η w = 0 ↔ (⟨u w, η w⟩ : CotangentBundle I M) = ⟨u w, 0⟩
      simp only [Bundle.TotalSpace.mk_inj]
    exact hcl.isOpen_compl.mem_nhds hzne
  have hKN : {w : openDisc | u w ∉ K} ∈ 𝓝 z :=
    u.continuous_interior.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hzK)
  obtain ⟨w, hw, hwi⟩ := mem_closure_iff_nhds.1 (hu.dense_interiorInjectivePoints z) _
    (inter_mem hKN hηne)
  have hv : mfderiv 𝓘(ℝ, ℂ) I u w Complex.I ≠ 0 := by
    intro h
    exact Complex.I_ne_zero (hwi.2.1 (h.trans (map_zero _).symm))
  let : LocallyCompactSpace (↥openDisc) := isOpen_ball.locallyCompactSpace
  let : openDiscVolume.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_ball.isOpenEmbedding_subtypeVal
  let : IsFiniteMeasureOnCompacts openDiscVolume :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet)
  exact hJ.isNondegenerate.exists_contMDiffSection_mem_compatibleTangentSpace_integral_pos
    (μ := openDiscVolume) (u := fun y : openDisc ↦ u y) (z₀ := w)
    hJσ (hJ.isNondegenerate.tames_iff.1 hJ (u w))
    (Eventually.of_forall fun _ ↦ u.continuous_interiorTangent.continuousAt)
    (Eventually.of_forall fun _ ↦ hη.continuousAt)
    (u.comap_nhds_le_of_interiorInjectivePoint hwi) hv hw.2
    (hK.isOpen_compl.mem_nhds hw.1)

/-- Annihilating all localized compatible variations forces the adjoint
representative to vanish on the free region. For an adjoint solution, unique
continuation from this nonempty open region is the remaining analytic step. -/
theorem Disc.Simple.eq_zero_outside_frozen_of_annihilates (hu : u.Simple)
    (hJσ : σ.Invariant J) (hJ : σ.Tames J) {K : Set M} (hK : IsClosed K)
    {η : (z : openDisc) → TangentSpace I (u z) →L[ℝ] ℝ}
    (hη : Continuous (fun z : openDisc ↦ (⟨u z, η z⟩ : CotangentBundle I M)))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ Kᶜ →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hJ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
          (J.almostComplexStructureAt x)) →
      ∫ z : openDisc, η z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) ∂openDiscVolume = 0) :
    ∀ z : openDisc, u z ∉ K → η z = 0 := by
  intro z hz
  by_contra hne
  obtain ⟨Y, hYc, hYK, hYJ, hp⟩ :=
    hu.exists_compatibleVariation_integral_pos hJσ hJ hK hη ⟨z, hz, hne⟩
  exact hp.ne' (h Y hYc hYK hYJ)

end JainFirst.Floer
