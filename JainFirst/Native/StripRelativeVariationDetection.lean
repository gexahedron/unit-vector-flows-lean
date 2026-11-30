module

public import JainFirst.Native.StripRelativeVariationProjection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Variation
import all JainFirst.Native.StripRelativeVariationProjection
import all TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Prod
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! Local cokernel detection by actual time-dependent compatible variations. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "A" => (ℝ × ℝ)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "I₊" => ModelWithCorners.prod Iₐ I
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤
local notation "FamilyFields" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

omit [T2Space M] in
private theorem isCompact_stripVariationLift_preimage {K : Set (A × M)}
    (hK : IsCompact K) : IsCompact ((stripVariationLift : ℝ × M → A × M) ⁻¹' K) := by
  let Z : Set (A × M) := {p | p.1.1 = 0}
  have hZ : IsClosed Z := isClosed_eq (continuous_fst.comp continuous_fst) continuous_const
  have hd : Continuous (stripVariationDrop : A × M → ℝ × M) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  convert (hK.inter_right hZ).image hd using 1
  ext q
  constructor
  · intro hq
    exact ⟨stripVariationLift q, ⟨hq, rfl⟩, stripVariationDrop_lift q⟩
  · rintro ⟨⟨⟨a, t⟩, x⟩, ⟨hp, ha⟩, rfl⟩
    change a = 0 at ha
    subst a
    exact hp

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S}
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  {u : S → M} {τ : S → ℝ}
  {w : (z : S) → TangentSpace I (u z)} {η : (z : S) → TangentSpace I (u z) →L[ℝ] ℝ}
  {z₀ : S}

/-- At a true injective time-target point, any nonzero continuous covector detects a smooth
compactly supported compatible tangent field in an arbitrarily small target-time neighborhood.
The integral uses the actual native tangent and cotangent vectors. -/
theorem exists_stripVariation_integral_pos {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (J : JType)
    (hJ : ∀ q : ℝ × M, (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q))
    (hτ : Continuous τ)
    (hw : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun y ↦ (⟨u y, w y⟩ : TangentBundle I M)) z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun y ↦ (⟨u y, η y⟩ : CotangentBundle I M)) z)
    (hinj : (𝓝 (τ z₀, u z₀)).comap (fun z ↦ (τ z, u z)) ≤ 𝓝 z₀)
    (hw₀ : w z₀ ≠ 0) (hη₀ : η z₀ ≠ 0) {W : Set (ℝ × M)} (hW : W ∈ 𝓝 (τ z₀, u z₀)) :
    ∃ Y : FamilyFields, IsCompact Y.tsupport ∧ Y.tsupport ⊆ W ∧
      (∀ q : ℝ × M, (Y q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q)) ∧
      0 < ∫ z, η z (Y (τ z, u z) (w z)) ∂μ := by
  let u' (z : S) : A × M := stripVariationLift (τ z, u z)
  let w' (z : S) : TangentSpace I₊ (u' z) := stripVariationInclusion (u' z) (w z)
  let η' (z : S) : TangentSpace I₊ (u' z) →L[ℝ] ℝ :=
    (η z).comp (stripVariationProjection (u' z))
  have hτ' : Continuous (fun z : S ↦ ((0 : ℝ), τ z)) := continuous_const.prodMk hτ
  have hw' : ∀ᶠ z in 𝓝 z₀,
      ContinuousAt (fun y ↦ (⟨u' y, w' y⟩ : TangentBundle I₊ (A × M))) z := by
    filter_upwards [hw] with z hz
    have hfirst := (Bundle.Trivialization.continuous_zeroSection (R := ℝ) (F := A)
      (E := TangentSpace Iₐ)).comp hτ'
    have h := ((contMDiff_equivTangentBundleProd_symm (I := Iₐ) (I' := I)
      (M := A) (M' := M) (n := ∞)).continuous.continuousAt).comp
      (hfirst.continuousAt.prodMk hz)
    exact h.congr (Eventually.of_forall (fun _ ↦ rfl))
  have hη' : ∀ᶠ z in 𝓝 z₀,
      ContinuousAt (fun y ↦ (⟨u' y, η' y⟩ : CotangentBundle I₊ (A × M))) z := by
    filter_upwards [hη] with z hz
    have hfirst := (Bundle.Trivialization.continuous_zeroSection (R := ℝ) (F := A →L[ℝ] ℝ)
      (E := fun p : A ↦ TangentSpace Iₐ p →L[ℝ] ℝ)).comp hτ'
    have h := (CotangentBundle.prodDiffeomorph Iₐ I A M).symm.continuous.continuousAt.comp
      (hfirst.continuousAt.prodMk hz)
    exact h.congr (Eventually.of_forall fun y ↦ by
      let c : CotangentBundle Iₐ A × CotangentBundle I M := (⟨(0, τ y), 0⟩, ⟨u y, η y⟩)
      change (CotangentBundle.prodDiffeomorph Iₐ I A M).symm c =
        (⟨u' y, η' y⟩ : CotangentBundle I₊ (A × M))
      refine CotangentBundle.ext (I := I₊) (M := A × M) ?_ ?_
      · simp only [CotangentBundle.proj_prodDiffeomorph_symm, c, u', stripVariationLift]
      · intro v
        rw [CotangentBundle.prodDiffeomorph_symm_snd_apply]
        simp only [c, zero_apply, zero_add, mfderiv_snd, η', stripVariationProjection,
          ContinuousLinearMap.comp_apply, u', stripVariationLift]
        rfl)
  have hdrop : Continuous (stripVariationDrop : A × M → ℝ × M) :=
    (stripVariationDrop_contMDiff (I := I)).continuous
  have hliftinj : (𝓝 (u' z₀)).comap u' ≤ 𝓝 z₀ := calc
    _ ≤ ((𝓝 (τ z₀, u z₀)).comap (stripVariationDrop : A × M → ℝ × M)).comap u' :=
      Filter.comap_mono ((hdrop.continuousAt (x := u' z₀)).tendsto.le_comap)
    _ = (𝓝 (τ z₀, u z₀)).comap (fun z ↦ (τ z, u z)) := by
      rw [Filter.comap_comap]
      rfl
    _ ≤ _ := hinj
  have hwne : w' z₀ ≠ 0 := by
    intro h
    apply hw₀
    have := congrArg (stripVariationProjection (I := I) (u' z₀)) h
    simpa [w'] using this
  have hηne : η' z₀ ≠ 0 := by
    intro h
    apply hη₀
    ext a
    have he : η' z₀ (stripVariationInclusion (u' z₀) a) = 0 := by
      rw [h, zero_apply]
    change η z₀ (stripVariationProjection (u' z₀) (stripVariationInclusion (u' z₀) a)) = 0 at he
    rw [stripVariationProjection_inclusion] at he
    exact he
  have hW' : (stripVariationDrop : A × M → ℝ × M) ⁻¹' W ∈ 𝓝 (u' z₀) :=
    (hdrop.continuousAt (x := u' z₀)).preimage_mem_nhds hW
  have hs := stripVariationForm_nondegenerate hσ
  have hcomp := stripVariationComplex_compatible hσ J hJ
  obtain ⟨Z, hZ, hZW, hZJ, hpos⟩ := hs.exists_contMDiffSection_mem_compatibleTangentSpace_integral_pos
    (μ := μ) hcomp.invariant ((hs.tames_iff.1 hcomp.tames) (u' z₀))
    hw' hη' hliftinj hwne hηne hW'
  have hsupport := stripVerticalVariation_tsupport_subset Z
  refine ⟨stripVerticalVariation Z,
    (isCompact_stripVariationLift_preimage hZ).of_isClosed_subset (stripVerticalVariation Z).isClosed_tsupport hsupport,
    ?_, stripVerticalVariation_mem_compatibleTangentSpace hσ J Z hZJ, ?_⟩
  · intro q hq
    have h := hZW (hsupport hq)
    simpa only [mem_preimage, stripVariationDrop_lift] using h
  · simp only [η', w', u', ContinuousLinearMap.comp_apply] at hpos
    simp only [stripVerticalVariation_apply]
    exact hpos

end JainFirst.Native.Slice.Block.F3
