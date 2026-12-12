module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing
public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Family
public import JainFirst.Pairwise.NativeCylindricalOriginalSpectralEnds

/-!
# Stationary strips at the specified spectral weight

In the final frame the strip is constant. Use the actual spectral certificate
of its input chord and the identity tangent frame. The resulting section
is built directly at δ. No further cap on the selected weight is required.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Unconditional.CylindricalRegularity.Stationary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance compactStationaryFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}

local notation "Square" => ChordInterval × ChordInterval

/-- At a constant strip the only variation of the background is time. -/
theorem constant_features_bound (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (u : C(Square, M)) (x₀ : M) (hu : ∀ q, u q = x₀) :
    ∃ B, ∀ z ∈ closedStrip, ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures
      i u (constantFrame i u x₀ hu).matrix) closedStrip z‖ ≤ B := by
  let M₀ : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i x₀
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] (W × (E →L[ℝ] W)))
  refine ⟨‖L‖,fun z hz ↦ ?_⟩
  have he : EqOn (cobordismFixedBoundary_physicalFeatures i u (constantFrame i u x₀ hu).matrix)
      (fun w : Point ↦ ((w.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W)) closedStrip := by
    intro w hw
    change ((((chordParameter w.2 : ChordInterval) : ℝ),
      (i (u (stripParameter w.1, chordParameter w.2)), M₀)) : CobordismFixedBoundaryFeatures E W) = _
    rw [hu, show ((chordParameter w.2 : ChordInterval) : ℝ) = w.2 from
      congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  have hLin : HasFDerivAt (fun w : Point ↦ ((w.2, (i x₀, M₀)) :
      CobordismFixedBoundaryFeatures E W)) L z :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _)
  have hd : UniqueDiffOn ℝ closedStrip := by
    have e : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
      ext z
      simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    rw [e]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  rw [fderivWithin_congr he (he hz),
    hLin.hasFDerivWithinAt.fderivWithin (hd z hz)]

variable {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- The stationary case for zero Hamiltonian uses the same δ and the
original spectral representative at its actual input chord. -/
theorem stationary_at_gap
    (hω : form.IsSymplectic) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {δ gap : ℝ} (hδ : 0 < δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) input gap)
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  let x := input.val chordStart
  have hc : ∀ q, u.map q = x := map_eq_of_not_nonstationary hZero u hu
  let F := constantFrame i u.map x hc
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u.map F.matrix F.frame
    F.matrix_eq u.atLower u.atUpper
  obtain ⟨K,hK⟩ := constant_features_bound i u.map x hc
  obtain ⟨C⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero F T
    u.atLower u.atUpper K hK δ hδ.le
  obtain ⟨p,hp⟩ := u.atLower chordStart
  obtain ⟨q,hq⟩ := u.atUpper chordStart
  have hp' : j₀ p = x := hp.trans (hc _)
  have hq' : j₁ q = x := hq.trans (hc _)
  obtain ⟨S,hS,_,hInv⟩ := exists_cobordismFixedBoundary_originalSpectralDirectionalEnd C
    hω false (fun t ↦ (hc _).trans (hc _).symm) (fun _ ↦ rfl) hL₀ hL₁ input (hc _)
    p q (hp'.trans (hc _).symm) (hq'.trans (hc _).symm) hg hSpec
  have hM : ∀ᵐ z ∂ν, ∀ v : E, S z (0,v,0) = v := by
    filter_upwards [hS] with z hz v
    rw [hz, map_zero, add_zero]
  have hI := invertible_growing_of_directional_interval _ S hδ.le hM hInv
  have hSym : C.centreSymbol = S := by
    apply Lp.ext
    filter_upwards [centreSymbol_ae_of_constant hZero u hc C,hS] with z ha hb
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ha,hb]
    refine congrArg (v.2.1 + ·) ?_
    change (A.complexStructure.freezeSmooth z.2).almostComplexStructureAt x v.2.2 =
      (A.complexStructure.freezeSmooth z.2).almostComplexStructureAt
        (u.map (chordStart,stripTransportMidpoint)) v.2.2
    rw [hc]
  have hPlanes := tracePlanes_constantFrame i j₀ j₁ u.map x hc u.atLower u.atUpper hp' hq'
  have hOnto : Surjective C.linearization := by
    rw [C.linearization_eq_centreSymbol, hSym]
    refine surjective_stripJetOperator_of_planes_eq ?_ hI
    rw [hPlanes]
    funext b s
    exact (Submodule.map_id _).symm
  have h0 : C.sectionMap 0 = 0 := by
    simp only [CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]
  exact actualStripStateRegular_of_surjective_linearization hZero hi hδ C h0
    C.section_hasFDerivAt_zero hOnto

end JainFirst.Unconditional.RelativeIdentityRegularity
