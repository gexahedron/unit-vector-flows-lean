module

public import JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.SelectionTube
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-!
# Exact first-jet conjugacy of two physical zero-neck charts

For two tubes of the same original zero-H strip, the genuine geometric
residuals have conjugate state derivatives.  The proof compares actual
ambient variations and retains the complete product-rule jet of the
change of frame.  Both coefficient constructions use the supplied
ambient normalization; no index or Fredholm assertion is assumed for
the second section.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open Floer Floer.V4 JainFirst.Pairwise NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem stripClosed_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

section PointJets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pointJet_fibreMap {a : Point → E →L[ℝ] E} {η : Point → E} {z : Point}
    (ha : DifferentiableAt ℝ a z) (hη : DifferentiableAt ℝ η z) :
    pointJet (fun w ↦ a w (η w)) z = stripFibreJetField a z (pointJet η z) := by
  have hd := (ha.hasFDerivAt.clm_apply hη.hasFDerivAt).fderiv
  simp only [pointJet, stripFibreJetField_apply, hd, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

private theorem exists_smooth_pointJet (z : Point) (v : E × E × E) :
    ∃ η : Point → E, ContDiff ℝ ∞ η ∧ pointJet η z = v := by
  let L : Point →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v.2.2
  let η : Point → E := fun w ↦ v.1 + L (w - z)
  have hη : ContDiff ℝ ∞ η :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hd : HasFDerivAt η L z := by
    simpa only [η, Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
      (L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_add v.1
  refine ⟨η, hη, ?_⟩
  rw [pointJet, hd.fderiv]
  simp [η, L]

end PointJets

section PhysicalTubes

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  {F G : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (T' : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map G.matrix)

include hZero in
private theorem selectionTube_ambientResidual_zero
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t (x : M) (v : TangentSpace I x),
      Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
        mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    {z : Point} (hz : z ∈ openStrip) :
    tubeAmbientResidual Jt (selectionTube T) z (0 : E × E × E) = 0 := by
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  have hτ : DifferentiableAt ℝ (selectionTube T) (z, (0 : E)) :=
    ((contDiffOn_selectionTube T u.smooth).contDiffAt
      (prod_mem_nhds hn univ_mem)).differentiableAt (by simp)
  have hmap : (fun w : Point ↦ selectionTube T (w, (0 : E))) = i ∘ stripMap u.map :=
    funext (selectionTube_zero T)
  have hD (v : Point) : horizontal (selectionTube T) z 0 v =
      mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z v) := by
    have hd := fderiv_tube_section_apply (τ := selectionTube T)
      (y := fun _ : Point ↦ (0 : E)) hτ (differentiableAt_const _) v
    rw [hmap] at hd
    simp only [fderiv_const, zero_apply, map_zero, add_zero] at hd
    have hp := mfderiv_comp z (i.contMDiff.mdifferentiableAt (by simp))
      (((u.smooth z hzc).contMDiffAt hn).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hp
    exact hd.symm.trans (DFunLike.congr_fun hp v)
  have hEq := u.equation z hz
  rw [stripTimeDerivative,
    show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hZero z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hEq
  simp only [tubeAmbientResidual, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero]
  rw [selectionTube_zero, hD, hD, hJt]
  simpa only [map_add, map_zero] using
    congrArg (mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)) hEq

variable {P Q : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ P)
  (C' : CobordismFixedBoundarySpatialSectionData A T' δ Q)

include C in
/-- The retained bounded spatial background already controls the
derivative of its actual frame matrix.  This extracts an existing
geometric bound, with no new asymptotic or regularity assumption. -/
theorem sectionFrame_firstJetBound :
    ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ K := by
  let χ := cobordismFixedBoundary_physicalFeatures i u.map F.matrix
  let p : CobordismFixedBoundaryFeatures E W →L[ℝ] (E →L[ℝ] W) :=
    (ContinuousLinearMap.snd ℝ W (E →L[ℝ] W)).comp
      (ContinuousLinearMap.snd ℝ ℝ (W × (E →L[ℝ] W)))
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hp : p ∘ χ = stripMap F.matrix := rfl
  refine ⟨‖p‖ * ‖C.background‖,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg p) (norm_nonneg C.background), fun z hz ↦ ?_⟩
  have hb : ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ ‖C.background‖ := by
    have h := (norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z)
    rw [C.background_exact z hz] at h
    exact h
  have hd := p.hasFDerivAt.comp_hasFDerivWithinAt z
    ((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  rw [← hp, hd.fderivWithin
    (JainFirst.Unconditional.CylindricalRegularity.Conjugacy.uniqueDiffOn_closedStrip z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hb (ContinuousLinearMap.opNorm_nonneg p))

include hZero in
/-- The original coefficient symbols satisfy the exact product-rule
conjugacy when the two physical coefficient constructions use the same
ambient normalization.  Arbitrary first jets are realized by smooth
affine variations, so this is not merely an identity on solution jets. -/
theorem centreSymbols_intertwine_ambientFrameGauge
    (hNormalize : C'.normalize = C.normalize) :
    ∀ᵐ z ∂μ, ∀ v : E × E × E,
      C'.centreSymbol z (stripFibreJetField (ambientFrameGauge F G) z v) =
        ambientFrameGauge F G z (C.centreSymbol z v) := by
  let Jt := spatialAmbientStructure i C.normalize A.complexStructure
  have hJt : ∀ t (x : M) (v : TangentSpace I x),
      Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
        mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v) :=
    fun t x v ↦ spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure
      C.O_open i.contMDiff C.normalize_smooth
      (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left t x v
  have hJs : ∀ t (x : M), ContDiffAt ℝ 1 Jt (t, i x) := fun t x ↦
    ((contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open
      i.contMDiff C.normalize_smooth).contDiffAt
      (prod_mem_nhds univ_mem (C.O_open.mem_nhds
        (C.ambientInclusion (mem_range_self x))))).of_le (by simp)
  have hσ := hasFDerivAt_selection_centreSymbol T C u.smooth
  have hσ' := hasFDerivAt_selection_centreSymbol T' C' u.smooth
  rw [hNormalize] at hσ'
  filter_upwards [hσ, hσ', openStrip_ae] with z hDz hDz' hz
  intro v
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  obtain ⟨η, hη, hηjet⟩ := exists_smooth_pointJet z v
  let ζ : Point → E := fun w ↦ ambientFrameGauge F G w (η w)
  have hg : ContDiffAt ℝ ∞ (ambientFrameGauge F G) z :=
    ((ambientFrameGauge_smooth F G) z hzc).contDiffAt hn
  have hζ : ContDiffAt ℝ 2 ζ z :=
    (hg.clm_apply hη.contDiffAt).of_le (by simp)
  have hζjet : pointJet ζ z = stripFibreJetField (ambientFrameGauge F G) z v := by
    rw [pointJet_fibreMap (hg.differentiableAt (by simp))
      (hη.differentiable (by simp) z), hηjet]
  have hτ : ContDiffAt ℝ 2 (selectionTube T) (z, (0 : E)) :=
    ((contDiffOn_selectionTube T u.smooth).contDiffAt
      (prod_mem_nhds hn univ_mem)).of_le (by simp)
  have hτ' : ContDiffAt ℝ 2 (selectionTube T') (z, (0 : E)) :=
    ((contDiffOn_selectionTube T' u.smooth).contDiffAt
      (prod_mem_nhds hn univ_mem)).of_le (by simp)
  have hi : Injective (vertical (selectionTube T) z 0) := by
    rw [vertical_selectionTube_zero]
    exact ambientFrame_matrix_injective F _
  have hi' : Injective (vertical (selectionTube T') z 0) := by
    rw [vertical_selectionTube_zero]
    exact ambientFrame_matrix_injective G _
  have hRange : LinearMap.range (vertical (selectionTube T') z 0 : E →ₗ[ℝ] W) =
      LinearMap.range (vertical (selectionTube T) z 0 : E →ₗ[ℝ] W) := by
    rw [vertical_selectionTube_zero, vertical_selectionTube_zero]
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(F.frame (stripParameter z.1, chordParameter z.2)).symm
        (G.frame (stripParameter z.1, chordParameter z.2) a), ?_⟩
      rw [F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply, G.matrix_eq]
    · rintro ⟨a, rfl⟩
      refine ⟨(G.frame (stripParameter z.1, chordParameter z.2)).symm
        (F.frame (stripParameter z.1, chordParameter z.2) a), ?_⟩
      rw [G.matrix_eq, ContinuousLinearEquiv.apply_symm_apply, F.matrix_eq]
  have hMap : (fun w : Point ↦ selectionTube T' (w, (0 : E))) =ᶠ[𝓝 z]
      fun w ↦ selectionTube T (w, (0 : E)) :=
    Eventually.of_forall (fun w ↦ (selectionTube_zero T' w).trans (selectionTube_zero T w).symm)
  have hVariation : (fun w ↦ vertical (selectionTube T') w 0 (ζ w)) =ᶠ[𝓝 z]
      fun w ↦ vertical (selectionTube T) w 0 (η w) := by
    apply Eventually.of_forall
    intro w
    change vertical (selectionTube T') w 0 (ζ w) =
      vertical (selectionTube T) w 0 (η w)
    rw [vertical_selectionTube_zero, vertical_selectionTube_zero]
    simp only [ζ, ambientFrameGauge_apply, G.matrix_eq,
      ContinuousLinearEquiv.apply_symm_apply, F.matrix_eq]
  have hJetZero : pointJet (fun _ : Point ↦ (0 : E)) z = 0 := by simp [pointJet]
  have hD : HasFDerivAt (tubeResidual Jt (selectionTube T) z) (C.centreSymbol z)
      (pointJet (fun _ : Point ↦ (0 : E)) z) := by
    rw [hJetZero]
    exact hDz
  have hD' : HasFDerivAt (tubeResidual Jt (selectionTube T') z) (C'.centreSymbol z)
      (pointJet (fun _ : Point ↦ (0 : E)) z) := by
    rw [hJetZero]
    exact hDz'
  have hJ : DifferentiableAt ℝ Jt (z.2, selectionTube T' (z, (0 : E))) := by
    rw [selectionTube_zero]
    exact (hJs _ _).differentiableAt one_ne_zero
  have hzero : tubeAmbientResidual Jt (selectionTube T') z
      (pointJet (fun _ : Point ↦ (0 : E)) z) = 0 := by
    rw [hJetZero]
    exact selectionTube_ambientResidual_zero u hZero T' Jt hJt hz
  have h := tubeResidual_derivative_conjugate
    (Jt := Jt) (x₁ := fun _ : Point ↦ (0 : E)) (x₂ := fun _ : Point ↦ (0 : E))
    hτ' hτ contDiffAt_const contDiffAt_const hζ (hη.contDiffAt.of_le (by simp))
    hJ hi' hi hRange hMap hVariation hzero hD' hD
  rw [hζjet, hηjet, vertical_selectionTube_zero, vertical_selectionTube_zero] at h
  simpa only [ambientFrameGauge, ContinuousLinearMap.comp_apply] using h

variable
  (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)

local notation "PF" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "PG" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame h₀ h₁

include hZero

/-- The same physical zero-neck problem has the same actual Fredholm
index in either bounded frame, on the literal completed trace domains.
Only the first section is assumed Fredholm. -/
theorem linearizations_fredholm_index_eq_of_same_normalization
    (C : CobordismFixedBoundarySpatialSectionData A T δ PF)
    (C' : CobordismFixedBoundarySpatialSectionData A T' δ PG)
    (hNormalize : C'.normalize = C.normalize) (hδ : 0 ≤ δ)
    (hFred : C.linearization.IsFredholm) :
    C'.linearization.IsFredholm ∧ C'.linearization.index = C.linearization.index := by
  have hF := sectionFrame_firstJetBound u T C
  have hG := sectionFrame_firstJetBound u T' C'
  let forward := ambientFrameFibreMap F G j₀ j₁ h₀ h₁ hF hG
  let inverse := ambientFrameFibreMap G F j₀ j₁ h₀ h₁ hG hF
  have hBA : ∀ᵐ z ∂μ, ∀ v, inverse.toFun z (forward.toFun z v) = v :=
    Eventually.of_forall (by intro z v; exact ambientFrameGauge_inverse F G z v)
  have hAB : ∀ᵐ z ∂μ, ∀ v, forward.toFun z (inverse.toFun z v) = v :=
    Eventually.of_forall (by intro z v; exact ambientFrameGauge_inverse G F z v)
  rw [C.linearization_eq_centreSymbol] at hFred
  rw [C'.linearization_eq_centreSymbol, C.linearization_eq_centreSymbol]
  exact fredholm_index_stripJetOperator_of_exact_fibreGauge δ hδ PF PG 4 forward inverse hBA hAB
    C.centreSymbol C'.centreSymbol
    (centreSymbols_intertwine_ambientFrameGauge u hZero T T' C C' hNormalize) hFred

/-- Keep an independently retained target plane field and its completed
operator literal.  The geometric equality of planes is used only to
apply the proved frame-conjugacy theorem. -/
theorem linearizations_fredholm_index_eq_of_same_normalization_planes
    {P' : Bool → ℝ → Submodule ℝ E} (hPlanes : P' = PG)
    (C : CobordismFixedBoundarySpatialSectionData A T δ PF)
    (C' : CobordismFixedBoundarySpatialSectionData A T' δ P')
    (hNormalize : C'.normalize = C.normalize) (hδ : 0 ≤ δ)
    (hFred : C.linearization.IsFredholm) :
    C'.linearization.IsFredholm ∧ C'.linearization.index = C.linearization.index := by
  subst P'
  exact linearizations_fredholm_index_eq_of_same_normalization
    u hZero T T' h₀ h₁ C C' hNormalize hδ hFred

end PhysicalTubes

end JainFirst.Unconditional.ContinuationIdentityFace
