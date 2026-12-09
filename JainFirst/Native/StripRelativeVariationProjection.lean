module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! Restricting a product-manifold variation to its vertical strip component. -/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "A" => (ℝ × ℝ)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "I₊" => ModelWithCorners.prod Iₐ I
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤
local notation "AuxFields" => Cₛ^∞⟮I₊; (A × E) →L[ℝ] (A × E),
  fun p : A × M ↦ TangentSpace I₊ p →L[ℝ] TangentSpace I₊ p⟯

/-- Include the real time axis into the auxiliary plane for compatible local variations. -/
@[expose] def stripVariationLift (q : ℝ × M) : A × M := ((0, q.1), q.2)

/-- Discard the extra horizontal coordinate from the auxiliary variation target. -/
@[expose] def stripVariationDrop (p : A × M) : ℝ × M := (p.1.2, p.2)

private theorem timePlane_contDiff : ContDiff ℝ ∞ (fun t : ℝ ↦ ((0 : ℝ), t)) :=
  contDiff_const.prodMk contDiff_id

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem stripVariationLift_contMDiff :
    ContMDiff (𝓘(ℝ).prod I) I₊ ∞ (stripVariationLift : ℝ × M → A × M) :=
  (timePlane_contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem stripVariationDrop_contMDiff :
    ContMDiff I₊ (𝓘(ℝ).prod I) ∞ (stripVariationDrop : A × M → ℝ × M) :=
  ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd : A → ℝ)).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd

omit [TopologicalSpace M] in
@[simp] theorem stripVariationDrop_lift (q : ℝ × M) :
    stripVariationDrop (stripVariationLift q) = q := rfl

/-- Injection of the actual target tangent into one auxiliary product tangent. -/
@[expose] def stripVariationInclusion (p : A × M) : TangentSpace I p.2 →L[ℝ] TangentSpace I₊ p :=
  (Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)

/-- Recover the actual target tangent from one auxiliary product tangent. -/
@[expose] def stripVariationProjection (p : A × M) : TangentSpace I₊ p →L[ℝ] TangentSpace I p.2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp (Manifold.tangentSpaceProdEquiv p).toContinuousLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem stripVariationProjection_inclusion (p : A × M) (v : TangentSpace I p.2) :
    stripVariationProjection p (stripVariationInclusion p v) = v := by
  simp [stripVariationProjection, stripVariationInclusion]

theorem contMDiff_stripVerticalRestriction (Y : AuxFields) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((stripVariationProjection (I := I) (stripVariationLift q)).comp
          ((Y (stripVariationLift q)).comp (stripVariationInclusion (stripVariationLift q))))) := by
  refine (TauCeti.contMDiff_hom_bundle_prod_iff _).2 ?_
  have hY := (TauCeti.contMDiff_hom_bundle_iff (fun p ↦ Y p)).1 Y.contMDiff
  have hfirst : ContMDiff (𝓘(ℝ).prod I.tangent) (ModelWithCorners.tangent Iₐ) ∞
      (fun z : ℝ × TangentBundle I M ↦ (⟨(0, z.1), 0⟩ : TangentBundle Iₐ A)) :=
    (contMDiff_zeroSection (IB := Iₐ) (F := A) ℝ (TangentSpace Iₐ)).comp
      (timePlane_contDiff.contMDiff.comp contMDiff_fst)
  have hin := contMDiff_equivTangentBundleProd_symm.comp (hfirst.prodMk contMDiff_snd)
  have hout := contMDiff_equivTangentBundleProd.comp (hY.comp hin)
  refine hout.snd.congr fun p ↦ ?_
  simp [Function.comp_def, equivTangentBundleProd, stripVariationLift,
    stripVariationProjection, stripVariationInclusion]
  rfl

/-- The vertical block on the actual time slice is a genuine smooth native endomorphism
section. -/
@[expose] def stripVerticalVariation (Y : AuxFields) :
    Cₛ^∞⟮𝓘(ℝ).prod I; E →L[ℝ] E,
      fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
        verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯ :=
  ⟨fun q ↦ (stripVariationProjection (I := I) (stripVariationLift q)).comp
      ((Y (stripVariationLift q)).comp (stripVariationInclusion (stripVariationLift q))),
    (Bundle.Pullback.contMDiff_hom_section_iff
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯) contMDiff_snd _).2
      (contMDiff_stripVerticalRestriction Y)⟩

theorem stripVerticalVariation_apply (Y : AuxFields)
    (q : ℝ × M) (w : TangentSpace I q.2) :
    stripVerticalVariation Y q w = stripVariationProjection (stripVariationLift q)
      (Y (stripVariationLift q) (stripVariationInclusion (stripVariationLift q) w)) := rfl

/-- The vertical part has support only where the auxiliary section meets the time slice. -/
theorem stripVerticalVariation_tsupport_subset (Y : AuxFields) :
    (stripVerticalVariation Y).tsupport ⊆ stripVariationLift ⁻¹' Y.tsupport := by
  rw [ContMDiffSection.tsupport_def]
  apply closure_minimal _ (Y.isClosed_tsupport.preimage
    (stripVariationLift_contMDiff (I := I) (M := M)).continuous)
  intro q hq
  by_contra hy
  have hzero := Y.eq_zero_of_notMem_tsupport hy
  apply hq
  ext w
  rw [stripVerticalVariation_apply, hzero]
  simp

local notation "auxForm" => SymplecticForm.constSmooth (stdSymplecticForm (V := ℝ))
local notation "auxJ" => AlmostComplexStructure.constSmooth (AlmostComplexStructure.product ℝ)

/-- The auxiliary horizontal form is the fixed standard plane form. -/
def stripVariationForm (σ : SmoothTwoForm I M) : SmoothTwoForm I₊ (A × M) :=
  SmoothTwoForm.prod auxForm σ

omit [FiniteDimensional ℝ E] in
theorem stripVariationForm_nondegenerate {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    (stripVariationForm σ).IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).prod hσ

local instance (q : ℝ × M) : T2Space (verticalTangentBundle I M 𝓘(ℝ) ℝ q) :=
  inferInstanceAs (T2Space E)

local instance (q : ℝ × M) : FiniteDimensional ℝ (verticalTangentBundle I M 𝓘(ℝ) ℝ q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private theorem contMDiff_stripVariationVertical (J : JType) :
    ContMDiff I₊ (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        (J.almostComplexStructureAt (stripVariationDrop p)).toLinearMap.toContinuousLinearMap) := by
  exact (J.contMDiff.comp (stripVariationDrop_contMDiff (I := I))).congr
    (fun p ↦ by
      simp only [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
        Function.comp_apply]
      congr 1)

/-- The block diagonal almost complex structure on the auxiliary product manifold. -/
def stripVariationComplex (J : JType) : SmoothAlmostComplexStructure I₊ (A × M) :=
  SmoothAlmostComplexStructure.prodFamily auxJ
    (fun p ↦ J.almostComplexStructureAt (stripVariationDrop p))
    (contMDiff_stripVariationVertical J)

private theorem stripVariationComplex_inclusion (J : JType) (p : A × M)
    (v : TangentSpace I p.2) :
    stripVariationComplex J p (stripVariationInclusion p v) =
      stripVariationInclusion p (J.almostComplexStructureAt (stripVariationDrop p) v) := by
  simp only [stripVariationComplex, SmoothAlmostComplexStructure.prodFamily_apply,
    stripVariationInclusion, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  rfl

private theorem stripVariationProjection_complex (J : JType) (p : A × M)
    (v : TangentSpace I₊ p) :
    stripVariationProjection p (stripVariationComplex J p v) =
      J.almostComplexStructureAt (stripVariationDrop p) (stripVariationProjection p v) := by
  simp only [stripVariationComplex, SmoothAlmostComplexStructure.prodFamily_apply,
    stripVariationProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem stripVariationComplex_compatible {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (J : JType) (hJ : ∀ q : ℝ × M,
      (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) :
    (stripVariationForm σ).Compatible (stripVariationComplex J) :=
  SmoothAlmostComplexStructure.compatible_prodFamily auxJ _ _ (SymplecticForm.compatible_constSmooth_iff.2
    stdSymplecticForm_compatible_product) hσ (fun p ↦ hJ (stripVariationDrop p))

/-- The vertical block of an auxiliary compatible tangent vector has the actual time-target
compatible tangent conditions, including the symplectic skew-adjoint identity. -/
theorem stripVerticalVariation_mem_compatibleTangentSpace {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (J : JType) (Y : AuxFields)
    (hY : ∀ p : A × M, (Y p).toLinearMap ∈
      ((stripVariationForm_nondegenerate hσ).symplecticFormAt p).compatibleTangentSpace
        ((stripVariationComplex J).almostComplexStructureAt p))
    (q : ℝ × M) :
    (stripVerticalVariation Y q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q) := by
  let p := stripVariationLift q
  have hp := SymplecticForm.mem_compatibleTangentSpace.1 (hY p)
  apply SymplecticForm.mem_compatibleTangentSpace.2
  constructor
  · intro v
    have h := congrArg (stripVariationProjection (I := I) p)
      (hp.1 (stripVariationInclusion p v))
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      map_neg, stripVariationComplex_inclusion,
      stripVariationProjection_complex, p, stripVariationDrop_lift] at h
    change stripVerticalVariation Y q (J.almostComplexStructureAt q v) =
      -J.almostComplexStructureAt q (stripVerticalVariation Y q v)
    simp only [stripVerticalVariation_apply]
    exact h
  · intro v w
    have h := hp.2 (stripVariationInclusion p v) (stripVariationInclusion p w)
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripVariationForm,
      SmoothTwoForm.eval₂_prod, stripVariationInclusion, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, SmoothBundleForm.eval₂_zero_left,
      SmoothBundleForm.eval₂_zero_right, zero_add] at h
    change _ = (0 : ℝ)
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    change σ.eval₂ q.2 (stripVerticalVariation Y q v) w +
      σ.eval₂ q.2 v (stripVerticalVariation Y q w) = 0
    simp only [stripVerticalVariation_apply,
      stripVariationProjection, stripVariationInclusion, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, stripVariationLift]
    exact h

end JainFirst.Native.Slice.Block.F3
