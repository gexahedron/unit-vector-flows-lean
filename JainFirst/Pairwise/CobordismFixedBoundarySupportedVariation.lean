module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Supported variation of the literal zero-H fixed-boundary equation

Exponential conjugation realizes each compatible vertical direction at
its actual time-dependent structure, with no change wherever the field
is zero. The unshifted physical residual (not a chart re-centered at
every parameter) consequently has the expected true parameter action.
No perturbation region or Banach parameter space is asserted here.
-/

public noncomputable section

open Bundle Filter Function Manifold NormedSpace Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Time" => (ℝ × M)
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤
local notation "Field" => Cₛ^∞⟮Iₜ; End,
  fun q : Time ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

-- Use the fixed model norm only to compute within one fibre. Changes of
-- manifold chart are handled below by conjugation, not by comparing norms.
private def fixedBoundaryBaseJ (J : JType) (q : Time) : AlmostComplexStructure E :=
  show AlmostComplexStructure E from J.almostComplexStructureAt q

private def fixedBoundaryBaseEnd (J : JType) (q : Time) : End :=
  show End from J.tangentEndomorphism q

private def fixedBoundaryVelocity (Y : Field) (q : Time) : End :=
  show End from Y q

private def fixedBoundaryVariationPoint (J : JType) (Y : Field) (a : ℝ) (q : Time) :
    AlmostComplexStructure E :=
  (fixedBoundaryBaseJ J q).tangentPath (fixedBoundaryVelocity Y q) a

private def fixedBoundaryVariationEnd (J : JType) (Y : Field) (a : ℝ) (q : Time) : End :=
  LinearMap.toContinuousLinearMap (fixedBoundaryVariationPoint J Y a q).toLinearMap

private theorem fixedBoundaryVariationEnd_formula (J : JType) (Y : Field) (a : ℝ) (q : Time) :
    let B : End := a • (2⁻¹ : ℝ) • (fixedBoundaryBaseEnd J q * fixedBoundaryVelocity Y q)
    fixedBoundaryVariationEnd J Y a q = exp B * fixedBoundaryBaseEnd J q * exp (-B) := by
  have he : LinearMap.toContinuousLinearMap (fixedBoundaryBaseJ J q).toLinearMap =
      fixedBoundaryBaseEnd J q := by
    rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
    rfl
  simpa only [fixedBoundaryVariationEnd, fixedBoundaryVariationPoint, he] using
    (fixedBoundaryBaseJ J q).toContinuousLinearMap_tangentPath (fixedBoundaryVelocity Y q) a

-- This cast only interfaces the model-space algebra with the original
-- tangent fibre; the subsequent chart conjugations are nontrivial.
private def fixedBoundaryModelToFibre (x : M) (C : End) : EndAt x :=
  (tangentSpaceCastModel I x).symm.conjContinuousAlgEquiv C

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem fixedBoundaryModelToFibre_apply (x : M) (C : End) (v : TangentSpace I x) :
    (fixedBoundaryModelToFibre x C v : E) = C v := rfl

private theorem contMDiff_fixedBoundaryVariationEnd (J : JType) (Y : Field) :
    ContMDiff ((𝓘(ℝ)).prod Iₜ) (I.prod 𝓘(ℝ, End)) ∞
      (fun p : ℝ × Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2.2
        (fixedBoundaryModelToFibre p.2.2 (fixedBoundaryVariationEnd J Y p.1 p.2))) := by
  let N := ℝ × Time
  let IN := (𝓘(ℝ)).prod Iₜ
  let x (p : N) := p.2.2
  have hx : ContMDiff IN I ∞ x := contMDiff_snd.comp contMDiff_snd
  have hY₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2 (Y p)) :=
    (Pullback.contMDiff_hom_section_iff
      (ContMDiffMap.snd : C^∞⟮Iₜ, Time; I, M⟯) contMDiff_snd _).mp Y.contMDiff
  intro p₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨hx.contMDiffAt, ?_⟩
  let e := trivializationAt E (TangentSpace I) (x p₀)
  let coord (p : N) (A : End) : End :=
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (x p₀) (x p) (x p₀) (x p) (fixedBoundaryModelToFibre (x p) A)
  let equiv (p : N) (hp : x p ∈ e.baseSet) : E ≃L[ℝ] E :=
    (tangentSpaceCastModel I (x p)).symm.trans (e.continuousLinearEquivAt ℝ (x p) hp)
  have he (p : N) (hp : x p ∈ e.baseSet) (A : End) :
      coord p A = (equiv p hp).conjContinuousAlgEquiv A :=
    (ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hp _).trans
      (by ext v; rfl)
  have hJe (p : N) : fixedBoundaryModelToFibre (x p) (fixedBoundaryBaseEnd J p.2) =
      J.tangentEndomorphism p.2 := by ext v; rfl
  have hYe (p : N) : fixedBoundaryModelToFibre (x p) (fixedBoundaryVelocity Y p.2) = Y p.2 := by
    ext v; rfl
  have hJ₁ : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun p : N ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (x p₀) (x p) (x p₀) (x p) (J.tangentEndomorphism p.2)) p₀ :=
    ((contMDiffAt_hom_bundle _).1 ((J.contMDiff_tangentEndomorphism.comp contMDiff_snd) p₀)).2
  have hY₁ : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun p : N ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (x p₀) (x p) (x p₀) (x p) (Y p.2)) p₀ :=
    ((contMDiffAt_hom_bundle _).1 ((hY₀.comp contMDiff_snd) p₀)).2
  have hJ : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun p : N ↦ coord p (fixedBoundaryBaseEnd J p.2)) p₀ :=
    hJ₁.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp only [coord, hJe])
  have hY : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun p : N ↦ coord p (fixedBoundaryVelocity Y p.2)) p₀ :=
    hY₁.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp only [coord, hYe])
  let B (r : ℝ × End × End) : End := r.1 • (2⁻¹ : ℝ) • (r.2.1 * r.2.2)
  have hB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hexp : ContDiff ℝ ∞ (exp : End → End) :=
    contDiff_iff_contDiffAt.2 fun A ↦ (exp_analytic (𝕂 := ℝ) A).contDiffAt
  have hF : ContDiff ℝ ∞ (fun r : ℝ × End × End ↦ exp (B r) * r.2.1 * exp (-B r)) :=
    ((hexp.comp hB).mul (contDiff_fst.comp contDiff_snd)).mul (hexp.comp hB.neg)
  have hh := hF.contDiffAt.comp_contMDiffAt
    (contMDiff_fst.contMDiffAt.prodMk_space (hJ.prodMk_space hY))
  refine hh.congr_of_eventuallyEq ?_
  have hBase : x p₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (x p₀)
  filter_upwards [hx.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hBase)] with p hp
  let R := (equiv p hp).conjContinuousAlgEquiv
  change coord p (fixedBoundaryVariationEnd J Y p.1 p.2) =
      exp (B (p.1, coord p (fixedBoundaryBaseEnd J p.2), coord p (fixedBoundaryVelocity Y p.2))) *
      coord p (fixedBoundaryBaseEnd J p.2) *
      exp (-B (p.1, coord p (fixedBoundaryBaseEnd J p.2), coord p (fixedBoundaryVelocity Y p.2)))
  simp only [fixedBoundaryVariationEnd_formula, he p hp, B, map_mul]
  let C : End := p.1 • (2⁻¹ : ℝ) • (fixedBoundaryBaseEnd J p.2 * fixedBoundaryVelocity Y p.2)
  let C' : End := p.1 • (2⁻¹ : ℝ) • (R (fixedBoundaryBaseEnd J p.2) * R (fixedBoundaryVelocity Y p.2))
  change R (exp C) * R (fixedBoundaryBaseEnd J p.2) * R (exp (-C)) =
    exp C' * R (fixedBoundaryBaseEnd J p.2) * exp (-C')
  have hC : R C = C' := by simp only [C, C', map_smul, map_mul]
  rw [NormedSpace.map_exp R R.continuous C, NormedSpace.map_exp R R.continuous (-C), map_neg, hC]

private theorem fixedBoundaryVariationEnd_eq_base (J : JType) (Y : Field)
    (a : ℝ) (q : Time) (h : a = 0 ∨ Y q = 0) :
    fixedBoundaryVariationEnd J Y a q = fixedBoundaryBaseEnd J q := by
  rw [fixedBoundaryVariationEnd_formula]
  rcases h with ha | hY
  · simp [ha]
  · have hY' : fixedBoundaryVelocity Y q = 0 := hY
    simp [hY']

/-- The actual target structure is varied through native compatible
`StripData`, with the same Hamiltonian. This realizes a time-dependent
compatible tangent field, fixes the full complement of its support, and
has exactly that field as its parameter velocity. The allowed support is
not a claim about a selected paper perturbation family. -/
theorem exists_cobordismFixedBoundary_supportedCompatibleVariation
    {form : SmoothTwoForm I M} (hform : form.IsNondegenerate) (A : StripData form)
    (Y : Field) (hY : ∀ q : Time, (Y q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q)) :
    ∃ B : ℝ → StripData form, (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ Y.tsupport) →
        (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
      ∀ q : Time, HasDerivAt (fun a ↦ (show End from (B a).complexStructure.tangentEndomorphism q))
        (show End from Y q) 0 := by
  let J := A.complexStructure
  let ω₀ (q : Time) : SymplecticForm E := show SymplecticForm E from hform.symplecticFormAt q.2
  have hω (q : Time) (v w : E) : (ω₀ q) v w = (form.eval₂ q.2 v w : ℝ) :=
    hform.symplecticFormAt_apply q.2 v w
  have hJread (q : Time) (v : E) : fixedBoundaryBaseJ J q v =
      (A.complexStructure.tangentEndomorphism q v : E) := rfl
  have hJ (q : Time) : (ω₀ q).Compatible (fixedBoundaryBaseJ J q) := by
    apply SymplecticForm.Compatible.of_tames
    · apply ((ω₀ q).invariant_iff (fixedBoundaryBaseJ J q)).2
      intro v w
      simpa only [hω, hJread] using A.invariant q.1 q.2 v w
    · intro v hv
      simpa only [hω, hJread] using A.tame q.1 q.2 v hv
  have hY' (q : Time) : (fixedBoundaryVelocity Y q).toLinearMap ∈
      (ω₀ q).compatibleTangentSpace (fixedBoundaryBaseJ J q) := hY q
  let F (a : ℝ) (q : Time) : EndAt q.2 :=
    fixedBoundaryModelToFibre q.2 (fixedBoundaryVariationEnd J Y a q)
  have hF := contMDiff_fixedBoundaryVariationEnd J Y
  have hCompatible (a : ℝ) (q : Time) : (ω₀ q).Compatible (fixedBoundaryVariationPoint J Y a q) :=
    (hJ q).tangentPath (hY' q) a
  have hRead (a : ℝ) (q : Time) (v : E) : (F a q v : E) =
      fixedBoundaryVariationPoint J Y a q v := by
    simp only [F, fixedBoundaryModelToFibre_apply, fixedBoundaryVariationEnd,
      LinearMap.coe_toContinuousLinearMap']
  let J' (a : ℝ) : JType := ContMDiffAlmostComplexStructureFamily.ofContMDiff (F a)
    (hF.comp (contMDiff_const.prodMk contMDiff_id))
    (fun q v ↦ by
      rw [hRead, hRead]
      exact (fixedBoundaryVariationPoint J Y a q).apply_apply v)
  let B (a : ℝ) : StripData form :=
    { hamiltonian := A.hamiltonian
      complexStructure := J' a
      tame := fun t x v hv ↦ by
        change (0 : ℝ) < (form.eval₂ x v (F a (t, x) v) : ℝ)
        rw [← hω (t, x) v, hRead]
        exact (hCompatible a (t, x)).tames v hv
      invariant := fun t x v w ↦ by
        change (form.eval₂ x (F a (t, x) v) (F a (t, x) w) : ℝ) = (form.eval₂ x v w : ℝ)
        rw [← hω (t, x), ← hω (t, x), hRead, hRead]
        exact (hCompatible a (t, x)).invariant_apply v w }
  refine ⟨B, fun _ ↦ rfl, hF, ?_, ?_⟩
  · intro a q h
    have hl := fixedBoundaryVariationEnd_eq_base J Y a q (h.imp id Y.eq_zero_of_notMem_tsupport)
    ext v
    change (fixedBoundaryModelToFibre q.2 (fixedBoundaryVariationEnd J Y a q) v : E) =
      fixedBoundaryBaseEnd J q (show E from v)
    exact (fixedBoundaryModelToFibre_apply q.2 _ v).trans
      (DFunLike.congr_fun hl (show E from v))
  · intro q
    have he (a : ℝ) : (show End from (B a).complexStructure.tangentEndomorphism q) =
        fixedBoundaryVariationEnd J Y a q := by
      ext v
      change (F a q v : E) = _
      exact fixedBoundaryModelToFibre_apply q.2 (fixedBoundaryVariationEnd J Y a q) v
    simp only [he]
    exact AlmostComplexStructure.hasDerivAt_tangentPath
      (SymplecticForm.compatibleTangentSpace_le_tangentSpace (hY' q))

section Residual

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unshifted, literal zero-H residual, read in any fixed physical frame
and with any fixed scalar weight. At each source point the same smooth
curve of structures has exactly the detector's parameter velocity. This
is a pointwise derivative, not a claimed derivative in a Banach parameter
space. -/
theorem exists_cobordismFixedBoundary_supportedVariation_residualDerivative
    {form : SmoothTwoForm I M} (hform : form.IsNondegenerate) (A : StripData form)
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (Y : Field) (hY : ∀ q : Time, (Y q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q))
    (κ : ℝ × ℝ → ℝ) (frame : ∀ z, TangentSpace I (stripMap u.map z) →L[ℝ] V) :
    ∃ B : ℝ → StripData form, (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ Y.tsupport) →
        (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
      ∀ z : ℝ × ℝ, HasDerivAt (fun a ↦ κ z • frame z
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) +
          (B a).complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
            (stripTimeDerivative (B a) u.map z)))
        (κ z • frame z (Y (z.2, stripMap u.map z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1)))) 0 := by
  obtain ⟨B, hBH, hBs, hFix, hD⟩ :=
    exists_cobordismFixedBoundary_supportedCompatibleVariation hform A Y hY
  refine ⟨B, hBH, hBs, hFix, fun z ↦ ?_⟩
  let q : Time := (z.2, stripMap u.map z)
  let dt : E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1)
  let ds : E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)
  let ev : End →L[ℝ] E := ContinuousLinearMap.apply ℝ _ dt
  let read : E →L[ℝ] V := κ z • frame z
  have h := read.hasFDerivAt.comp_hasDerivAt 0 ((ev.hasFDerivAt.comp_hasDerivAt 0 (hD q)).const_add ds)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ ?_)
  have ht : stripTimeDerivative (B a) u.map z = dt := by
    rw [stripTimeDerivative, hBH a, show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from
      funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  exact congrArg (fun d : TangentSpace I q.2 ↦ κ z • frame z
    ((show TangentSpace I q.2 from ds) + (B a).complexStructure.tangentEndomorphism q d)) ht

end Residual

end JainFirst.Pairwise
