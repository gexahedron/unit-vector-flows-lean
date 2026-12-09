module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Symplectic.Cayley.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A compatible target structure with an actual signed, spatially supported Cayley parameter. -/

open Bundle Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {A E H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ J₁ : SmoothAlmostComplexStructure I M}
  (h₀ : form.Compatible J₀) (h₁ : form.Compatible J₁)
  (b : A × M → ℝ) (hb : ContMDiff (𝓘(ℝ,A).prod I) 𝓘(ℝ) ∞ b)
  (hRange : ∀ q, |b q| ≤ 1)

private def boundedCayleyAt (q : A × M) :
    {K : AlmostComplexStructure (TangentSpace I q.2) //
      (h₀.isNondegenerate.symplecticFormAt q.2).Compatible K} :=
  (h₀.compatibleAt q.2).compatibleCayleyEquiv.symm
    ⟨b q • (J₀.almostComplexStructureAt q.2).cayley (J₁.almostComplexStructureAt q.2),
      (h₀.compatibleAt q.2).smul_cayley_mem_compatibleCayleyBall (h₁.compatibleAt q.2) (hRange q)⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
private theorem boundedCayleyAt_apply (q : A × M) :
    LinearMap.toContinuousLinearMap (boundedCayleyAt h₀ h₁ b hRange q).val.toLinearMap =
      cayleyPathFormula (b q) (J₀.toEndomorphism q.2) (J₁.toEndomorphism q.2) := by
  exact (h₀.compatibleAt q.2).toContinuousLinearMap_cayleyEquiv_symm_smul_cayley (V := E)
    (h₁.compatibleAt q.2).tames (hRange q)
    (J₀.almostComplexStructureAt_toLinearMap q.2).symm (J₁.almostComplexStructureAt_toLinearMap q.2).symm

include h₀ h₁ hb hRange in
private theorem boundedCayleyFormula_contMDiff :
    ContMDiff (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (cayleyPathFormula (b q) (J₀.toEndomorphism q.2) (J₁.toEndomorphism q.2))) := by
  intro q
  have h0 := h₀.compatibleAt q.2
  have h1 := (h₁.compatibleAt q.2).tames
  have hA := (J₀.almostComplexStructureAt_toLinearMap q.2).symm
  have hB := (J₁.almostComplexStructureAt_toLinearMap q.2).symm
  exact ContMDiffAt.cayleyPathFormula_hom_bundle contMDiffAt_snd (hb q)
    ((J₀.toEndomorphism.contMDiff q.2).comp q contMDiffAt_snd)
    ((J₁.toEndomorphism.contMDiff q.2).comp q contMDiffAt_snd)
    (h0.tames.isUnit_one_sub_mul_of_toLinearMap (V := E) h1 hA hB)
    (h0.isUnit_one_sub_smul_cayleyFormula (V := E) h1 (hRange q) hA hB)

/-- This structure equals the reference exactly wherever the signed coefficient vanishes. -/
def supportedCayleyStructure (a : A) : SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨fun x ↦ cayleyPathFormula (b (a,x)) (J₀.toEndomorphism x) (J₁.toEndomorphism x),
    (boundedCayleyFormula_contMDiff h₀ h₁ b hb hRange).comp (contMDiff_const.prodMk contMDiff_id)⟩
  square_neg x := by
    rw [ContMDiffSection.coeFn_mk,← boundedCayleyAt_apply h₀ h₁ b hRange (a,x)]
    ext v
    exact (boundedCayleyAt h₀ h₁ b hRange (a,x)).val.apply_apply v

private theorem supportedCayleyStructure_at (a : A) (x : M) :
    (supportedCayleyStructure h₀ h₁ b hb hRange a).almostComplexStructureAt x =
      (boundedCayleyAt h₀ h₁ b hRange (a,x)).val := by
  apply AlmostComplexStructure.toLinearMap_injective
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  change (cayleyPathFormula (b (a,x)) (J₀.toEndomorphism x) (J₁.toEndomorphism x)).toLinearMap = _
  rw [← boundedCayleyAt_apply h₀ h₁ b hRange (a,x),LinearMap.coe_toContinuousLinearMap]

theorem supportedCayleyStructure_compatible (a : A) :
    form.Compatible (supportedCayleyStructure h₀ h₁ b hb hRange a) := by
  apply h₀.isNondegenerate.compatible_iff.2
  intro x
  rw [supportedCayleyStructure_at]
  exact (boundedCayleyAt h₀ h₁ b hRange (a,x)).property

theorem supportedCayleyStructure_smooth :
    ContMDiff (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((supportedCayleyStructure h₀ h₁ b hb hRange q.1).toEndomorphism q.2)) :=
  boundedCayleyFormula_contMDiff h₀ h₁ b hb hRange

/-- The chosen signed coefficient acts linearly in the actual fibre Cayley coordinate. -/
theorem supportedCayleyStructure_cayley (a : A) (x : M) :
    (J₀.almostComplexStructureAt x).cayley
      ((supportedCayleyStructure h₀ h₁ b hb hRange a).almostComplexStructureAt x) =
      b (a,x) • (J₀.almostComplexStructureAt x).cayley (J₁.almostComplexStructureAt x) := by
  rw [supportedCayleyStructure_at,← (h₀.compatibleAt x).compatibleCayleyEquiv_apply_coe,
    boundedCayleyAt,Equiv.apply_symm_apply]

theorem supportedCayleyStructure_at_eq_ref {a : A} {x : M} (h : b (a,x) = 0) :
    (supportedCayleyStructure h₀ h₁ b hb hRange a).toEndomorphism x = J₀.toEndomorphism x := by
  have he := (h₀.compatibleAt x).eq_of_cayley_eq
    ((supportedCayleyStructure_compatible h₀ h₁ b hb hRange a).compatibleAt x).tames
    (h₀.compatibleAt x).tames (by rw [supportedCayleyStructure_cayley,h,zero_smul,AlmostComplexStructure.cayley_self])
  apply ContinuousLinearMap.coe_injective
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using
    congrArg AlmostComplexStructure.toLinearMap he

/-- A globally bounded smooth scalar starts with unit derivative and can multiply a compact cutoff. -/
def bodyCayleyParameter (t : ℝ) : ℝ := t / (1 + t ^ 2)

theorem bodyCayleyParameter_contDiff : ContDiff ℝ ∞ bodyCayleyParameter := by
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun t ↦ by positivity)

theorem bodyCayleyParameter_abs_le_one (t : ℝ) : |bodyCayleyParameter t| ≤ 1 := by
  have hD : 0 < 1 + t ^ 2 := by positivity
  unfold bodyCayleyParameter
  rw [abs_div,abs_of_pos hD,div_le_iff₀ hD,one_mul]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (t - 1 / 2),sq_nonneg (t + 1 / 2)]

theorem bodyCayleyParameter_hasDerivAt_zero : HasDerivAt bodyCayleyParameter 1 0 := by
  have hId : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hDen : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hId.pow 2) using 1
    norm_num
  unfold bodyCayleyParameter
  convert hId.div hDen (by norm_num) using 1
  norm_num

end JainFirst.Floer

