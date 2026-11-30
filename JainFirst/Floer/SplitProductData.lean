module

public import JainFirst.Floer.SplitProductProjection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Construct globally split Hamiltonian and compatible almost-complex data
from the actual factor data, including joint smoothness in strip time. -/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB)

private def splitEndomorphism (q : ℝ × (M × N)) :
    TangentSpace (I.prod J) q.2 →L[ℝ] TangentSpace (I.prod J) q.2 :=
  (A.complexStructure.tangentEndomorphism (q.1, q.2.1)).prodMap
    (B.complexStructure.tangentEndomorphism (q.1, q.2.2))

private theorem splitEndomorphism_smooth :
    ContMDiff (𝓘(ℝ).prod (I.prod J))
      ((I.prod J).prod 𝓘(ℝ, (E × F) →L[ℝ] E × F)) ∞
      (fun q : ℝ × (M × N) ↦ TotalSpace.mk' ((E × F) →L[ℝ] E × F)
        (E := fun p : M × N ↦ TangentSpace (I.prod J) p →L[ℝ] TangentSpace (I.prod J) p)
        q.2 (splitEndomorphism A B q)) := by
  refine (TauCeti.contMDiff_hom_bundle_prod_iff _).2 ?_
  have hsplit := contMDiff_equivTangentBundleProd.comp
    (contMDiff_snd : ContMDiff (𝓘(ℝ).prod (I.prod J).tangent) (I.prod J).tangent ∞
      (Prod.snd : ℝ × TangentBundle (I.prod J) (M × N) → _))
  have hbase := (contMDiff_proj (TangentSpace (I.prod J))).comp
    (contMDiff_snd : ContMDiff (𝓘(ℝ).prod (I.prod J).tangent) (I.prod J).tangent ∞
      (Prod.snd : ℝ × TangentBundle (I.prod J) (M × N) → _))
  have hleft := (A.complexStructure.contMDiff_tangentEndomorphism.comp
    (contMDiff_fst.prodMk (contMDiff_fst.comp hbase))).clm_bundle_apply hsplit.fst
  have hright := (B.complexStructure.contMDiff_tangentEndomorphism.comp
    (contMDiff_fst.prodMk (contMDiff_snd.comp hbase))).clm_bundle_apply hsplit.snd
  exact contMDiff_equivTangentBundleProd_symm.comp (hleft.prodMk hright)

/-- The actual jointly smooth time-dependent block structure. -/
def splitComplexStructure :
    ContMDiffAlmostComplexStructureFamily (I.prod J) (M × N) 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff (splitEndomorphism A B) (splitEndomorphism_smooth A B)
    (fun _q v ↦ Prod.ext (A.complexStructure.tangentEndomorphism_apply_apply _ v.1)
      (B.complexStructure.tangentEndomorphism_apply_apply _ v.2))

theorem splitComplexStructure_apply (t : ℝ) (p : M × N) (v : TangentSpace (I.prod J) p) :
    (splitComplexStructure A B).tangentEndomorphism (t, p) v =
      (A.complexStructure.tangentEndomorphism (t, p.1) v.1,
        B.complexStructure.tangentEndomorphism (t, p.2) v.2) := by rfl

/-- Globally split strip data are constructed from any two compatible factor data. -/
def stripDataProduct : StripData (formA.prod formB) where
  hamiltonian := ⟨fun q ↦ A.hamiltonian (q.1, q.2.1) + B.hamiltonian (q.1, q.2.2),
    (A.hamiltonian.contMDiff.comp (contMDiff_fst.prodMk
      (contMDiff_fst.comp contMDiff_snd))).add
      (B.hamiltonian.contMDiff.comp (contMDiff_fst.prodMk
        (contMDiff_snd.comp contMDiff_snd)))⟩
  complexStructure := splitComplexStructure A B
  tame t p v hv := by
    rw [splitComplexStructure_apply, SmoothTwoForm.eval₂_prod]
    simp only [Manifold.tangentSpaceProdEquiv_apply]
    have hnonnegA : 0 ≤ formA.eval₂ p.1 v.1
        (A.complexStructure.tangentEndomorphism (t, p.1) v.1) := by
      by_cases h : v.1 = 0
      · simp [h]
      · exact (A.tame t p.1 v.1 h).le
    by_cases hB : v.2 = 0
    · have hA : v.1 ≠ 0 := fun h ↦ hv (Prod.ext h hB)
      have hpos := A.tame t p.1 v.1 hA
      simpa only [hB, map_zero, SmoothBundleForm.eval₂_zero_left, add_zero] using hpos
    · exact add_pos_of_nonneg_of_pos hnonnegA (B.tame t p.2 v.2 hB)
  invariant t p v w := by
    rw [splitComplexStructure_apply, splitComplexStructure_apply,
      SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
    simp only [Manifold.tangentSpaceProdEquiv_apply]
    rw [A.invariant, B.invariant]

theorem stripDataProduct_hamiltonian (t : ℝ) (p : M × N) :
    (stripDataProduct A B).hamiltonian (t, p) =
      A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2) := by rfl

theorem stripDataProduct_structure (t : ℝ) (p : M × N) (v : TangentSpace (I.prod J) p) :
    (stripDataProduct A B).complexStructure.tangentEndomorphism (t, p) v =
      (A.complexStructure.tangentEndomorphism (t, p.1) v.1,
        B.complexStructure.tangentEndomorphism (t, p.2) v.2) :=
  splitComplexStructure_apply A B t p v

end JainFirst.Floer.SplitProduct
