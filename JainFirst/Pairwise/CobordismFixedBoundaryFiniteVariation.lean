module

public import JainFirst.Pairwise.CobordismFixedBoundarySupportedVariation
public import JainFirst.Native.BlockF3BundleExp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import all TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Jointly smooth finite native compatible perturbations

The parameter is one finite real vector. It acts through the exact sum
of the specified geometric tangent fields at the literal native time and
target point. Fibrewise bundle exponentiation then gives a single joint
smooth family, not a collection of unrelated paths. Each field is
required to be supported in the same explicitly supplied set.
-/

public noncomputable section

open Bundle Filter Function Manifold NormedSpace Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4
open JainFirst.Native.Slice.Block.F3 (bundleSectionExp bundleSectionExp_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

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

variable {n : ℕ}
local notation "Params" => (Fin n → ℝ)
local notation "PT" => (Params × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Params)
local notation "Iₚₜ" => ModelWithCorners.prod Iₚ (𝓘(ℝ))
local notation "Iₚₜₘ" => ModelWithCorners.prod Iₚₜ I
local notation "VAt" q:max => verticalTangentBundle I M Iₚₜ PT q
local notation "Fields" => Cₛ^∞⟮Iₚₜₘ; End, fun q : PT × M ↦ VAt q →L[ℝ] VAt q⟯

/-- The measured linear sum of the actual finite supported fibre fields. -/
def cobordismFixedBoundary_finiteDirection (Y : Fin n → Field) (q : Time) : Params →L[ℝ] End :=
  ∑ j, ((ContinuousLinearMap.proj j : Params →L[ℝ] ℝ).smulRight (show End from Y j q))

omit [FiniteDimensional ℝ E] in
@[simp] theorem cobordismFixedBoundary_finiteDirection_apply (Y : Fin n → Field) (q : Time) (a : Params) :
    cobordismFixedBoundary_finiteDirection Y q a = ∑ j, a j • (show End from Y j q) := by
  simp [cobordismFixedBoundary_finiteDirection]

@[instance_reducible]
local instance finiteVariationVerticalNorm (q : PT × M) : NormedAddCommGroup (VAt q) := by
  let N : NormedAddCommGroup E := inferInstance
  exact { toNorm := N.toNorm
          toAddCommGroup := inferInstanceAs (AddCommGroup (VAt q))
          toMetricSpace := N.toMetricSpace.replaceTopology (by rfl)
          dist_eq := N.dist_eq }

local instance finiteVariationVerticalSpace (q : PT × M) : NormedSpace ℝ (VAt q) :=
  inferInstanceAs (NormedSpace ℝ E)

local instance finiteVariationVerticalFinite (q : PT × M) : FiniteDimensional ℝ (VAt q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local instance finiteVariationVerticalBundle : FiberBundle E (verticalTangentBundle I M Iₚₜ PT) :=
  FiberBundle.pullback (ContMDiffMap.snd : C^∞⟮Iₚₜₘ, PT × M; I, M⟯)

local instance finiteVariationVerticalVector : VectorBundle ℝ E (verticalTangentBundle I M Iₚₜ PT) :=
  VectorBundle.pullback (𝕜 := ℝ) (F := E) (E := TangentSpace I)
    (ContMDiffMap.snd : C^∞⟮Iₚₜₘ, PT × M; I, M⟯)

local instance finiteVariationVerticalSmooth :
    ContMDiffVectorBundle ∞ E (verticalTangentBundle I M Iₚₜ PT) Iₚₜₘ :=
  ContMDiffVectorBundle.pullback E (TangentSpace I) Iₚₜₘ
    (ContMDiffMap.snd : C^∞⟮Iₚₜₘ, PT × M; I, M⟯)

local instance finiteVariationHomSmooth :
    ContMDiffVectorBundle ∞ End (fun q : PT × M ↦ VAt q →L[ℝ] VAt q) Iₚₜₘ :=
  ContMDiffVectorBundle.continuousLinearMap

private def finiteVariationLiftField (Y : Field) : Fields := by
  let g : C^∞⟮Iₚₜₘ, PT × M; Iₜ, Time⟯ :=
    ⟨fun q ↦ (q.1.2, q.2), (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd⟩
  let s : ∀ q : PT × M, VAt q →L[ℝ] VAt q := fun q ↦ Y (g q)
  have hY : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun p : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) p.2 (Y p)) :=
    (Pullback.contMDiff_hom_section_iff (ContMDiffMap.snd : C^∞⟮Iₜ, Time; I, M⟯) contMDiff_snd _).1
      Y.contMDiff
  exact ⟨s, (Pullback.contMDiff_hom_section_iff
    (ContMDiffMap.snd : C^∞⟮Iₚₜₘ, PT × M; I, M⟯) contMDiff_snd s).2 (hY.comp g.contMDiff)⟩

private def finiteVariationScaled (Y : Fin n → Field) (j : Fin n) : Fields := by
  let c : C^∞⟮Iₚₜₘ, PT × M; ℝ⟯ := ⟨fun q ↦ q.1.1 j,
    ((ContinuousLinearMap.proj j : Params →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_fst.comp contMDiff_fst))⟩
  exact ContMDiffSection.smulLinearMap (F := End) (V := fun q : PT × M ↦ VAt q →L[ℝ] VAt q)
    c (finiteVariationLiftField (n := n) (Y j))

private def finiteVariationField (Y : Fin n → Field) : Fields := ∑ j, finiteVariationScaled Y j

omit [FiniteDimensional ℝ E] in
private theorem finiteVariationField_apply (Y : Fin n → Field) (a : Params) (q : Time) :
    (show End from finiteVariationField Y ((a, q.1), q.2)) = cobordismFixedBoundary_finiteDirection Y q a := by
  classical
  rw [cobordismFixedBoundary_finiteDirection_apply, finiteVariationField]
  have h (s : Finset (Fin n)) : (show End from (∑ j ∈ s, finiteVariationScaled Y j) ((a, q.1), q.2)) =
      ∑ j ∈ s, a j • (show End from Y j q) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ContMDiffSection.coe_add, Pi.add_apply]
      exact congrArg (fun A : End ↦ (a j • (show End from Y j q)) + A) ih
  exact h Finset.univ

private theorem finiteVariation_hasFDerivAt_tangentSum (J : AlmostComplexStructure E)
    (A : Params →L[ℝ] End) (hA : ∀ a, (A a).toLinearMap ∈ J.tangentSpace) :
    HasFDerivAt (fun a ↦ LinearMap.toContinuousLinearMap (J.tangentPath (A a) 1).toLinearMap) A 0 := by
  let F (a : Params) : End := LinearMap.toContinuousLinearMap (J.tangentPath (A a) 1).toLinearMap
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (fun _ ↦
    AlmostComplexStructure.contMDiffAt_tangentPath (J := fun _ ↦ J) (Y := fun a ↦ A a)
      (τ := fun _ ↦ 1) contMDiffAt_const A.contDiff.contMDiff.contMDiffAt contMDiffAt_const)
  have hD := (hF.differentiable (by simp) 0).hasFDerivAt
  have hD' : fderiv ℝ F 0 = A := by
    ext1 a
    have hl : HasDerivAt (fun t : ℝ ↦ t • a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
    have hD₀ : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • a) := by
      simpa only [zero_smul] using hD
    have hc := hD₀.comp_hasDerivAt 0 hl
    have he (t : ℝ) : F (t • a) = LinearMap.toContinuousLinearMap (J.tangentPath (A a) t).toLinearMap := by
      simp only [F, map_smul, AlmostComplexStructure.toContinuousLinearMap_tangentPath, one_smul,
        mul_smul_comm]
      rw [smul_comm (2⁻¹ : ℝ) t]
    have ht := (AlmostComplexStructure.hasDerivAt_tangentPath (hA a)).congr_of_eventuallyEq
      (Eventually.of_forall he)
    exact hc.unique ht
  rw [hD'] at hD
  exact hD

/-- One finite vector genuinely and jointly deforms the actual native
structure. Outside the given common support the entire family is frozen,
and the Fréchet derivative in the finite real parameter is exactly the
specified sum of the true compatible tangent fields. -/
theorem exists_cobordismFixedBoundary_supportedFiniteCompatibleVariation
    {form : SmoothTwoForm I M} (hform : form.IsNondegenerate) (A : StripData form)
    (Y : Fin n → Field) {K : Set (ℝ × M)} (hK : ∀ j, (Y j).tsupport ⊆ K)
    (hY : ∀ j (q : Time), (Y j q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q)) :
    ∃ B : Params → StripData form, (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ K) →
        (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
      ∀ q : Time, HasFDerivAt (fun a ↦ (show End from (B a).complexStructure.tangentEndomorphism q))
        (cobordismFixedBoundary_finiteDirection Y q) 0 := by
  let projTime : C^∞⟮Iₚₜ, PT; 𝓘(ℝ), ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  let J := A.complexStructure.comp projTime
  let X := finiteVariationField Y
  let gen : Fields := (2⁻¹ : ℝ) • J.toEndomorphism.clmComp X
  let F' : Fields := (bundleSectionExp gen).clmComp (J.toEndomorphism.clmComp (bundleSectionExp (-gen)))
  have hF (q : PT × M) : F' q = LinearMap.toContinuousLinearMap
      ((J.almostComplexStructureAt q).tangentPath (X q) 1).toLinearMap := by
    have he : LinearMap.toContinuousLinearMap (J.almostComplexStructureAt q).toLinearMap = J.toEndomorphism q := by
      rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap,
        ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap]
    have hp := ((J.almostComplexStructureAt q).toContinuousLinearMap_tangentPath (X q) 1).symm
    rw [one_smul, he] at hp
    simp only [F', bundleSectionExp_apply, ContMDiffSection.clmComp_apply, ContMDiffSection.coe_smul,
      ContMDiffSection.coe_neg, Pi.smul_apply, Pi.neg_apply, gen]
    exact hp
  let J' : ContMDiffAlmostComplexStructureFamily I M Iₚₜ PT ⊤ :=
    { toEndomorphism := F'
      square_neg := fun q ↦ by
        change (F' q).comp (F' q) = _
        rw [hF]
        exact ((J.almostComplexStructureAt q).tangentPath (X q) 1).toContinuousLinearMap_mul_self }
  let qAt (a : Params) (q : Time) : PT × M := ((a, q.1), q.2)
  let J₀ (q : Time) : AlmostComplexStructure E := show AlmostComplexStructure E from
    A.complexStructure.almostComplexStructureAt q
  have hj (a : Params) (q : Time) : (show End from J'.tangentEndomorphism (qAt a q)) =
      LinearMap.toContinuousLinearMap ((J₀ q).tangentPath (cobordismFixedBoundary_finiteDirection Y q a) 1).toLinearMap := by
    have he := hF (qAt a q)
    change (show End from F' (qAt a q)) = _
    refine he.trans ?_
    have hd := finiteVariationField_apply Y a q
    change LinearMap.toContinuousLinearMap ((J₀ q).tangentPath (show End from X (qAt a q)) 1).toLinearMap = _
    rw [hd]
  let ω₀ (q : Time) : SymplecticForm E := show SymplecticForm E from hform.symplecticFormAt q.2
  have hω (q : Time) (v w : E) : (ω₀ q) v w = (form.eval₂ q.2 v w : ℝ) :=
    hform.symplecticFormAt_apply q.2 v w
  have hRead (q : Time) (v : E) : J₀ q v = (A.complexStructure.tangentEndomorphism q v : E) := rfl
  have hComp (q : Time) : (ω₀ q).Compatible (J₀ q) := by
    apply SymplecticForm.Compatible.of_tames
    · apply ((ω₀ q).invariant_iff (J₀ q)).2
      intro v w
      simpa only [hω, hRead] using A.invariant q.1 q.2 v w
    · intro v hv
      simpa only [hω, hRead] using A.tame q.1 q.2 v hv
  have hDir (a : Params) (q : Time) : (cobordismFixedBoundary_finiteDirection Y q a).toLinearMap ∈
      (ω₀ q).compatibleTangentSpace (J₀ q) := by
    rw [cobordismFixedBoundary_finiteDirection_apply, ContinuousLinearMap.toLinearMap_sum]
    refine Submodule.sum_mem _ (fun j _ ↦ ?_)
    rw [ContinuousLinearMap.toLinearMap_smul]
    exact Submodule.smul_mem _ _ (hY j q)
  let incl (a : Params) : C^∞⟮𝓘(ℝ), ℝ; Iₚₜ, PT⟯ := ⟨fun t ↦ (a, t), contMDiff_const.prodMk contMDiff_id⟩
  let JB (a : Params) : JType := J'.comp (incl a)
  have hJB (a : Params) (q : Time) (v : E) : ((JB a).tangentEndomorphism q v : E) =
      (J₀ q).tangentPath (cobordismFixedBoundary_finiteDirection Y q a) 1 v :=
    DFunLike.congr_fun (hj a q) v
  let B (a : Params) : StripData form :=
    { hamiltonian := A.hamiltonian
      complexStructure := JB a
      tame := fun t x v hv ↦ by
        change (0 : ℝ) < (form.eval₂ x v ((JB a).tangentEndomorphism (t, x) v) : ℝ)
        rw [← hω (t, x) v, hJB]
        exact ((hComp (t, x)).tangentPath (hDir a (t, x)) 1).tames v hv
      invariant := fun t x v w ↦ by
        rw [← hω (t, x), ← hω (t, x), hJB, hJB]
        exact ((hComp (t, x)).tangentPath (hDir a (t, x)) 1).invariant_apply v w }
  refine ⟨B, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · have hq : ContMDiff (ModelWithCorners.prod Iₚ Iₜ) Iₚₜₘ ∞ (fun r : Params × Time ↦ qAt r.1 r.2) :=
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    exact J'.contMDiff_tangentEndomorphism.comp hq
  · intro a q h
    have hZ : cobordismFixedBoundary_finiteDirection Y q a = 0 := by
      rcases h with ha | hq
      · rw [ha, map_zero]
      · rw [cobordismFixedBoundary_finiteDirection_apply]
        apply Finset.sum_eq_zero
        intro j _
        have hz : (show End from Y j q) = 0 := (Y j).eq_zero_of_notMem_tsupport (fun h ↦ hq (hK j h))
        rw [hz, smul_zero]
    have hJz : (J₀ q).tangentPath (cobordismFixedBoundary_finiteDirection Y q a) 1 = J₀ q := by
      rw [hZ]
      apply AlmostComplexStructure.toLinearMap_injective
      have he := (J₀ q).toContinuousLinearMap_tangentPath (0 : End) 1
      simp only [mul_zero, smul_zero, neg_zero, exp_zero, one_mul, mul_one] at he
      exact congrArg ContinuousLinearMap.toLinearMap he
    ext v
    let v₀ : E := v
    exact (hJB a q v₀).trans ((congrArg (fun Jx : AlmostComplexStructure E ↦ Jx v₀) hJz).trans (hRead q v₀))
  · intro q
    have he (a : Params) : (show End from (B a).complexStructure.tangentEndomorphism q) =
        LinearMap.toContinuousLinearMap ((J₀ q).tangentPath (cobordismFixedBoundary_finiteDirection Y q a) 1).toLinearMap :=
      hj a q
    simp only [he]
    exact finiteVariation_hasFDerivAt_tangentSum (J₀ q) _ (fun a ↦
      SymplecticForm.compatibleTangentSpace_le_tangentSpace (hDir a q))

end JainFirst.Pairwise
