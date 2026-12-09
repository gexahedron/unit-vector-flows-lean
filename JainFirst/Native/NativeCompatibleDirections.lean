module

public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Smooth production of compatible directions on the actual tangent bundle

The skew-symmetrization uses the inverse flat map of the actual symplectic
form. Averaging with the reference complex structure puts every direction in
its compatible tangent space. The map is four times the identity on that
space, so prescribing a true compatible direction retains exact values.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)

local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "End" => (E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "JE" x:max => J.toEndomorphism x

/-- The sum with the negative symplectic adjoint, written without choosing
a trivialization. -/
def nativeSymplecticSkewSum (x : M) (A : EndAt x) : EndAt x :=
  (σ.flat x).inverse.comp (((σ.flat x).comp A) + ((σ.flat x).comp A).flip)

/-- The resulting compatible endomorphism in the actual tangent fibre. -/
def nativeCompatibleDirection (x : M) (A : EndAt x) : EndAt x :=
  let B := nativeSymplecticSkewSum σ x A
  B + (JE x).comp (B.comp (JE x))

variable [instFD : FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)

include hσ in
private theorem nativeSymplecticSkewSum_flat (x : M) (A : EndAt x) (v w : TangentSpace I x) :
    σ.flat x (nativeSymplecticSkewSum σ x A v) w =
      σ.flat x (A v) w + σ.flat x (A w) v := by
  simp only [nativeSymplecticSkewSum, ContinuousLinearMap.comp_apply]
  rw [(hσ.isInvertible_flat x).self_apply_inverse]
  simp

private theorem nativeSymplecticSkewSum_skew (x : M) (A : EndAt x) (v w : TangentSpace I x) :
    hσ.symplecticFormAt x (nativeSymplecticSkewSum σ x A v) w +
      hσ.symplecticFormAt x v (nativeSymplecticSkewSum σ x A w) = 0 := by
  have hx := (hσ.symplecticFormAt x).isAlt.neg_eq (nativeSymplecticSkewSum σ x A w) v
  simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ← SmoothTwoForm.flat_apply] at hx ⊢
  rw [← hx, nativeSymplecticSkewSum_flat σ hσ, nativeSymplecticSkewSum_flat σ hσ]
  ring

/-- The true output is an infinitesimal compatible deformation at the
specified reference structure. -/
theorem nativeCompatibleDirection_mem (hJ : σ.Invariant J) (x : M) (A : EndAt x) :
    (nativeCompatibleDirection σ J x A).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x) := by
  have hInv : (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x) := by
    apply (SymplecticForm.invariant_iff _ _).2
    intro v w
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using σ.invariant_iff.1 hJ x v w
  have h := hInv.add_mul_mul_mem_compatibleTangentSpace_of_skew
    (nativeSymplecticSkewSum_skew σ hσ x A)
  let B := nativeSymplecticSkewSum σ x A
  change (B.toLinearMap + (J.toEndomorphism x).toLinearMap * B.toLinearMap *
    (J.toEndomorphism x).toLinearMap) ∈ _
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using h

private theorem nativeSymplecticSkewSum_of_skew (x : M) (A : EndAt x)
    (hA : ∀ v w, hσ.symplecticFormAt x (A v) w + hσ.symplecticFormAt x v (A w) = 0) :
    nativeSymplecticSkewSum σ x A = (2 : ℝ) • A := by
  apply ContinuousLinearMap.ext
  intro v
  apply (hσ.isInvertible_flat x).injective
  apply ContinuousLinearMap.ext
  intro w
  have h₁ := hA v w
  have h₂ := (hσ.symplecticFormAt x).isAlt.neg_eq (A w) v
  simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ← SmoothTwoForm.flat_apply] at h₁ h₂
  rw [nativeSymplecticSkewSum_flat σ hσ]
  simp only [smul_apply, map_smul, smul_eq_mul]
  linarith

/-- Each compatible direction is retained up to the fixed factor four. -/
theorem nativeCompatibleDirection_of_mem (x : M) (A : EndAt x)
    (hA : A.toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) :
    nativeCompatibleDirection σ J x A = (4 : ℝ) • A := by
  obtain ⟨hAnti, hSkew⟩ := SymplecticForm.mem_compatibleTangentSpace.1 hA
  have he (v : TangentSpace I x) : (JE x) (A ((JE x) v)) = A v := by
    have hv := hAnti v
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] at hv
    rw [hv, map_neg, show (JE x) ((JE x) (A v)) = -A v from
      (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
        ContinuousLinearMap.coe_coe] using (J.almostComplexStructureAt x).apply_apply (A v)), neg_neg]
  rw [nativeCompatibleDirection, nativeSymplecticSkewSum_of_skew σ hσ x A hSkew]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul, he]
  module

section Joint

variable {K HK N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace HK] {IN : ModelWithCorners ℝ K HK}
  [TopologicalSpace N] [ChartedSpace HK N]
  {x : N → M} (hx : ContMDiff IN I ∞ x)

include instFD hσ hx in
/-- The same compatible projection reads smoothly along an arbitrary smooth
base map, including a Banach-parameter product. -/
theorem contMDiff_nativeCompatibleDirection_along
    {A : ∀ q : N, TangentSpace I (x q) →L[ℝ] TangentSpace I (x q)}
    (hA : ContMDiff IN (I.prod 𝓘(ℝ, End)) ∞
      (fun q ↦ TotalSpace.mk' End (E := fun z ↦ EndAt z) (x q) (A q))) :
    ContMDiff IN (I.prod 𝓘(ℝ, End)) ∞
      (fun q ↦ TotalSpace.mk' End (E := fun z ↦ EndAt z) (x q)
        (nativeCompatibleDirection σ J (x q) (A q))) := by
  have hFlat := σ.contMDiff_flat.comp hx
  have hInv := (σ.contMDiff_flat.clm_bundle_inverse hσ.isInvertible_flat).comp hx
  have hRaw := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I) (V₂ := TangentSpace I)
    (V₃ := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (b := x) hFlat hA
  have hFlip : ContMDiff IN (I.prod 𝓘(ℝ, Bilin)) ∞
      (fun q ↦ TotalSpace.mk' Bilin
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (x q)
        ((σ.flat (x q)).comp (A q)).flip) := by
    intro q
    rw [← contMDiffWithinAt_univ]
    exact ContMDiffWithinAt.clm_bundle_flip
      (V₁ := TangentSpace I) (V₂ := TangentSpace I) (V₃ := Bundle.Trivial M ℝ) (b := x)
      (F₁ := E) (F₂ := E) (F₃ := ℝ) (s := univ) (x := q)
      (A := fun y ↦ (σ.flat (x y)).comp (A y))
      ((hRaw q).contMDiffWithinAt)
  have hSkew := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I)
    (V₂ := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (V₃ := TangentSpace I) (b := x)
    (F₁ := E) (F₂ := E →L[ℝ] ℝ) (F₃ := E)
    hInv (hRaw.add_sectionAlong hFlip)
  have hJ := J.toEndomorphism.contMDiff.comp hx
  have hSkewJ := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I)
    (V₂ := TangentSpace I) (V₃ := TangentSpace I) (b := x) hSkew hJ
  exact hSkew.add_sectionAlong (ContMDiff.clm_bundle_comp (V₁ := TangentSpace I)
    (V₂ := TangentSpace I) (V₃ := TangentSpace I) (b := x) hJ hSkewJ)

end Joint

end JainFirst.Native.Slice.Block.F3
