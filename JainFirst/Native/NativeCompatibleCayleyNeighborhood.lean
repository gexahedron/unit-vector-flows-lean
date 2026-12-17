module

public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Cayley.Basic
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import all TauCeti.Geometry.Symplectic.Manifold.Flat

/-! A uniform small compatible Cayley neighborhood over a compact physical base. -/

public noncomputable section

open Bundle Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)

local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "DualAt" x:max => (TangentSpace I x →L[ℝ] ℝ)
local notation "BilinAt" x:max => (TangentSpace I x →L[ℝ] DualAt x)
local notation "End" => (E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

private def cayleyDefectForm (x : M) (C : EndAt x) : BilinAt x :=
  let g := ((σ.flat x).flip.comp (J.toEndomorphism x)).flip
  g - (((g.comp C).flip).comp C).flip

private theorem cayleyDefectForm_apply (x : M) (C : EndAt x) (v w : TangentSpace I x) :
    cayleyDefectForm σ J x C v w =
      σ.eval₂ x v (J.toEndomorphism x w) - σ.eval₂ x (C v) (J.toEndomorphism x (C w)) := by
  simp [cayleyDefectForm]

section Along

variable {K HK N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace HK] {IN : ModelWithCorners ℝ K HK}
  [TopologicalSpace N] [ChartedSpace HK N] {x : N → M}

private theorem contMDiff_bilinearFlip_along {B : ∀ q, BilinAt (x q)}
    (h : ContMDiff IN (I.prod 𝓘(ℝ, Bilin)) ∞
      (fun q ↦ TotalSpace.mk' Bilin (E := fun z ↦ BilinAt z) (x q) (B q))) :
    ContMDiff IN (I.prod 𝓘(ℝ, Bilin)) ∞
      (fun q ↦ TotalSpace.mk' Bilin (E := fun z ↦ BilinAt z) (x q) (B q).flip) :=
  fun q ↦ contMDiffWithinAt_univ.1 (ContMDiffWithinAt.clm_bundle_flip
    (V₁ := TangentSpace I) (V₂ := TangentSpace I) (V₃ := Bundle.Trivial M ℝ) (b := x)
    (A := B) ((h q).contMDiffWithinAt))

private theorem contMDiff_cayleyDefectForm_along (hx : ContMDiff IN I ∞ x)
    {C : ∀ q, EndAt (x q)}
    (hC : ContMDiff IN (I.prod 𝓘(ℝ, End)) ∞
      (fun q ↦ TotalSpace.mk' End (E := fun z ↦ EndAt z) (x q) (C q))) :
    ContMDiff IN (I.prod 𝓘(ℝ, Bilin)) ∞
      (fun q ↦ TotalSpace.mk' Bilin (E := fun z ↦ BilinAt z) (x q)
        (cayleyDefectForm σ J (x q) (C q))) := by
  have hf := contMDiff_bilinearFlip_along (x := x) (σ.contMDiff_flat.comp hx)
  have hJ := J.toEndomorphism.contMDiff.comp hx
  have hJi := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I) (V₂ := TangentSpace I)
    (V₃ := fun z : M ↦ DualAt z) (F₁ := E) (F₂ := E) (F₃ := E →L[ℝ] ℝ)
    (b := x) hf hJ
  have hG := contMDiff_bilinearFlip_along (x := x) hJi
  have hGC := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I) (V₂ := TangentSpace I)
    (V₃ := fun z : M ↦ DualAt z) (F₁ := E) (F₂ := E) (F₃ := E →L[ℝ] ℝ)
    (b := x) hG hC
  have hB := contMDiff_bilinearFlip_along (x := x) hGC
  have hBC := ContMDiff.clm_bundle_comp (V₁ := TangentSpace I) (V₂ := TangentSpace I)
    (V₃ := fun z : M ↦ DualAt z) (F₁ := E) (F₂ := E) (F₃ := E →L[ℝ] ℝ)
    (b := x) hB hC
  exact hG.sub_sectionAlong (contMDiff_bilinearFlip_along (x := x) hBC)

end Along

variable [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
  {A B HB N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
  {IN : ModelWithCorners ℝ B HB} [TopologicalSpace N] [ChartedSpace HB N]

/-- A fixed small parameter ball puts a smooth family of actual compatible
directions in every required fibrewise Cayley ball over a compact set.
The family is zero at the reference parameter and uses the same form and
reference complex structure in every fibre. -/
theorem exists_nativeCompatibleCayleyNeighborhood
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    {x : N → M} (hx : ContMDiff IN I ∞ x) {K : Set N} (hK : IsCompact K)
    (C : ∀ p : N × A, EndAt (x p.1))
    (hC : ContMDiff (IN.prod 𝓘(ℝ, A)) (I.prod 𝓘(ℝ, End)) ∞
      (fun p ↦ TotalSpace.mk' End (E := fun z ↦ EndAt z) (x p.1) (C p)))
    (hZero : ∀ q, C (q, 0) = 0)
    (hCompat : ∀ p : N × A, (C p).toLinearMap ∈
      (hσ.symplecticFormAt (x p.1)).compatibleTangentSpace (J.almostComplexStructureAt (x p.1))) :
    ∃ r > (0 : ℝ), ∀ q ∈ K, ∀ a ∈ ball (0 : A) r,
      (C (q, a)).toLinearMap ∈
        (hσ.symplecticFormAt (x q)).compatibleCayleyBall (J.almostComplexStructureAt (x q)) := by
  let W : Set (TotalSpace Bilin (fun z : M ↦ BilinAt z)) := {p | ∀ v, v ≠ 0 → 0 < p.2 v v}
  have hW : IsOpen W := TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos
    (B := M) (F := E) (V := TangentSpace I)
  let R (p : N × A) := TotalSpace.mk' Bilin (E := fun z : M ↦ BilinAt z) (x p.1)
    (cayleyDefectForm σ J (x p.1) (C p))
  have hR : Continuous R := (contMDiff_cayleyDefectForm_along σ J (hx.comp contMDiff_fst) hC).continuous
  have hKW : K ×ˢ ({0} : Set A) ⊆ R ⁻¹' W := by
    rintro ⟨q, a⟩ h
    have ha : a = 0 := h.2
    subst a
    intro v hv
    change 0 < cayleyDefectForm σ J (x q) (C (q, 0)) v v
    rw [hZero, cayleyDefectForm_apply]
    simpa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using (hJ (x q)).tames v hv
  obtain ⟨U, B, _, hB, hKU, h0B, hUB⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hW.preimage hR) hKW
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (h0B rfl))
  refine ⟨r, hr, fun q hq a ha ↦ ?_⟩
  have hP := hUB (show (q, a) ∈ U ×ˢ B from ⟨hKU hq, hrB ha⟩)
  let f := hσ.symplecticFormAt (x q)
  let Jx := J.almostComplexStructureAt (x q)
  have hDir : (C (q, a)).toLinearMap ∈ Jx.tangentSpace :=
    SymplecticForm.compatibleTangentSpace_le_tangentSpace (hCompat (q, a))
  have hS := (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hDir).1 (hCompat (q, a))
  have hAnti := AlmostComplexStructure.mem_tangentSpace.1 hDir
  refine SymplecticForm.mem_compatibleCayleyBall.2
    ⟨SymplecticForm.mem_cayleyBall.2 ⟨eq_neg_iff_add_eq_zero.2 hAnti, fun v hv ↦ ?_⟩, hS⟩
  have hp : 0 < cayleyDefectForm σ J (x q) (C (q, a)) v v := hP v hv
  rw [cayleyDefectForm_apply, sub_pos] at hp
  simpa only [f, Jx, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe] using hp

end JainFirst.Native.Slice.Block.F3
