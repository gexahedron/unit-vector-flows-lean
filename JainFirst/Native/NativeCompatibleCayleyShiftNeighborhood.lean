module

public import JainFirst.Native.NativeCompatibleCayleyNeighborhood
import all JainFirst.Native.NativeCompatibleCayleyNeighborhood

/-! A uniform Cayley neighborhood around any valid compatible section. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)

local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "DualAt" x:max => (TangentSpace I x →L[ℝ] ℝ)
local notation "BilinAt" x:max => (TangentSpace I x →L[ℝ] DualAt x)
local notation "End" => (E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

variable [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
  {A B HB N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
  {IN : ModelWithCorners ℝ B HB} [TopologicalSpace N] [ChartedSpace HB N]

/-- A fixed small parameter ball puts a smooth family of actual compatible
directions in every required fibrewise Cayley ball over a compact set.
The family starts at any valid coefficient in every fibre over the compact set. -/
theorem exists_nativeCompatibleCayleyNeighborhood_at_valid_base
    {x : N → M} (hx : ContMDiff IN I ∞ x) {K : Set N} (hK : IsCompact K)
    (C : ∀ p : N × A, EndAt (x p.1))
    (hC : ContMDiff (IN.prod 𝓘(ℝ, A)) (I.prod 𝓘(ℝ, End)) ∞
      (fun p ↦ TotalSpace.mk' End (E := fun z ↦ EndAt z) (x p.1) (C p)))
    (hBase : ∀ q ∈ K, (C (q, 0)).toLinearMap ∈
      (hσ.symplecticFormAt (x q)).compatibleCayleyBall (J.almostComplexStructureAt (x q)))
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
    rw [cayleyDefectForm_apply, sub_pos]
    have hpos := (SymplecticForm.mem_cayleyBall.1
      (SymplecticForm.mem_compatibleCayleyBall.1 (hBase q h.1)).1).2 v hv
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using hpos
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
