module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
The ambient endomorphism acts as the physical almost complex structure on the
tangent image. Doubling its normal complement gives a square-root of minus
identity along the embedded image, as required by the regular-point theorem.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

section Double

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private def doubleEndomorphism (K : A →L[ℝ] A) : (A × A) →L[ℝ] (A × A) :=
  let N := ContinuousLinearMap.id ℝ A + K.comp K
  let fst := ContinuousLinearMap.fst ℝ A A
  let snd := ContinuousLinearMap.snd ℝ A A
  ((K.comp fst) - (N.comp snd)).prod ((K.comp snd) + (N.comp fst))

private theorem doubleEndomorphism_apply (K : A →L[ℝ] A) (v w : A) :
    doubleEndomorphism K (v, w) = (K v - (w + K (K w)), K w + (v + K (K v))) := by
  simp [doubleEndomorphism]

private theorem doubleEndomorphism_square (K : A →L[ℝ] A)
    (hK : ∀ v, K (K (K v)) = -K v) :
    (doubleEndomorphism K).comp (doubleEndomorphism K) =
      -ContinuousLinearMap.id ℝ (A × A) := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, w⟩
  simp only [ContinuousLinearMap.comp_apply, doubleEndomorphism_apply,
    neg_apply, ContinuousLinearMap.id_apply, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · simp only [map_sub, map_add, hK, map_neg]
    abel
  · simp only [map_sub, map_add, hK, map_neg]
    abel

private theorem contDiff_doubleEndomorphism [FiniteDimensional ℝ A] :
    ContDiff ℝ ∞ (doubleEndomorphism : (A →L[ℝ] A) → (A × A) →L[ℝ] (A × A)) := by
  refine contDiffOn_univ.1 (contDiffOn_clm_apply.2 ?_)
  rintro ⟨v, w⟩
  have hv : ContDiff ℝ ∞ (fun K : A →L[ℝ] A ↦ K v) :=
    (ContinuousLinearMap.apply ℝ A v).contDiff
  have hw : ContDiff ℝ ∞ (fun K : A →L[ℝ] A ↦ K w) :=
    (ContinuousLinearMap.apply ℝ A w).contDiff
  have h := (hv.sub ((contDiff_const (c := w)).add (contDiff_id.clm_apply hw))).prodMk
    (hw.add ((contDiff_const (c := v)).add (contDiff_id.clm_apply hv)))
  simpa only [doubleEndomorphism_apply, id_eq] using h.contDiffOn

end Double

section Embedded

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- A compact embedded target with a smooth retraction has a genuine globally
smooth doubled-ambient extension. It squares to minus identity on the actual
embedded target and agrees with the native structure on physical tangents. -/
theorem exists_doubledAmbient_almostComplex (i : M → A) (r : A → M)
    (J : JType) {U : Set A} (hU : IsOpen U)
    (hi : ContMDiff I Iₐ ∞ i) (hr : ContMDiffOn Iₐ I ∞ r U)
    (hiU : MapsTo i univ U) (hleft : LeftInverse r i) :
    ∃ B : ℝ × (A × A) → (A × A) →L[ℝ] (A × A),
      ContDiff ℝ ∞ B ∧
      (∀ t x, (B (t, (i x, 0))).comp (B (t, (i x, 0))) =
        -ContinuousLinearMap.id ℝ (A × A)) ∧
      ∀ t x (v : TangentSpace I x),
        B (t, (i x, 0)) (mfderiv I Iₐ i x v, 0) =
          (mfderiv I Iₐ i x (J.tangentEndomorphism (t, x) v), 0) := by
  let C := spatialAmbientStructure i r J
  have hC := contDiffOn_spatialAmbientStructure i r J hU hi hr
  have hi_compact : IsCompact (range i) := isCompact_range hi.continuous
  obtain ⟨χ, hχ, _, hχone, _, hχU⟩ :=
    hi_compact.exists_contDiff_cutoff_eventuallyEq_one hU (by rintro _ ⟨x, rfl⟩; exact hiU trivial)
  let G (q : ℝ × A) := χ q.2
  have hG : tsupport G ⊆ (univ : Set ℝ) ×ˢ U := by
    have h := (continuous_snd : Continuous (Prod.snd : ℝ × A → A)).closure_preimage_subset
      (support χ)
    exact h.trans fun q hq ↦ ⟨mem_univ _, hχU hq⟩
  let K (q : ℝ × A) := G q • C q
  have hK : ContDiff ℝ ∞ K :=
    hC.contDiff_smul_of_tsupport_subset (isOpen_univ.prod hU)
      (hχ.comp contDiff_snd).contDiffOn hG
  have hKC (t : ℝ) (x : M) : K (t, i x) = C (t, i x) := by
    change χ (i x) • C (t, i x) = _
    rw [(hχone _ (mem_range_self x)).self_of_nhds, one_smul]
  let B (q : ℝ × (A × A)) := doubleEndomorphism (K (q.1, q.2.1))
  have hT (t : ℝ) (x : M) (v : TangentSpace I x) :
      C (t, i x) (mfderiv I Iₐ i x v) =
        mfderiv I Iₐ i x (J.tangentEndomorphism (t, x) v) :=
    spatialAmbientStructure_apply_inclusion i r J hU hi hr hiU hleft t x v
  have hCimage (t : ℝ) (x : M) (w : A) :
      ∃ v : TangentSpace I x, C (t, i x) w = mfderiv I Iₐ i x v := by
    let a : E :=
      J.tangentEndomorphism (t, r (i x)) (mfderiv Iₐ I r (i x) w)
    refine ⟨a, ?_⟩
    exact congrArg (fun y : M ↦ mfderiv I Iₐ i y a) (hleft x)
  refine ⟨B, contDiff_doubleEndomorphism.comp
    (hK.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))), ?_, ?_⟩
  · intro t x
    change (doubleEndomorphism (K (t, i x))).comp (doubleEndomorphism (K (t, i x))) = _
    rw [hKC]
    refine doubleEndomorphism_square _ fun w ↦ ?_
    obtain ⟨v, hv⟩ := hCimage t x w
    rw [hv, hT, hT, J.tangentEndomorphism_apply_apply, map_neg]
  · intro t x v
    change doubleEndomorphism (K (t, i x)) (mfderiv I Iₐ i x v, 0) = _
    rw [hKC, doubleEndomorphism_apply]
    simp only [map_zero, add_zero, sub_zero, hT, J.tangentEndomorphism_apply_apply, map_neg,
      add_neg_cancel]

end Embedded

end JainFirst.Floer.V4
