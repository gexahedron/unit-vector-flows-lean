module

public import JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.StripRegularPoints
import all JainFirst.StripRegularitySlice
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Free regular point density on a compact strip image

The ordinary regular-point theorem only needs the globally smooth
doubled ambient coefficient to square to minus the identity along the
strip image. A cutoff on that compact image, not on the entire cylindrical
target, gives the required coefficient without compactifying or changing
the native Floer equation.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

section Double

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private def fixedBoundaryDoubleEndomorphism (K : A →L[ℝ] A) : (A × A) →L[ℝ] (A × A) :=
  let N := ContinuousLinearMap.id ℝ A + K.comp K
  let fst := ContinuousLinearMap.fst ℝ A A
  let snd := ContinuousLinearMap.snd ℝ A A
  ((K.comp fst) - (N.comp snd)).prod ((K.comp snd) + (N.comp fst))

private theorem fixedBoundaryDoubleEndomorphism_apply (K : A →L[ℝ] A) (v w : A) :
    fixedBoundaryDoubleEndomorphism K (v, w) = (K v - (w + K (K w)), K w + (v + K (K v))) := by
  simp [fixedBoundaryDoubleEndomorphism]

private theorem fixedBoundaryDoubleEndomorphism_square (K : A →L[ℝ] A)
    (hK : ∀ v, K (K (K v)) = -K v) :
    (fixedBoundaryDoubleEndomorphism K).comp (fixedBoundaryDoubleEndomorphism K) =
      -ContinuousLinearMap.id ℝ (A × A) := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, w⟩
  simp only [ContinuousLinearMap.comp_apply, fixedBoundaryDoubleEndomorphism_apply,
    neg_apply, ContinuousLinearMap.id_apply, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · simp only [map_sub, map_add, hK, map_neg]
    abel
  · simp only [map_sub, map_add, hK, map_neg]
    abel

private theorem contDiff_fixedBoundaryDoubleEndomorphism [FiniteDimensional ℝ A] :
    ContDiff ℝ ∞ (fixedBoundaryDoubleEndomorphism : (A →L[ℝ] A) → (A × A) →L[ℝ] (A × A)) := by
  refine contDiffOn_univ.1 (contDiffOn_clm_apply.2 ?_)
  rintro ⟨v, w⟩
  have hv : ContDiff ℝ ∞ (fun K : A →L[ℝ] A ↦ K v) :=
    (ContinuousLinearMap.apply ℝ A v).contDiff
  have hw : ContDiff ℝ ∞ (fun K : A →L[ℝ] A ↦ K w) :=
    (ContinuousLinearMap.apply ℝ A w).contDiff
  have h := (hv.sub ((contDiff_const (c := w)).add (contDiff_id.clm_apply hw))).prodMk
    (hw.add ((contDiff_const (c := v)).add (contDiff_id.clm_apply hv)))
  simpa only [fixedBoundaryDoubleEndomorphism_apply, id_eq] using h.contDiffOn

end Double

section Embedded

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- The doubled coefficient only needs to agree on the specified compact target set. -/
private theorem exists_fixedBoundaryDoubledAmbient_almostComplex (i : M → A) (r : A → M)
    (J : JType) {U : Set A} (hU : IsOpen U)
    (hi : ContMDiff I Iₐ ∞ i) (hr : ContMDiffOn Iₐ I ∞ r U)
    (hiU : MapsTo i univ U) (hleft : LeftInverse r i)
    {K₀ : Set M} (hK₀ : IsCompact K₀) :
    ∃ B : ℝ × (A × A) → (A × A) →L[ℝ] (A × A),
      ContDiff ℝ ∞ B ∧
      (∀ t x, x ∈ K₀ → (B (t, (i x, 0))).comp (B (t, (i x, 0))) =
        -ContinuousLinearMap.id ℝ (A × A)) ∧
      ∀ t x, x ∈ K₀ → ∀ v : TangentSpace I x,
        B (t, (i x, 0)) (mfderiv I Iₐ i x v, 0) =
          (mfderiv I Iₐ i x (J.tangentEndomorphism (t, x) v), 0) := by
  let C := spatialAmbientStructure i r J
  have hC := contDiffOn_spatialAmbientStructure i r J hU hi hr
  have hi_compact : IsCompact (i '' K₀) := hK₀.image hi.continuous
  obtain ⟨χ, hχ, _, hχone, _, hχU⟩ :=
    hi_compact.exists_contDiff_cutoff_eventuallyEq_one hU (by rintro _ ⟨x, _, rfl⟩; exact hiU trivial)
  let G (q : ℝ × A) := χ q.2
  have hG : tsupport G ⊆ (univ : Set ℝ) ×ˢ U := by
    have h := (continuous_snd : Continuous (Prod.snd : ℝ × A → A)).closure_preimage_subset
      (support χ)
    exact h.trans fun q hq ↦ ⟨mem_univ _, hχU hq⟩
  let K (q : ℝ × A) := G q • C q
  have hK : ContDiff ℝ ∞ K :=
    hC.contDiff_smul_of_tsupport_subset (isOpen_univ.prod hU)
      (hχ.comp contDiff_snd).contDiffOn hG
  have hKC (t : ℝ) (x : M) (hx : x ∈ K₀) : K (t, i x) = C (t, i x) := by
    change χ (i x) • C (t, i x) = _
    rw [(hχone _ ⟨x, hx, rfl⟩).self_of_nhds, one_smul]
  let B (q : ℝ × (A × A)) := fixedBoundaryDoubleEndomorphism (K (q.1, q.2.1))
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
  refine ⟨B, contDiff_fixedBoundaryDoubleEndomorphism.comp
    (hK.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))), ?_, ?_⟩
  · intro t x hx
    change (fixedBoundaryDoubleEndomorphism (K (t, i x))).comp (fixedBoundaryDoubleEndomorphism (K (t, i x))) = _
    rw [hKC t x hx]
    refine fixedBoundaryDoubleEndomorphism_square _ fun w ↦ ?_
    obtain ⟨v, hv⟩ := hCimage t x w
    rw [hv, hT, hT, J.tangentEndomorphism_apply_apply, map_neg]
  · intro t x hx v
    change fixedBoundaryDoubleEndomorphism (K (t, i x)) (mfderiv I Iₐ i x v, 0) = _
    rw [hKC t x hx, fixedBoundaryDoubleEndomorphism_apply]
    simp only [map_zero, add_zero, sub_zero, hT, J.tangentEndomorphism_apply_apply, map_neg,
      add_neg_cancel]

end Embedded

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "T" => Icc (0 : ℝ) 1
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

variable {A : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Hₐ" => 𝓘(ℝ, A)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- An embedded actual strip with compact image has dense intrinsic
regular points in the real open strip, even on a noncompact target. -/
theorem cobordismFixedBoundary_intrinsicStripRegularPoints_open_dense_on_compactImage
    (i : M → A) (r : A → M) (J : JType) (σ : SymplecticForm (A × A))
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I Hₐ ∞ i)
    (hr : ContMDiffOn Hₐ I ∞ r U) (hiU : MapsTo i univ U) (hleft : LeftInverse r i)
    {K : Set M} (hK : IsCompact K) {v : ℝ × ℝ → M} {xm xp : M}
    (hvK : MapsTo v S₀ K) (hv : ContMDiffOn Hₛ I 2 v S₀)
    (hm : Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 xm))
    (hp : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 xp))
    (hCR : ∀ z ∈ S₀, mfderiv Hₛ I v z e₁ +
      J.tangentEndomorphism (z.2, v z) (mfderiv Hₛ I v z e₂) = 0)
    (hNon : ∃ z ∈ S₀, mfderiv Hₛ I v z e₁ ≠ 0) :
    IsOpen (intrinsicStripRegularPoints (I := I) v xm xp) ∧
      S₀ ⊆ closure (intrinsicStripRegularPoints (I := I) v xm xp) := by
  obtain ⟨B, hB, hBsq, hBtan⟩ := exists_fixedBoundaryDoubledAmbient_almostComplex i r J hU hi hr hiU hleft hK
  let f (z : ℝ × ℝ) : A × A := (i (v z), 0)
  let fm (_ : ℝ) : A × A := (i xm, 0)
  let fp (_ : ℝ) : A × A := (i xp, 0)
  let J' (t : ℝ) (x : A × A) := B (t, x)
  have hO : IsOpen S₀ := isOpen_univ.prod isOpen_Ioo
  have hh : ContDiffOn ℝ 2 (i ∘ v) S₀ :=
    ((hi.of_le (by simp)).comp_contMDiffOn hv).contDiffOn
  have hf : ContDiffOn ℝ 2 f S₀ := hh.prodMk contDiffOn_const
  have hdf (z : ℝ × ℝ) (hz : z ∈ S₀) (w : ℝ × ℝ) :
      fderiv ℝ f z w =
        (mfderiv I Hₐ i (v z) (mfderiv Hₛ I v z w), 0) := by
    have hd := mfderiv_comp z (hi.mdifferentiableAt (by simp))
      ((hv.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have hf' := ((hh.contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by norm_num)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : A) z)
    rw [show fderiv ℝ f z = _ from hf'.fderiv]
    exact Prod.ext (DFunLike.congr_fun hd w) (rfl)
  have hdi (x : M) : Injective (mfderiv I Hₐ i x) := by
    have hmem := hiU (mem_univ x)
    have hcomp := mfderiv_comp x
      (((hr _ hmem).contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [show r ∘ i = id from funext hleft, mfderiv_id] at hcomp
    intro a b hab
    have he := congrArg (mfderiv Hₐ I r (i x)) hab
    exact (DFunLike.congr_fun hcomp a).trans (he.trans (DFunLike.congr_fun hcomp b).symm)
  have hzero (z : ℝ × ℝ) (hz : z ∈ S₀) :
      fderiv ℝ f z e₁ = 0 ↔ mfderiv Hₛ I v z e₁ = 0 := by
    rw [hdf z hz]
    constructor
    · intro h
      have h' := congrArg Prod.fst h
      exact hdi _ (h'.trans (map_zero _).symm)
    · intro h
      simp [h]
  have hlim (m : M) (l : Filter ℝ) (hl : Tendsto v (l ×ˢ 𝓟 T) (𝓝 m)) :
      TendstoUniformlyOn (fun s t ↦ f (s, t)) (fun _ ↦ (i m, 0)) l (Ioo (0 : ℝ) 1) := by
    have hs : Tendsto f (l ×ˢ 𝓟 T) (𝓝 (i m, 0)) :=
      ((hi.continuous.prodMk (continuous_const (y := (0 : A)))).tendsto m).comp hl
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    apply (eventually_prod_principal_iff.1 (Metric.tendsto_nhds.1 hs ε hε)).mono
    intro s h t ht
    exact dist_comm (i m, 0) (f (s, t)) ▸ h t (Ioo_subset_Icc_self ht)
  have hmf := hlim xm atBot hm
  have hpf := hlim xp atTop hp
  have hF (z : ℝ × ℝ) (hz : z ∈ S₀) :
      σ.floerOperator (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) f z = 0 := by
    simp only [SymplecticForm.floerOperator_def, SymplecticForm.hamiltonianVectorField_const,
      Pi.zero_apply, sub_zero, stdComplexLineReal_eq, stdComplexLineImag_eq, hdf z hz]
    change _ + B (z.2, (i (v z), 0)) _ = _
    rw [hBtan z.2 (v z) (hvK hz)]
    have he := congrArg (mfderiv I Hₐ i (v z)) (hCR z hz)
    rw [map_add, map_zero] at he
    exact Prod.ext he (add_zero _)
  obtain ⟨z, hz, hzne⟩ := hNon
  have hnon : ∃ z ∈ S₀, fderiv ℝ f z stdComplexLineReal ≠ 0 :=
    ⟨z, hz, by rw [stdComplexLineReal_eq]; exact (hzero z hz).not.mpr hzne⟩
  have hJc : ContDiff ℝ 1 (fun p : ℝ × (A × A) ↦ J' p.1 p.2) := hB.of_le (by simp)
  have hHc : ContDiff ℝ 2 (uncurry (fun (_ : ℝ) (_ : A × A) ↦ (0 : ℝ))) := contDiff_const
  have hd := UREG.subset_closure_inter_regularPoints isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected hJc (fun z hz ↦ hBsq z.2 (v z) (hvK hz)) hHc
    hf hF hnon (continuousOn_const (c := fm 0)) (continuousOn_const (c := fp 0))
    (fun _ ht ↦ hmf.tendsto_at ht) (fun _ ht ↦ hpf.tendsto_at ht)
  have hOpen := UREG.isOpen_univ_prod_inter_regularPoints isOpen_Ioo (hf.of_le one_le_two)
    (continuousOn_const (c := fm 0)) (continuousOn_const (c := fp 0)) hmf hpf
  have heq : S₀ ∩ UREG.regularPoints f fm fp = intrinsicStripRegularPoints (I := I) v xm xp := by
    ext z
    unfold intrinsicStripRegularPoints
    constructor
    · rintro ⟨hz, hfne, hfm, hfp, hinj⟩
      refine ⟨hz, ?_, ?_, ?_, ?_⟩
      · exact (hzero z hz).not.mp (by simpa only [stdComplexLineReal_eq] using hfne)
      · exact fun h ↦ hfm (by simp [f, fm, h])
      · exact fun h ↦ hfp (by simp [f, fp, h])
      · intro s hs
        exact hinj s (by simp [f, hs])
    · rintro ⟨hz, hder, hvm, hvp, hinj⟩
      refine ⟨hz, ?_, ?_, ?_, ?_⟩
      · rw [stdComplexLineReal_eq]
        exact (hzero z hz).not.mpr hder
      · exact fun h ↦ hvm (hleft.injective (congrArg Prod.fst h))
      · exact fun h ↦ hvp (hleft.injective (congrArg Prod.fst h))
      · intro s hs
        exact hinj s (hleft.injective (congrArg Prod.fst hs))
  rw [← heq]
  exact ⟨hOpen, hd⟩

end JainFirst.Pairwise
