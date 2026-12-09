module

public import JainFirst.Floer.V4.PairExistence.StripAmbientStabilization
public import JainFirst.StripRegularPoints
import all JainFirst.StripRegularPoints
import all JainFirst.StripRegularitySlice

/-! The actual regular points of a strip in a compact embedded target. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "T" => Icc (0 : ℝ) 1
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

/-- The points with nonzero longitudinal velocity, distinct end values and a
unique preimage in their fixed time slice, in actual target coordinates. -/
def intrinsicStripRegularPoints (v : ℝ × ℝ → M) (xm xp : M) : Set (ℝ × ℝ) :=
  {z | z ∈ S₀ ∧ mfderiv Hₛ I v z e₁ ≠ 0 ∧ v z ≠ xm ∧ v z ≠ xp ∧
    ∀ s, v (s, z.2) = v z → s = z.1}

omit [IsManifold I ∞ M] in
/-- At each regular point the combined time and target value determines the
nearby source point in the topology needed for support localization. -/
theorem comap_nhds_intrinsicStripRegularPoints [T2Space M] {v : ℝ × ℝ → M} {xm xp : M}
    (hv : ContinuousOn v S₀) (hm : Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 xm))
    (hp : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 xp))
    {z : ℝ × ℝ} (hz : z ∈ intrinsicStripRegularPoints (I := I) v xm xp) :
    (𝓝 (z.2, v z)).comap (fun q ↦ (q.2, v q)) ≤ 𝓝 z := by
  obtain ⟨hzin, _, hmz, hpz, huniq⟩ := hz
  have ht : 𝓝 z.2 ≤ 𝓟 T := le_principal_iff.2 (Icc_mem_nhds hzin.2.1 hzin.2.2)
  exact UREG.comap_nhds_le_nhds_of_forall_slice_eq_imp_eq
    (xm := fun _ ↦ xm) (xp := fun _ ↦ xp)
    (fun s ↦ hv.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ s, hzin.2⟩))
    (hm.mono_left (prod_mono le_rfl ht)) (hp.mono_left (prod_mono le_rfl ht)) hmz hpz huniq

variable [CompactSpace M] {A : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Hₐ" => 𝓘(ℝ, A)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- The regular-point density theorem in actual manifold coordinates follows
from the checked vector-space theorem on the doubled ambient embedding. The
auxiliary ambient symplectic form is used with zero Hamiltonians. -/
theorem intrinsicStripRegularPoints_open_dense
    (i : M → A) (r : A → M) (J : JType) (σ : SymplecticForm (A × A))
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I Hₐ ∞ i)
    (hr : ContMDiffOn Hₐ I ∞ r U) (hiU : MapsTo i univ U) (hleft : LeftInverse r i)
    {v : ℝ × ℝ → M} {xm xp : M} (hv : ContMDiffOn Hₛ I 2 v S₀)
    (hm : Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 xm))
    (hp : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 xp))
    (hCR : ∀ z ∈ S₀, mfderiv Hₛ I v z e₁ +
      J.tangentEndomorphism (z.2, v z) (mfderiv Hₛ I v z e₂) = 0)
    (hNon : ∃ z ∈ S₀, mfderiv Hₛ I v z e₁ ≠ 0) :
    IsOpen (intrinsicStripRegularPoints (I := I) v xm xp) ∧
      S₀ ⊆ closure (intrinsicStripRegularPoints (I := I) v xm xp) := by
  obtain ⟨B, hB, hBsq, hBtan⟩ := exists_doubledAmbient_almostComplex i r J hU hi hr hiU hleft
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
    rw [hBtan]
    have he := congrArg (mfderiv I Hₐ i (v z)) (hCR z hz)
    rw [map_add, map_zero] at he
    exact Prod.ext he (add_zero _)
  obtain ⟨z, hz, hzne⟩ := hNon
  have hnon : ∃ z ∈ S₀, fderiv ℝ f z stdComplexLineReal ≠ 0 :=
    ⟨z, hz, by rw [stdComplexLineReal_eq]; exact (hzero z hz).not.mpr hzne⟩
  have hJc : ContDiff ℝ 1 (fun p : ℝ × (A × A) ↦ J' p.1 p.2) := hB.of_le (by simp)
  have hHc : ContDiff ℝ 2 (uncurry (fun (_ : ℝ) (_ : A × A) ↦ (0 : ℝ))) := contDiff_const
  have hd := UREG.subset_closure_inter_regularPoints isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected hJc (fun z _ ↦ hBsq z.2 (v z)) hHc
    hf hF hnon (continuousOn_const (c := fm 0)) (continuousOn_const (c := fp 0))
    (fun _ ht ↦ hmf.tendsto_at ht) (fun _ ht ↦ hpf.tendsto_at ht)
  have hOpen := UREG.isOpen_univ_prod_inter_regularPoints isOpen_Ioo (hf.of_le one_le_two)
    (continuousOn_const (c := fm 0)) (continuousOn_const (c := fp 0)) hmf hpf
  have heq : S₀ ∩ UREG.regularPoints f fm fp = intrinsicStripRegularPoints (I := I) v xm xp := by
    ext z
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

end JainFirst.Floer.V4
