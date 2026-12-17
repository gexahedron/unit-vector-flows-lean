module

public import JainFirst.Floer.V4.PairExistence.StripAmbientStabilization
public import JainFirst.Pairwise.StripComparisonRegularPoints
import all JainFirst.Floer.V4.PairExistence.StripAmbientStabilization
import all JainFirst.Pairwise.StripComparisonRegularPoints

/-!
# Comparison of native strips in a compact embedded target

The doubled ambient extension preserves the physical tangent action and
squares to minus identity at every embedded target point. The two-map
comparison theorem therefore applies to native time-dependent
Cauchy–Riemann equations without choosing a common target chart.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "Hₐ" => 𝓘(ℝ, A)
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤

/-- Two native solutions that are not translates have a dense set of
points of the first whose entire time slice misses the second. Only the
second solution needs to be nonstationary. -/
theorem intrinsicStrip_noComparisonPartner_dense
    (i : M → A) (r : A → M) (J : JType) (σ : SymplecticForm (A × A))
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I Hₐ ∞ i)
    (hr : ContMDiffOn Hₐ I ∞ r U) (hiU : MapsTo i univ U) (hleft : LeftInverse r i)
    {u v : ℝ × ℝ → M} (hu : ContMDiffOn Hₛ I 2 u S₀)
    (hv : ContMDiffOn Hₛ I 2 v S₀)
    (hFu : ∀ z ∈ S₀, mfderiv Hₛ I u z e₁ +
      J.tangentEndomorphism (z.2, u z) (mfderiv Hₛ I u z e₂) = 0)
    (hFv : ∀ z ∈ S₀, mfderiv Hₛ I v z e₁ +
      J.tangentEndomorphism (z.2, v z) (mfderiv Hₛ I v z e₂) = 0)
    (hNon : ∃ z ∈ S₀, mfderiv Hₛ I v z e₁ ≠ 0)
    (hnot : ∀ c : ℝ, ¬ EqOn u (fun z ↦ v (z + (c, 0))) S₀) :
    S₀ ⊆ closure (S₀ ∩ {z | ∀ s, v (s, z.2) ≠ u z}) := by
  obtain ⟨B, hB, hBsq, hBtan⟩ :=
    exists_doubledAmbient_almostComplex i r J hU hi hr hiU hleft
  let f (w : ℝ × ℝ → M) (z : ℝ × ℝ) : A × A := (i (w z), 0)
  let J' (t : ℝ) (x : A × A) := B (t, x)
  have hO : IsOpen S₀ := isOpen_univ.prod isOpen_Ioo
  have hsmooth (w : ℝ × ℝ → M) (hw : ContMDiffOn Hₛ I 2 w S₀) :
      ContDiffOn ℝ 2 (f w) S₀ :=
    (((hi.of_le (by simp)).comp_contMDiffOn hw).contDiffOn).prodMk contDiffOn_const
  have hdf (w : ℝ × ℝ → M) (hw : ContMDiffOn Hₛ I 2 w S₀)
      (z : ℝ × ℝ) (hz : z ∈ S₀) (a : ℝ × ℝ) :
      fderiv ℝ (f w) z a =
        (mfderiv I Hₐ i (w z) (mfderiv Hₛ I w z a), 0) := by
    have hd := mfderiv_comp z (hi.mdifferentiableAt (by simp))
      ((hw.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have hh := ((hi.of_le (by simp)).comp_contMDiffOn hw).contDiffOn
    have hf' := ((hh.contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by norm_num)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : A) z)
    rw [show fderiv ℝ (f w) z = _ from hf'.fderiv]
    exact Prod.ext (DFunLike.congr_fun hd a) rfl
  have hdi (x : M) : Injective (mfderiv I Hₐ i x) := by
    have hmem := hiU (mem_univ x)
    have hcomp := mfderiv_comp x
      (((hr _ hmem).contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [show r ∘ i = id from funext hleft, mfderiv_id] at hcomp
    intro a b hab
    have he := congrArg (mfderiv Hₐ I r (i x)) hab
    exact (DFunLike.congr_fun hcomp a).trans (he.trans (DFunLike.congr_fun hcomp b).symm)
  have hF (w : ℝ × ℝ → M) (hw : ContMDiffOn Hₛ I 2 w S₀)
      (hFw : ∀ z ∈ S₀, mfderiv Hₛ I w z e₁ +
        J.tangentEndomorphism (z.2, w z) (mfderiv Hₛ I w z e₂) = 0)
      (z : ℝ × ℝ) (hz : z ∈ S₀) :
      σ.floerOperator (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (f w) z = 0 := by
    simp only [SymplecticForm.floerOperator_def, SymplecticForm.hamiltonianVectorField_const,
      Pi.zero_apply, sub_zero, stdComplexLineReal_eq, stdComplexLineImag_eq, hdf w hw z hz]
    change _ + B (z.2, (i (w z), 0)) _ = _
    rw [hBtan]
    have he := congrArg (mfderiv I Hₐ i (w z)) (hFw z hz)
    rw [map_add, map_zero] at he
    exact Prod.ext he (add_zero _)
  have hnon : ∃ z ∈ S₀, fderiv ℝ (f v) z stdComplexLineReal ≠ 0 := by
    obtain ⟨z, hz, hzne⟩ := hNon
    refine ⟨z, hz, fun he ↦ hzne ?_⟩
    rw [stdComplexLineReal_eq, hdf v hv z hz] at he
    apply hdi (v z)
    exact (congrArg Prod.fst he).trans (map_zero _).symm
  have hneq (c : ℝ) : ¬ EqOn (f u) (fun z ↦ f v (z + (c, 0))) S₀ := by
    intro he
    exact hnot c (fun z hz ↦ hleft.injective (congrArg Prod.fst (he hz)))
  have hd := UREG.subset_closure_no_twoMap_slice_partner isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected (hB.of_le (by simp))
    (fun z _ ↦ hBsq z.2 (u z)) (fun z _ ↦ hBsq z.2 (v z))
    (show ContDiff ℝ 2 (uncurry (fun (_ : ℝ) (_ : A × A) ↦ (0 : ℝ))) from contDiff_const)
    (hsmooth u hu) (hsmooth v hv) (hF u hu hFu) (hF v hv hFv) hnon hneq
  refine hd.trans (closure_mono ?_)
  intro z hz
  refine ⟨hz.1, fun s he ↦ hz.2 s ?_⟩
  exact Prod.ext (congrArg i he) rfl

end JainFirst.Floer.V4
