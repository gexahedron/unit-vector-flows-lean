module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.Strip
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.Analysis.InnerProductSpace.Orientation

/-!
# Uniform geometric density bounds through the actual sphere inclusion

The product form is evaluated by Euclidean volume in the ambient sphere
coordinates. On solutions, the geometric density is quadratic in the
longitudinal ambient derivative. The actual smooth complex family has
bounded ambient operator norm on the compact time–target image.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

variable (D : Type) [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ Iₐ (sphereProductInclusion D)

private abbrev sphereOrientation3 : Orientation ℝ Vec3 (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- Evaluate the product area form in ambient position and tangent components. -/
def sphereProductAmbientEval₂ (p v w : Ambient) : ℝ :=
  ∑ d : D, sphereOrientation3.volumeForm ![p d, v d, w d]

/-- The product of actual sphere area forms is precisely the sum of
ambient Euclidean volume evaluations with the outward sphere normals. -/
theorem sphereProductForm_eval₂_eq_ambientEval₂ (x : P) (v w : TangentSpace Iₛ x) :
    (σ).eval₂ x v w = sphereProductAmbientEval₂ D (ι x) (dι x v) (dι x w) := by
  rw [sphereProductForm_eval, sphereProductAmbientEval₂]
  apply Finset.sum_congr rfl
  intro d _
  rw [sphereProductInclusion_mfderiv_apply D x v d,
    sphereProductInclusion_mfderiv_apply D x w d,
    SmoothBundleForm.eval₂_apply, sphereAreaForm_eq_sphereVolumeForm,
    Orientation.sphereVolumeForm_apply]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- The Euclidean volume expression is jointly continuous in the embedded
positions and in both ambient vectors. -/
theorem continuous_sphereProductAmbientEval₂ :
    Continuous (fun z : Ambient × Ambient × Ambient ↦ sphereProductAmbientEval₂ D z.1 z.2.1 z.2.2) := by
  unfold sphereProductAmbientEval₂
  refine continuous_finsetSum _ fun d _ ↦ ?_
  have h : Continuous (fun z : Ambient × Ambient × Ambient ↦ ![z.1 d, z.2.1 d, z.2.2 d]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> change Continuous (fun z : Ambient × Ambient × Ambient ↦ _)
    · exact (continuous_apply d).comp continuous_fst
    · exact (continuous_apply d).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply d).comp (continuous_snd.comp continuous_snd)
  have hc : Continuous (fun z : Ambient × Ambient × Ambient ↦
      sphereOrientation3.volumeFormL ![z.1 d, z.2.1 d, z.2.2 d]) :=
    sphereOrientation3.volumeFormL.coe_continuous.comp h
  simpa only [Orientation.volumeFormL_apply] using hc

/-- Each sphere normal has unit norm, so the area evaluation is bounded
by the product of the two ambient tangent norms. -/
theorem abs_sphereProductAmbientEval₂_inclusion_le (x : P) (v w : Ambient) :
    |sphereProductAmbientEval₂ D (ι x) v w| ≤ (Fintype.card D : ℝ) * ‖v‖ * ‖w‖ := by
  rw [sphereProductAmbientEval₂]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : D, ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro d _
      have hp : ‖(ι x) d‖ = 1 := mem_sphere_zero_iff_norm.1 (x d).property
      have h : |sphereOrientation3.volumeForm ![(ι x) d, v d, w d]| ≤ ‖v d‖ * ‖w d‖ := by
        simpa [Fin.prod_univ_three, hp] using
          sphereOrientation3.abs_volumeForm_apply_le ![(ι x) d, v d, w d]
      exact h.trans (mul_le_mul (norm_le_pi_norm v d) (norm_le_pi_norm w d)
        (norm_nonneg _) (norm_nonneg _))
    _ = (Fintype.card D : ℝ) * ‖v‖ * ‖w‖ := by simp [nsmul_eq_mul, mul_assoc]

variable (A : StripData (I := sphereProductModel D) (M := D → UnitSphere) (sphereProductForm D))

private theorem exists_roundSpatialAmbientStructure_norm_bound :
    ∃ B > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : P,
      ‖roundSpatialAmbientStructure D A.complexStructure (t, ι x)‖ ≤ B := by
  let : CompactSpace UnitSphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  have hImage : IsCompact (range ι) := isCompact_range (sphereProductInclusion_contMDiff D).continuous
  let K : Set (ℝ × Ambient) := Icc (0 : ℝ) 1 ×ˢ range ι
  have hK : IsCompact K := isCompact_Icc.prod hImage
  have hsub : K ⊆ univ ×ˢ (sphereProductAmbientOpen D : Set Ambient) := by
    rintro ⟨t, y⟩ ⟨_, ⟨x, rfl⟩⟩
    exact ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D x⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_roundSpatialAmbientStructure D A.complexStructure).continuousOn.mono hsub)
  exact ⟨max 1 B, one_pos.trans_le (le_max_left _ _), fun t ht x ↦
    (hB (t, ι x) ⟨ht, mem_range_self x⟩).trans (le_max_right _ _)⟩

/-- On the actual perturbed Cauchy–Riemann equation, the area density is
the ambient form on the longitudinal derivative and its true complex image. -/
theorem sphereProduct_stripDensity_eq_ambientEval₂
    (q : C(ChordInterval × ChordInterval, D → UnitSphere))
    (hq : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap q) closedStrip)
    (hEq : ∀ z ∈ openStrip, mfderiv 𝓘(ℝ, Point) Iₛ (stripMap q) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap q z) (stripTimeDerivative A q z) = 0)
    (z : Point) (hz : z ∈ openStrip) :
    let x := stripMap q z
    let s := fderiv ℝ (ι ∘ stripMap q) z (1, 0)
    stripDensity A q z = sphereProductAmbientEval₂ D (ι x) s
      (roundSpatialAmbientStructure D A.complexStructure (z.2, ι x) s) := by
  let x := stripMap q z
  let v : TangentSpace Iₛ x := mfderiv 𝓘(ℝ, Point) Iₛ (stripMap q) z (1, 0)
  let w : TangentSpace Iₛ x := stripTimeDerivative A q z
  let J : TangentSpace Iₛ x →L[ℝ] TangentSpace Iₛ x :=
    A.complexStructure.tangentEndomorphism (z.2, x)
  have he : v + J w = 0 := hEq z hz
  have h : J (v + J w) = J 0 := congrArg (fun r : TangentSpace Iₛ x ↦ J r) he
  have hJw : J (J w) = -w :=
    A.complexStructure.tangentEndomorphism_apply_apply (z.2, x) w
  rw [map_add, hJw, map_zero] at h
  have hw : w = J v := (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)).symm
  have hd : MDifferentiableAt 𝓘(ℝ, Point) Iₛ (stripMap q) z :=
    (hq.mdifferentiableOn (by simp) z (Ioo_subset_Icc_self hz)).mdifferentiableAt
      (stripClosed_mem_nhds hz)
  have hI : MDifferentiableAt Iₛ Iₐ ι x :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hI hd
  rw [mfderiv_eq_fderiv] at hchain
  have hds : fderiv ℝ (ι ∘ stripMap q) z (1, 0) = dι x v :=
    DFunLike.congr_fun hchain (1, 0)
  change (σ).eval₂ x v w = _
  rw [hw, sphereProductForm_eval₂_eq_ambientEval₂ D x v (J v), hds]
  exact congrArg (sphereProductAmbientEval₂ D (ι x) (dι x v))
    (roundSpatialAmbientStructure_apply_inclusion D A.complexStructure z.2 x v).symm

/-- The density of a smooth map solving the pointwise strip equation is
continuous on the open strip of integration. -/
theorem continuousOn_sphereProduct_stripDensity_of_equation
    (q : C(ChordInterval × ChordInterval, D → UnitSphere))
    (hq : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap q) closedStrip)
    (hEq : ∀ z ∈ openStrip, mfderiv 𝓘(ℝ, Point) Iₛ (stripMap q) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap q z) (stripTimeDerivative A q z) = 0) :
    ContinuousOn (stripDensity A q) openStrip := by
  let y := ι ∘ stripMap q
  let ds (z : Point) := fderiv ℝ y z (1, 0)
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hY : ContDiffOn ℝ ∞ y openStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn
      (hq.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))).contDiffOn
  have hDs : ContinuousOn ds openStrip :=
    ((hY.fderiv_of_isOpen hOpen (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).clm_apply
      (contDiffOn_const (c := (1, 0)))).continuousOn
  have hJ : ContinuousOn (fun z : Point ↦ roundSpatialAmbientStructure D A.complexStructure (z.2, y z))
      openStrip :=
    (contDiffOn_roundSpatialAmbientStructure D A.complexStructure).continuousOn.comp
      (continuous_snd.continuousOn.prodMk hY.continuousOn)
      (fun z _ ↦ ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D (stripMap q z)⟩)
  exact ((continuous_sphereProductAmbientEval₂ D).comp_continuousOn
    (hY.continuousOn.prodMk (hDs.prodMk (hJ.clm_apply hDs)))).congr
      (sphereProduct_stripDensity_eq_ambientEval₂ D A q hq hEq)

/-- A single positive constant for the actual pair bounds the geometric
density of every smooth solution by its squared longitudinal ambient
derivative. The pointwise equation supplies the transverse component. -/
theorem exists_sphereProduct_stripDensity_bound_of_equation :
    ∃ C > (0 : ℝ), ∀ (q : C(Square, P)),
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap q) closedStrip →
      (∀ z ∈ openStrip, mfderiv 𝓘(ℝ, Point) Iₛ (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z.2, stripMap q z) (stripTimeDerivative A q z) = 0) →
      ∀ z ∈ openStrip, |stripDensity A q z| ≤
        C * ‖fderiv ℝ (ι ∘ stripMap q) z (1, 0)‖ ^ 2 := by
  obtain ⟨B, _, hBound⟩ := exists_roundSpatialAmbientStructure_norm_bound D A
  let N : ℝ := Fintype.card D
  refine ⟨max 1 (N * B), one_pos.trans_le (le_max_left _ _), fun q hq hEq z hz ↦ ?_⟩
  let x := stripMap q z
  let s := fderiv ℝ (ι ∘ stripMap q) z (1, 0)
  let J' := roundSpatialAmbientStructure D A.complexStructure (z.2, ι x)
  have hj : ‖J' s‖ ≤ B * ‖s‖ := (J'.le_opNorm s).trans
    (mul_le_mul_of_nonneg_right (hBound z.2 (Ioo_subset_Icc_self hz) x) (norm_nonneg _))
  rw [sphereProduct_stripDensity_eq_ambientEval₂ D A q hq hEq z hz]
  change |sphereProductAmbientEval₂ D (ι x) s (J' s)| ≤ max 1 (N * B) * ‖s‖ ^ 2
  calc
    _ ≤ N * ‖s‖ * ‖J' s‖ := abs_sphereProductAmbientEval₂_inclusion_le D x s (J' s)
    _ ≤ N * ‖s‖ * (B * ‖s‖) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (N * B) * ‖s‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end JainFirst.Floer.V4

