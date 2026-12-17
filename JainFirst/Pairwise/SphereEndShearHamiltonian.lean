module

public import JainFirst.Pairwise.NativePolarOverlap
public import JainFirst.Pairwise.EdgeShear
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The globally smooth native Hamiltonian for the sphere-end shear

Two ordinary height cutoffs extend the normalized logarithmic angular
Hamiltonian over the polar loci of the actual sphere product. This file
constructs the Hamiltonian; an identification of its time-one map is separate.
-/

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- One actual ambient coordinate of the round sphere. -/
def edgeSphereCoordinate (i : Fin 3) (p : UnitSphere) : ℝ := (p : Vec3) i

theorem contMDiff_edgeSphereCoordinate (i : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (edgeSphereCoordinate i) :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The normalized horizontal coordinate, extended as zero at a pole. -/
def edgeNormalizedCoordinate (i : Fin 2) (p : UnitSphere) : ℝ :=
  edgeSphereCoordinate (Fin.castLE (by decide) i) p /
    SphereCylinder.radius (edgeSphereCoordinate 2 p)

/-- Cosine of the difference of the two sphere longitudes, without branches. -/
def edgeRelativeCosine (p : N) : ℝ :=
  edgeNormalizedCoordinate 0 p.1 * edgeNormalizedCoordinate 0 p.2 +
    edgeNormalizedCoordinate 1 p.1 * edgeNormalizedCoordinate 1 p.2

private theorem normalized_coordinate_sq {p : UnitSphere}
    (hp : edgeSphereCoordinate 2 p ∈ Ioo (-1 : ℝ) 1) :
    edgeNormalizedCoordinate 0 p ^ 2 + edgeNormalizedCoordinate 1 p ^ 2 = 1 := by
  have hr : SphereCylinder.radius (edgeSphereCoordinate 2 p) ≠ 0 :=
    (SphereCylinder.radius_pos ⟨_, hp⟩).ne'
  have he := SphereCylinder.horizontal_norm_sq p
  rw [← Complex.normSq_eq_norm_sq] at he
  simp only [SphereCylinder.horizontal, Complex.normSq_apply] at he
  have hs := SphereCylinder.radius_sq ⟨edgeSphereCoordinate 2 p, hp⟩
  have hnum : (p : Vec3) 0 ^ 2 + (p : Vec3) 1 ^ 2 =
      SphereCylinder.radius (edgeSphereCoordinate 2 p) ^ 2 := by
    dsimp only [edgeSphereCoordinate] at hs ⊢
    nlinarith [he, hs]
  change ((p : Vec3) 0 / SphereCylinder.radius (edgeSphereCoordinate 2 p)) ^ 2 +
    ((p : Vec3) 1 / SphereCylinder.radius (edgeSphereCoordinate 2 p)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, hnum, div_self (pow_ne_zero 2 hr)]

/-- The normalized scalar really lies in the cosine interval. -/
theorem edgeRelativeCosine_bounds {p : N}
    (hp : edgeSphereCoordinate 2 p.1 ∈ Ioo (-1 : ℝ) 1)
    (hq : edgeSphereCoordinate 2 p.2 ∈ Ioo (-1 : ℝ) 1) :
    edgeRelativeCosine p ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := normalized_coordinate_sq hp
  have h₂ := normalized_coordinate_sq hq
  have hm₀ := sq_nonneg (edgeNormalizedCoordinate 0 p.1 - edgeNormalizedCoordinate 0 p.2)
  have hm₁ := sq_nonneg (edgeNormalizedCoordinate 1 p.1 - edgeNormalizedCoordinate 1 p.2)
  have hp₀ := sq_nonneg (edgeNormalizedCoordinate 0 p.1 + edgeNormalizedCoordinate 0 p.2)
  have hp₁ := sq_nonneg (edgeNormalizedCoordinate 1 p.1 + edgeNormalizedCoordinate 1 p.2)
  dsimp only [edgeRelativeCosine]
  constructor <;> nlinarith

private theorem contMDiffAt_edgeNormalizedCoordinate (i : Fin 2) {p : UnitSphere}
    (hp : edgeSphereCoordinate 2 p ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (edgeNormalizedCoordinate i) p := by
  have hrad : ContDiffAt ℝ ∞ SphereCylinder.radius (edgeSphereCoordinate 2 p) :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (sub_pos.mpr (SphereCylinder.height_sq_lt_one ⟨_, hp⟩)).ne'
  exact (contMDiff_edgeSphereCoordinate _).contMDiffAt.div₀
    (hrad.contMDiffAt.comp p (contMDiff_edgeSphereCoordinate 2).contMDiffAt)
    (SphereCylinder.radius_pos ⟨_, hp⟩).ne'

/-- The uncut scalar in Tau Ceti's convention `ι_X ω = dH`.
The sign is opposite to the potential in `EdgeShear`. -/
def nativeSphereEndAngularHamiltonian (a ε : ℝ) (p : N) : ℝ :=
  ε * (Real.log (a + edgeRelativeCosine p) - Real.log (a - 1)) / 2

theorem contMDiffAt_nativeSphereEndAngularHamiltonian {a : ℝ} (ha : 1 < a) (ε : ℝ)
    {p : N} (hp : edgeSphereCoordinate 2 p.1 ∈ Ioo (-1 : ℝ) 1)
    (hq : edgeSphereCoordinate 2 p.2 ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt I₂ 𝓘(ℝ) ∞ (nativeSphereEndAngularHamiltonian a ε) p := by
  have hcoord (i : Fin 2) : ContMDiffAt I₂ 𝓘(ℝ) ∞
      (fun p : N ↦ edgeNormalizedCoordinate i p.1) p :=
    (contMDiffAt_edgeNormalizedCoordinate i hp).comp p contMDiff_fst.contMDiffAt
  have hcoord' (i : Fin 2) : ContMDiffAt I₂ 𝓘(ℝ) ∞
      (fun p : N ↦ edgeNormalizedCoordinate i p.2) p :=
    (contMDiffAt_edgeNormalizedCoordinate i hq).comp p contMDiff_snd.contMDiffAt
  have hc : ContMDiffAt I₂ 𝓘(ℝ) ∞ edgeRelativeCosine p :=
    ((hcoord 0).mul (hcoord' 0)).add ((hcoord 1).mul (hcoord' 1))
  have hpos : 0 < a + edgeRelativeCosine p := by
    linarith [(edgeRelativeCosine_bounds hp hq).1]
  have hlog := (Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp p (contMDiffAt_const.add hc)
  exact (contMDiffAt_const.mul (hlog.sub contMDiffAt_const)).div_const 2

/-- A fixed cutoff which is one on the central half-height band and zero
outside the three-quarter-height band. -/
def sphereEndHeightCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

theorem sphereEndHeightCutoff_eq_one {h : ℝ} (hh : |h| ≤ 1 / 2) :
    sphereEndHeightCutoff h = 1 :=
  sphereEndHeightCutoff.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, sphereEndHeightCutoff] using hh)

theorem sphereEndHeightCutoff_eq_zero {h : ℝ} (hh : 3 / 4 ≤ |h|) :
    sphereEndHeightCutoff h = 0 :=
  sphereEndHeightCutoff.zero_of_le_dist (by
    simpa only [Real.dist_eq, sub_zero, sphereEndHeightCutoff] using hh)

/-- The actual scalar Hamiltonian on the full native product of two spheres. -/
def nativeSphereEndShearHamiltonian (a ε : ℝ) (p : N) : ℝ :=
  sphereEndHeightCutoff (edgeSphereCoordinate 2 p.1) *
    sphereEndHeightCutoff (edgeSphereCoordinate 2 p.2) *
      nativeSphereEndAngularHamiltonian a ε p

/-- The cutoffs remove the polar singularities of the longitude formula. -/
theorem contMDiff_nativeSphereEndShearHamiltonian {a : ℝ} (ha : 1 < a) (ε : ℝ) :
    ContMDiff I₂ 𝓘(ℝ) ∞ (nativeSphereEndShearHamiltonian a ε) := by
  have h₁ : ContMDiff I₂ 𝓘(ℝ) ∞ (fun p : N ↦ edgeSphereCoordinate 2 p.1) :=
    (contMDiff_edgeSphereCoordinate 2).comp contMDiff_fst
  have h₂ : ContMDiff I₂ 𝓘(ℝ) ∞ (fun p : N ↦ edgeSphereCoordinate 2 p.2) :=
    (contMDiff_edgeSphereCoordinate 2).comp contMDiff_snd
  intro p
  by_cases hp : |edgeSphereCoordinate 2 p.1| < 1
  · by_cases hq : |edgeSphereCoordinate 2 p.2| < 1
    · exact (((sphereEndHeightCutoff.contDiff.contMDiff.comp h₁).contMDiffAt).mul
        ((sphereEndHeightCutoff.contDiff.contMDiff.comp h₂).contMDiffAt)).mul
        (contMDiffAt_nativeSphereEndAngularHamiltonian ha ε (abs_lt.mp hp) (abs_lt.mp hq))
    · have hsmall : 3 / 4 < |edgeSphereCoordinate 2 p.2| := by
        linarith [le_of_not_gt hq]
      have hev : ∀ᶠ q : N in 𝓝 p, 3 / 4 < |edgeSphereCoordinate 2 q.2| :=
        (isOpen_lt continuous_const h₂.continuous.abs).mem_nhds hsmall
      apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hev] with q hq
      change nativeSphereEndShearHamiltonian a ε q = (0 : ℝ)
      simp only [nativeSphereEndShearHamiltonian, sphereEndHeightCutoff_eq_zero hq.le,
        mul_zero, zero_mul]
  · have hsmall : 3 / 4 < |edgeSphereCoordinate 2 p.1| := by
      linarith [le_of_not_gt hp]
    have hev : ∀ᶠ q : N in 𝓝 p, 3 / 4 < |edgeSphereCoordinate 2 q.1| :=
      (isOpen_lt continuous_const h₁.continuous.abs).mem_nhds hsmall
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hev] with q hq
    change nativeSphereEndShearHamiltonian a ε q = (0 : ℝ)
    simp only [nativeSphereEndShearHamiltonian, sphereEndHeightCutoff_eq_zero hq.le,
      zero_mul]

/-- In a neighborhood of the entire central band, the actual native field
therefore comes from the uncut logarithmic formula. -/
theorem nativeSphereEndShearHamiltonian_eventuallyEq (a ε : ℝ) {p : N}
    (hp : |edgeSphereCoordinate 2 p.1| < 1 / 2)
    (hq : |edgeSphereCoordinate 2 p.2| < 1 / 2) :
    nativeSphereEndShearHamiltonian a ε =ᶠ[𝓝 p]
      nativeSphereEndAngularHamiltonian a ε := by
  have h₁ : Continuous (fun p : N ↦ edgeSphereCoordinate 2 p.1) :=
    (contMDiff_edgeSphereCoordinate 2).continuous.comp continuous_fst
  have h₂ : Continuous (fun p : N ↦ edgeSphereCoordinate 2 p.2) :=
    (contMDiff_edgeSphereCoordinate 2).continuous.comp continuous_snd
  filter_upwards [(isOpen_lt h₁.abs continuous_const).mem_nhds hp,
    (isOpen_lt h₂.abs continuous_const).mem_nhds hq] with q hq₁ hq₂
  simp only [nativeSphereEndShearHamiltonian, sphereEndHeightCutoff_eq_one hq₁.le,
    sphereEndHeightCutoff_eq_one hq₂.le, one_mul]

@[simp] theorem edgeNormalizedCoordinate_nativeAnglePoint_zero (z : SphereCylinder.angleDomain) :
    edgeNormalizedCoordinate 0 (SphereCylinder.nativeAnglePoint z) = Real.cos z.val.1 := by
  change (SphereCylinder.radius z.val.2 * Real.cos z.val.1) / SphereCylinder.radius z.val.2 = _
  exact mul_div_cancel_left₀ _ (SphereCylinder.radius_pos ⟨_, z.property⟩).ne'

@[simp] theorem edgeNormalizedCoordinate_nativeAnglePoint_one (z : SphereCylinder.angleDomain) :
    edgeNormalizedCoordinate 1 (SphereCylinder.nativeAnglePoint z) = Real.sin z.val.1 := by
  change (SphereCylinder.radius z.val.2 * Real.sin z.val.1) / SphereCylinder.radius z.val.2 = _
  exact mul_div_cancel_left₀ _ (SphereCylinder.radius_pos ⟨_, z.property⟩).ne'

/-- The branch-free native scalar has the expected cosine in every angular chart. -/
theorem edgeRelativeCosine_nativeAnglePoint (z w : SphereCylinder.angleDomain) :
    edgeRelativeCosine (SphereCylinder.nativeAnglePoint z, SphereCylinder.nativeAnglePoint w) =
      Real.cos (z.val.1 - w.val.1) := by
  simp only [edgeRelativeCosine, edgeNormalizedCoordinate_nativeAnglePoint_zero,
    edgeNormalizedCoordinate_nativeAnglePoint_one, Real.cos_sub]

/-- Exact agreement with the normalized reduced potential, with the sign
required by Tau Ceti's actual Hamiltonian convention. -/
theorem nativeSphereEndAngularHamiltonian_nativeAnglePoint (a ε : ℝ)
    (z w : SphereCylinder.angleDomain) :
    nativeSphereEndAngularHamiltonian a ε
      (SphereCylinder.nativeAnglePoint z, SphereCylinder.nativeAnglePoint w) =
      -ε * EdgeShear.potential a ((z.val.1 - w.val.1) / 2 - Real.pi / 2) := by
  have ht : 2 * ((z.val.1 - w.val.1) / 2 - Real.pi / 2) =
      (z.val.1 - w.val.1) - Real.pi := by ring
  simp only [nativeSphereEndAngularHamiltonian, edgeRelativeCosine_nativeAnglePoint,
    EdgeShear.potential, ht, Real.cos_sub, Real.cos_pi, Real.sin_pi, mul_neg_one,
    mul_zero]
  ring

end JainFirst.Pairwise.GraphTrace
