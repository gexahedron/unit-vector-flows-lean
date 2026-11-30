module

public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
public import JainFirst.DiscBoundaryExpansionEmbedding

/-! A reference polygon whose collars have been clipped to a compact
subsurface has a genuine smooth sphere transport from its central point.
The last rotation joins the clipped value to the actual polygon value. -/

@[expose] public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n)

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem smul_mem_polygonSurface (t : ChordInterval) {z : ℂ} (hz : z ∈ d.surface) :
    (t : ℝ) • z ∈ d.surface := by
  by_cases ht : (t : ℝ) = 1
  · rw [ht, one_smul]
    exact hz
  apply DiscBoundaryExpansion.openDisc_subset_surface d
  apply mem_ball_zero_iff.2
  have htlt := lt_of_le_of_ne t.property.2 ht
  calc
    ‖(t : ℝ) • z‖ = (t : ℝ) * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg t.property.1]
    _ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz.1) t.property.1
    _ < 1 := by simpa only [mul_one] using htlt

/-- Smooth actual rotation transport on the original punctured closed disc,
using a fixed compact clip and the honest product of non-antipodal rotations. -/
theorem exists_polygonSphereTransport
    (u : ℂ → UnitSphere) (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ u d.surface)
    (clip : ℂ → ℂ) (hClip : ContDiffOn ℝ ∞ clip d.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface)
    (hRange : MapsTo clip d.surface K)
    (hClose : ∀ z ∈ d.surface, dist (u (clip z)) (u z) < 1) :
    ∃ A : ℂ → M₃, ContDiffOn ℝ ∞ A d.surface ∧
      ∀ z ∈ d.surface, A z ∈ SO₃ ∧
        A z *ᵥ ofLp (u 0 : Vec3) = ofLp (u z : Vec3) := by
  have := isCompact_iff_compactSpace.1 hK
  let radial (q : ChordInterval × K) : ℂ := (q.1 : ℝ) • (q.2 : ℂ)
  have hradial : Continuous radial :=
    (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  let family : C(ChordInterval × K, UnitSphere) :=
    ⟨u ∘ radial, hu.continuousOn.comp_continuous hradial
      fun q ↦ smul_mem_polygonSurface d q.1 (hKd q.2.property)⟩
  obtain ⟨N, hN⟩ := exists_sphereTransportSubdivision family
  let point (j : ℕ) (z : ℂ) : UnitSphere :=
    if j ≤ N + 1 then u ((sphereTransportSubdivision N j : ℝ) • clip z) else u z
  let read (z : ℂ) (j : ℕ) := ofLp (point j z : Vec3)
  have hPoint (j : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ read z j) d.surface := by
    have hU : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (point j) d.surface := by
      by_cases hj : j ≤ N + 1
      · have hc : ContDiffOn ℝ ∞ (fun z ↦ (sphereTransportSubdivision N j : ℝ) • clip z) d.surface :=
          contDiffOn_const.smul (f := fun _ : ℂ ↦ (sphereTransportSubdivision N j : ℝ)) hClip
        apply (hu.comp hc.contMDiffOn (fun z hz ↦
          smul_mem_polygonSurface d (sphereTransportSubdivision N j) (hKd (hRange hz)))).congr
        intro z _
        simp only [point, ite_eq_left hj, Function.comp_apply]
      · apply hu.congr
        intro z _
        simp [point, hj]
    exact (contMDiff_unitSphere_raw.comp_contMDiffOn hU).contDiffOn
  have hInit (z : ℂ) : point 0 z = u 0 := by
    simp only [point, ite_eq_left (Nat.zero_le _), sphereTransportSubdivision_zero, zero_smul]
  have hLast (z : ℂ) : point (N + 2) z = u z := by
    have h : ¬ N + 2 ≤ N + 1 := by omega
    simp [point, h]
  have hStep (z : ℂ) (hz : z ∈ d.surface) (j : ℕ) (hj : j < N + 2) :
      dist (point j z) (point (j + 1) z) < 1 := by
    by_cases hj' : j < N + 1
    · have hs := hN j hj' (⟨clip z, hRange hz⟩ : K)
      change dist (u ((sphereTransportSubdivision N j : ℝ) • clip z))
        (u ((sphereTransportSubdivision N (j + 1) : ℝ) • clip z)) < 1 at hs
      simpa only [point, ite_eq_left (Nat.le_of_lt hj'), ite_eq_left (Nat.succ_le_of_lt hj')] using hs
    · have hjEq : j = N + 1 := by omega
      subst j
      rw [show N + 1 + 1 = N + 2 by omega, hLast]
      simpa [point, sphereTransportSubdivision_last] using hClose z hz
  have hDen (z : ℂ) (hz : z ∈ d.surface) (j : ℕ) (hj : j < N + 2) :
      (read z j + read z (j + 1)) ⬝ᵥ (read z j + read z (j + 1)) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hStep z hz j hj)
  have hNorm (z : ℂ) (j : ℕ) : read z j ⬝ᵥ read z j = 1 :=
    unitSphere_dotProduct_self (point j z)
  refine ⟨fun z ↦ sphereTransportMatrix (read z) (N + 2), ?_, fun z hz ↦ ?_⟩
  · exact contDiffOn_sphereTransportMatrix _ _ (fun j _ ↦ hPoint j) (fun j hj z hz ↦ hDen z hz j hj)
  · refine ⟨sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ hNorm z j)
      (hDen z hz), ?_⟩
    have h := sphereTransportMatrix_mulVec (read z) (N + 2) (fun j _ ↦ hNorm z j) (hDen z hz)
    change sphereTransportMatrix (read z) (N + 2) *ᵥ ofLp (point 0 z : Vec3) =
      ofLp (point (N + 2) z : Vec3) at h
    rwa [hInit, hLast] at h

end JainFirst.Floer.V4
