module

public import JainFirst.Floer.V4.PolygonCharts.PolygonSphereTransport
public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact
public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipClose
import all JainFirst.TiltedTorusRotations

/-! Actual smooth orthogonal transport for a native polygon in a finite
product of spheres. Neither a limiting target at the original deleted
punctures nor smoothness of a compactification is required. -/

@[expose] public noncomputable section

open Function Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface.V2.MarkedAffineSplice Floer

set_option backward.isDefEq.respectTransparency false

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {D : Type} [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D

/-- The simultaneous literal rotations along the polygon. -/
structure PolygonProductTransport {n : ℕ} (d : PolygonDomain n) (u : ℂ → P) where
  /-- Actual special orthogonal rotation at each punctured closed-disc point. -/
  rotation : ℂ → D → SO₃
  /-- Raw rotation coefficients are smooth on the whole punctured closed disc. -/
  smooth : ContDiffOn ℝ ∞ (fun z d ↦ (rotation z d : M₃)) d.surface
  /-- Their genuine action gives the actual map. -/
  rotation_base_eq : ∀ z ∈ d.surface, TiltedTorus.productRotation (rotation z) (u 0) = u z

/-- Every smooth polygon with the actual harmonic collar limits carries a
smooth simultaneous rotation transport from its fixed central value. -/
theorem exists_polygonProductTransport {n : ℕ} {d : PolygonDomain n} {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) (u : ℂ → P)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface)
    (ends : Fin (n + 1) → C(ChordInterval, P))
    (hEnd : ∀ i, TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u ((R.chart i).toFun (s, t)))
      (ends i) (endFilter (decide (i = 0))) univ) :
    Nonempty (PolygonProductTransport d u) := by
  classical
  obtain ⟨cutoff, hc, hClose⟩ := R.exists_clippedSource_close u ends hEnd zero_lt_one
  obtain ⟨K, hK, hKd, hRange⟩ := R.exists_compact_clippedSource hc
  have hCoordinate (j : D) : ∃ A : ℂ → M₃, ContDiffOn ℝ ∞ A d.surface ∧
      ∀ z ∈ d.surface, A z ∈ SO₃ ∧
        A z *ᵥ ofLp (u 0 j : Vec3) = ofLp (u z j : Vec3) := by
    have hj := ((contMDiff_apply (i := j) : ContMDiff Iₛ (𝓡 2) ∞
      (fun x : P ↦ x j)).comp_contMDiffOn hu)
    exact exists_polygonSphereTransport d (fun z ↦ u z j) hj _
      (fun _ hz ↦ (R.clippedSource_contDiffAt cutoff hz).contDiffWithinAt) hK hKd hRange
      fun z hz ↦ lt_of_le_of_lt (dist_le_pi_dist _ _ _) (hClose z hz)
  choose A hA hRot using hCoordinate
  let rotation (z : ℂ) (j : D) : SO₃ :=
    if hz : z ∈ d.surface then ⟨A j z, (hRot j z hz).1⟩ else 1
  have hRead {z : ℂ} (hz : z ∈ d.surface) (j : D) :
      (rotation z j : M₃) = A j z := by simp [rotation, hz]
  refine ⟨⟨rotation, contDiffOn_pi.2 (fun j ↦ (hA j).congr
    (fun z hz ↦ hRead hz j)), fun z hz ↦ ?_⟩⟩
  funext j
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [show TiltedTorus.productRotation (rotation z) (u 0) j =
      TiltedTorus.sphereRotation (rotation z j) (u 0 j) from rfl,
    TiltedTorus.sphereRotation_coordinates, hRead hz j]
  exact (hRot j z hz).2

end JainFirst.Floer.V4
