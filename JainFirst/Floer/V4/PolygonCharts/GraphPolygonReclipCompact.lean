module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipField
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform

/-! Near pairs of genuine sphere points give a compact subset of the
finite reclip formula's smooth domain. Its derivative is uniformly
bounded in the original target norms. -/

public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {E : Type} [Fintype E] {n : ℕ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Weights" => (Fin (n + 1) → ℝ)
local notation "Features" => (Weights × Rot)
local notation "Inputs" => (Features × (Raw × Raw))
local notation "Q" => ((Fin (n + 1) → Set.Icc (0 : ℝ) 1) × (D → SO₃))

private theorem spherePair_den_ne_zero_of_dist_le_one {x y : UnitSphere} (h : dist x y ≤ 1) :
    (ofLp (x : Vec3) + ofLp (y : Vec3)) ⬝ᵥ (ofLp (x : Vec3) + ofLp (y : Vec3)) ≠ 0 := by
  intro hz
  have he : (x : Vec3) + (y : Vec3) = 0 := by
    apply ofLp_injective (p := 2)
    rwa [ofLp_add, ofLp_zero, ← dotProduct_self_eq_zero]
  have hneg : (x : Vec3) = -(y : Vec3) := eq_neg_of_add_eq_zero_left he
  have hy : ‖(y : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  change dist (x : Vec3) (y : Vec3) ≤ 1 at h
  have hd : -(y : Vec3) - y = -((y : Vec3) + y) := by abel
  rw [dist_eq_norm, hneg, hd, norm_neg, ← two_smul ℝ (y : Vec3), norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), hy] at h
  norm_num at h

/-- The genuine compact parameter family supplies one bound for raw feature values. -/
theorem exists_graphPolygonRotationParameters_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Q, ‖(graphPolygonRotationParameters : C(Q, Features)) q‖ ≤ C := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : C(Q, Features) := graphPolygonRotationParameters
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun q ↦ (hM q (mem_univ _)).trans (le_max_right _ _)⟩

/-- The genuine reclip derivative is uniformly bounded for all near
physical sphere-product pairs and every actual finite rotation parameter. -/
theorem exists_graphPolygonReclipFeatures_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Q) (x y : P), dist x y ≤ 1 →
      ‖fderiv ℝ (graphPolygonReclipFeatures (n := n) (E := E))
        (graphPolygonRotationParameters q, polygonRawSpherePoint x, polygonRawSpherePoint y)‖ ≤ C := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let : CompactSpace UnitSphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  let Z : Set (P × P) := {q | dist q.1 q.2 ≤ 1}
  have hZ : IsCompact Z := (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).isCompact
  let f : C(Q, Features) := graphPolygonRotationParameters
  let g (q : P × P) : Raw × Raw := (polygonRawSpherePoint q.1, polygonRawSpherePoint q.2)
  have hg : Continuous g := (contMDiff_polygonRawSpherePoint.continuous.comp continuous_fst).prodMk
    (contMDiff_polygonRawSpherePoint.continuous.comp continuous_snd)
  let K : Set Inputs := range f ×ˢ (g '' Z)
  have hK : IsCompact K := (isCompact_range f.continuous).prod (hZ.image hg)
  have hSU : K ⊆ graphPolygonReclipFeatureDomain := by
    rintro a ⟨⟨q, hq⟩, ⟨p, hp, hₚ⟩⟩
    have he : a = (f q, g p) := Prod.ext hq.symm hₚ.symm
    rw [he]
    intro j
    exact spherePair_den_ne_zero_of_dist_le_one
      ((dist_le_pi_dist _ _ j).trans (show dist p.1 p.2 ≤ 1 from hp))
  have hD := (contDiffOn_graphPolygonReclipFeatures (n := n) (E := E)).continuousOn_fderiv_of_isOpen
    isOpen_graphPolygonReclipFeatureDomain (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hD.mono hSU)
  refine ⟨max 0 C, le_max_left _ _, fun q x y hxy ↦ ?_⟩
  exact (hC _ ⟨mem_range_self q, ⟨(x, y), hxy, rfl⟩⟩).trans (le_max_right _ _)

end JainFirst.Floer.V4
