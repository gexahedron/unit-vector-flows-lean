module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonValueTube
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Uniform fibre continuity of the selected value tube (centre continuity, fixed-domain half)

Package 1(b) of agent "gate2-orbit". The value tube of the selected native chart is the
reference rotation tube `A.tube G φ labels` of a `GraphPolygonReferenceField` (`hTube` of
`exists_graphPolygonSeed_localModel`). Its fibres are parameterized by a COMPACT family of side
weights and rotations, so small fibre coordinates move the map uniformly little over the whole
(non-compact) punctured surface:

* `exists_rotatedTube_close`: uniform fibre continuity of the rotated tube over the compact
  parameter family (tube lemma);
* `polygonValueTube_map_close`: for every value tube with this fibre, a small sup-norm reading
  moves the off-shell map uniformly little on the reference surface (the hypothesis `hTube` of
  `Orbit.continuousAt_cfg_of_transported`).
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem compactSpace_SO₃ : CompactSpace SO₃ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  exact ⟨by simpa only [image_univ, e.surjective.range_eq] using
    isCompact_univ.image e.continuous⟩

section Rotated

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Q" => ((ι → Set.Icc (0 : ℝ) 1) × (D → SO₃))

private theorem dist_sphereProductInclusion (a b : P) :
    dist (sphereProductInclusion D a) (sphereProductInclusion D b) = dist a b := by
  rw [dist_pi_def, dist_pi_def]
  rfl

/-- **Uniform fibre continuity of the rotated tube** over the compact parameter family. -/
theorem exists_rotatedTube_close (x : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (q : Q) (v : Fibre), ‖v‖ < ρ →
      dist (graphPolygonRotatedTube G φ labels x q v) (graphPolygonRotatedTube G φ labels x q 0) < ε := by
  have : CompactSpace SO₃ := compactSpace_SO₃
  let Ψ : Q × Fibre → D → Vec3 := fun b ↦
    graphPolygonTransportAmbient G φ labels x (graphPolygonRotationParameters b.1, b.2)
  have hΨ : Continuous Ψ :=
    (contDiff_graphPolygonTransportAmbient G φ labels x).continuous.comp
      ((graphPolygonRotationParameters.continuous.comp continuous_fst).prodMk continuous_snd)
  have hΨe (q : Q) (v : Fibre) : Ψ (q, v) = sphereProductInclusion D
      (graphPolygonRotatedTube G φ labels x q v) :=
    congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) v
  let g : Q × Fibre → ℝ := fun b ↦ dist (Ψ b) (Ψ (b.1, 0))
  have hg : Continuous g := hΨ.dist (hΨ.comp (continuous_fst.prodMk continuous_const))
  have hU : IsOpen (g ⁻¹' Iio ε) := isOpen_Iio.preimage hg
  have hsub : (univ : Set Q) ×ˢ ({0} : Set Fibre) ⊆ g ⁻¹' Iio ε := by
    rintro ⟨q, v⟩ ⟨-, hv⟩
    simp only [mem_singleton_iff] at hv
    subst hv
    simp [g, hε]
  obtain ⟨U', W, -, hW, hU', h0W, hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W rfl)
  refine ⟨ρ, hρ, fun q v hv ↦ ?_⟩
  have hmem : (q, v) ∈ g ⁻¹' Iio ε :=
    hUW ⟨hU' (mem_univ q), hball (mem_ball_zero_iff.mpr hv)⟩
  have h := mem_Iio.mp hmem
  simp only [g, hΨe] at h
  rwa [dist_sphereProductInclusion] at h

/-- **Uniform fibre continuity of the rotated tube on bounded fibres**, over the compact parameter
family: displacements smaller than `ρ` from any fibre point of norm at most `R`. -/
theorem exists_rotatedTube_close_of_bounded (x : P) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (q : Q) (v e : Fibre), ‖v‖ ≤ R → ‖e‖ < ρ →
      dist (graphPolygonRotatedTube G φ labels x q (v + e))
        (graphPolygonRotatedTube G φ labels x q v) < ε := by
  have : CompactSpace SO₃ := compactSpace_SO₃
  let Ψ : Q × Fibre → D → Vec3 := fun b ↦
    graphPolygonTransportAmbient G φ labels x (graphPolygonRotationParameters b.1, b.2)
  have hΨ : Continuous Ψ :=
    (contDiff_graphPolygonTransportAmbient G φ labels x).continuous.comp
      ((graphPolygonRotationParameters.continuous.comp continuous_fst).prodMk continuous_snd)
  have hΨe (q : Q) (v : Fibre) : Ψ (q, v) = sphereProductInclusion D
      (graphPolygonRotatedTube G φ labels x q v) :=
    congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) v
  let g : (Q × Fibre) × Fibre → ℝ := fun b ↦ dist (Ψ (b.1.1, b.1.2 + b.2)) (Ψ b.1)
  have hg : Continuous g :=
    (hΨ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd))).dist
      (hΨ.comp continuous_fst)
  have hU : IsOpen (g ⁻¹' Iio ε) := isOpen_Iio.preimage hg
  have hK : IsCompact ((univ : Set Q) ×ˢ closedBall (0 : Fibre) R) :=
    isCompact_univ.prod (isCompact_closedBall 0 R)
  have hsub : ((univ : Set Q) ×ˢ closedBall (0 : Fibre) R) ×ˢ ({0} : Set Fibre) ⊆
      g ⁻¹' Iio ε := by
    rintro ⟨⟨q, v⟩, e⟩ ⟨-, he⟩
    simp only [mem_singleton_iff] at he
    subst he
    simp [g, hε]
  obtain ⟨U', W, -, hW, hU', h0W, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W rfl)
  refine ⟨ρ, hρ, fun q v e hv he ↦ ?_⟩
  have hmem : ((q, v), e) ∈ g ⁻¹' Iio ε :=
    hUW ⟨hU' ⟨mem_univ q, mem_closedBall_zero_iff.mpr hv⟩,
      hball (mem_ball_zero_iff.mpr he)⟩
  have h := mem_Iio.mp hmem
  simp only [g, hΨe] at h
  rwa [dist_sphereProductInclusion] at h

end Rotated

section Polygon

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {n : ℕ} {d : PolygonDomain n} {u : ℂ → Dart E → UnitSphere}

/-- Uniform fibre continuity of the reference tube of a reference field. -/
theorem referenceTube_close (A : GraphPolygonReferenceField d u)
    (labels : Fin (n + 1) → Option V2.Label) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (w : ℂ) (v : (Dart E → EuclideanSpace ℝ (Fin 2))), ‖v‖ < ρ →
      dist (A.tube G φ labels (w, v)) (A.tube G φ labels (w, 0)) < ε := by
  obtain ⟨ρ, hρ, h⟩ := exists_rotatedTube_close G φ labels (u 0) hε
  exact ⟨ρ, hρ, fun w v hv ↦ h (A.parameters w) v hv⟩

/-- **The fixed-domain half of centre continuity** for every value tube whose fibre is the
reference tube: a small sup-norm reading moves the off-shell map uniformly little on the
reference surface. -/
theorem polygonValueTube_map_close (A : GraphPolygonReferenceField d u)
    (labels : Fin (n + 1) → Option V2.Label) {S : SobolevData}
    {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))} {pe : ℝ≥0∞} [Fact (1 ≤ pe)]
    (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d S F pe)
    (hTube : T.tube = A.tube G φ labels) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : PolygonW1p S d F pe, ‖T.read ξ‖ < ρ →
      ∀ w ∈ d.surface, dist (T.map ξ w) (T.map 0 w) < ε := by
  obtain ⟨ρ, hρ, h⟩ := referenceTube_close G φ A labels hε
  refine ⟨ρ, hρ, fun ξ hξ w hw ↦ ?_⟩
  have hv : ‖T.valueAt ξ w‖ < ρ := by
    rw [T.valueAt_eq hw]
    exact ((T.read ξ).norm_coe_le_norm ⟨w, hw⟩).trans_lt hξ
  have h0 : T.valueAt 0 w = 0 := by
    rw [T.valueAt_eq hw, map_zero]
    rfl
  simp only [PolygonValueTube.map, h0, hTube]
  exact h w _ hv

/-- **The fixed-domain half of continuity at a chart zero** `ξ₀`, for every value tube whose fibre
is the reference tube: a reading close to that of `ξ₀` in sup norm moves the off-shell map
uniformly little on the reference surface. -/
theorem polygonValueTube_map_close_at (A : GraphPolygonReferenceField d u)
    (labels : Fin (n + 1) → Option V2.Label) {S : SobolevData}
    {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))} {pe : ℝ≥0∞}
    [Fact (1 ≤ pe)]
    (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d S F pe)
    (hTube : T.tube = A.tube G φ labels) (ξ₀ : PolygonW1p S d F pe) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : PolygonW1p S d F pe, ‖T.read ξ - T.read ξ₀‖ < ρ →
      ∀ w ∈ d.surface, dist (T.map ξ w) (T.map ξ₀ w) < ε := by
  obtain ⟨ρ, hρ, h⟩ := exists_rotatedTube_close_of_bounded G φ labels (u 0) ‖T.read ξ₀‖ hε
  refine ⟨ρ, hρ, fun ξ hξ w hw ↦ ?_⟩
  have hv₀ : ‖T.valueAt ξ₀ w‖ ≤ ‖T.read ξ₀‖ := by
    rw [T.valueAt_eq hw]
    exact (T.read ξ₀).norm_coe_le_norm ⟨w, hw⟩
  have he : ‖T.valueAt ξ w - T.valueAt ξ₀ w‖ < ρ := by
    rw [T.valueAt_eq hw, T.valueAt_eq hw, ← sub_apply, ← map_sub]
    exact ((T.read (ξ - ξ₀)).norm_coe_le_norm ⟨w, hw⟩).trans_lt (by rwa [map_sub])
  have hsum : T.valueAt ξ w = T.valueAt ξ₀ w + (T.valueAt ξ w - T.valueAt ξ₀ w) := by abel
  simp only [PolygonValueTube.map, hTube]
  rw [hsum]
  exact h (A.parameters w) _ _ hv₀ he

end Polygon

end JainFirst.Unconditional.Polygon.Orbit
