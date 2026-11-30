module

public import JainFirst.Unconditional.Polygon.Capping.ExactZeros
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReverseTrace

/-!
# The value field of a nearby map by inverse tube reading (package R2, step (2b))

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.1–3.3 (a map
`C⁰`-close to the reference map `u` is `exp_u(ξ)` for a unique small section `ξ` of `u*TM`, smooth
when the map is, with `ξ ∈ u*TL` on the boundary when the map takes boundary values in `L`);
Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h (the tube and its boundary planes).

For the selected native local model `M` at a centre `u` (`Capping.SelectedLocalModel`):

* `exists_valueField M`: there are `ρ > 0` and a smooth inverse tube reading `Q` (from
  `GraphPolygonReferenceField.exists_graphPolygonRotatedTube_recovery`) such that, for every map
  `f` smooth on the reference surface with `‖incl (f y) - incl (u y)‖ < ρ`, the value field
  `v y = Q (A.features y, incl (f y) - incl (u y))`
  - is smooth on the reference surface,
  - lies in the tube ball and satisfies `M.T.tube (y, v y) = f y`,
  - lies in the native trace plane `planes A i y` on each side where `f` takes values in the
    brane of that side (`exists_tube_recovery_boundary_radius`, with the injectivity and vertical
    isomorphisms of `A.exists_tube_radius`);
  and `v` is uniformly small when `f` is uniformly close to `u` (continuity of `Q` at the compact
  feature range times `{0}`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem compactSpace_rotations' : CompactSpace SO₃ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  exact ⟨by simpa only [image_univ, e.surjective.range_eq] using
    isCompact_univ.image e.continuous⟩

/-- **Uniform smallness of a continuous reading near a compact set of features.** If `Q` is
continuous on `U ×ˢ ball 0 ρ`, vanishes on `K ×ˢ {0}` and `K ⊆ U` is compact (`U` open), then
`Q (q, w)` is uniformly small for `q ∈ K` and `w` small. -/
theorem exists_small_of_continuousOn {P F R : Type} [MetricSpace P] [NormedAddCommGroup F]
    [NormedAddCommGroup R] (Q : P × F → R) {U : Set P} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContinuousOn Q (U ×ˢ ball (0 : F) ρ)) {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ q ∈ K, Q (q, 0) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ε ≤ ρ ∧ ∀ q ∈ K, ∀ w : F, ‖w‖ < ε → ‖Q (q, w)‖ < η := by
  have hO : IsOpen (U ×ˢ ball (0 : F) ρ) := hU.prod isOpen_ball
  obtain ⟨O, hOo, hOeq⟩ := (_root_.continuousOn_iff'.1 hQ) (ball 0 η) isOpen_ball
  let O' := O ∩ (U ×ˢ ball (0 : F) ρ)
  have hO' : IsOpen O' := hOo.inter hO
  have hKO : K ×ˢ ({0} : Set F) ⊆ O' := by
    rintro ⟨q, w⟩ ⟨hq, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    have hmem : (q, (0 : F)) ∈ U ×ˢ ball (0 : F) ρ := ⟨hKU hq, mem_ball_self hρ⟩
    have h1 : (q, (0 : F)) ∈ Q ⁻¹' ball 0 η ∩ (U ×ˢ ball (0 : F) ρ) := by
      refine ⟨?_, hmem⟩
      rw [mem_preimage, hzero q hq]
      exact mem_ball_self hη
    rw [hOeq] at h1
    exact ⟨h1.1, hmem⟩
  obtain ⟨ε, hε, hsub⟩ := (hK.prod isCompact_singleton).exists_thickening_subset_open hO' hKO
  refine ⟨min ε ρ, lt_min hε hρ, min_le_right _ _, fun q hq w hw ↦ ?_⟩
  have hmem : (q, w) ∈ Metric.thickening ε (K ×ˢ ({0} : Set F)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(q, 0), ⟨hq, mem_singleton _⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
    exact hw.trans_le (min_le_left _ _)
  have h2 := hsub hmem
  have h3 : (q, w) ∈ O ∩ (U ×ˢ ball (0 : F) ρ) := h2
  rw [← hOeq] at h3
  have h4 := h3.1
  rw [mem_preimage, mem_ball_zero_iff] at h4
  exact h4

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "incl" => sphereProductInclusion (Dart E)
local notation "Iₛ" => sphereProductModel (Dart E)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

/-- **(2b) The value field by inverse tube reading** for the selected native local model. -/
theorem exists_valueField (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ ρ > (0 : ℝ), ∃ Q : ((Fin (n + 1) → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)) ×
        (Dart E → Vec3) → (Dart E → EuclideanSpace ℝ (Fin 2)),
      (∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y : ℂ, ∀ m : Dart E → UnitSphere,
        ‖incl m - incl (u.toFun y)‖ < ε → ‖Q (M.A.features y, incl m - incl (u.toFun y))‖ < η) ∧
      ∀ f : ℂ → Dart E → UnitSphere, ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f d₀.val.surface →
        (∀ y ∈ d₀.val.surface, ‖incl (f y) - incl (u.toFun y)‖ < ρ) →
        ContDiffOn ℝ ∞ (fun y ↦ Q (M.A.features y, incl (f y) - incl (u.toFun y)))
            d₀.val.surface ∧
          (∀ y ∈ d₀.val.surface,
            Q (M.A.features y, incl (f y) - incl (u.toFun y)) ∈ ball 0 M.T.radius ∧
            M.T.tube (y, Q (M.A.features y, incl (f y) - incl (u.toFun y))) = f y) ∧
          ∀ i : Fin (n + 1), ∀ y ∈ d₀.val.side i,
            f y ∈ V2.decoratedLabels G (FloerGeometry.sideLabels X i) →
            Q (M.A.features y, incl (f y) - incl (u.toFun y)) ∈
              GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide i y := by
  classical
  obtain ⟨r, Cr, hr, -, hInj, e, he, -⟩ :=
    M.A.exists_tube_radius G φ (FloerGeometry.sideLabels X)
  set r₀ := min r M.T.radius with hr₀def
  have hr₀ : 0 < r₀ := lt_min hr M.T.radius_pos
  obtain ⟨ρ, U, Q, hρ, hU, hRange, hQ, hZero, hRec⟩ :=
    exists_graphPolygonRotatedTube_recovery G φ (FloerGeometry.sideLabels X) (u.toFun 0) hr₀
  -- recovery for the reference field (as in `exists_tube_recovery`)
  have hRecA : ∀ w ∈ d₀.val.surface, ∀ y : Dart E → UnitSphere, ‖incl y - incl (u.toFun w)‖ < ρ →
      Q (M.A.features w, incl y - incl (u.toFun w)) ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r₀ ∧
        M.A.tube G φ (FloerGeometry.sideLabels X)
          (w, Q (M.A.features w, incl y - incl (u.toFun w))) = y := by
    intro w hw y hy
    have h := hRec (M.A.parameters w) y
    rw [show graphPolygonRotatedTube G φ (FloerGeometry.sideLabels X) (u.toFun 0)
        (M.A.parameters w) 0 = u.toFun w from M.A.tube_zero G φ (FloerGeometry.sideLabels X) hw] at h
    exact h hy
  have hRangeA : range M.A.features ⊆ U := M.A.features_range_subset.trans hRange
  have hZeroA : ∀ w, Q (M.A.features w, 0) = 0 := fun w ↦ hZero (M.A.parameters w)
  have hVert : ∀ w v, v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r → Injective
      (mfderiv 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) Iₛ
        (fun a ↦ M.A.tube G φ (FloerGeometry.sideLabels X) (w, a)) v) := by
    intro w v hv
    rw [← he w v hv]
    exact (e w v hv).injective
  obtain ⟨εb, hεb, hεbρ, hBdry⟩ := GraphPolygonReferenceField.exists_tube_recovery_boundary_radius
    G φ (FloerGeometry.sideLabels X) M.A u.onSide hρ hInj hVert Q hRangeA hQ.continuousOn hZeroA
    (fun w hw y hy ↦ ⟨(ball_subset_ball (min_le_left _ _)) (hRecA w hw y hy).1,
      (hRecA w hw y hy).2⟩)
  refine ⟨εb, hεb, Q, ?_, ?_⟩
  · intro η hη
    have := compactSpace_rotations'
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hK : IsCompact (range (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E))) :=
      isCompact_range graphPolygonRotationParameters.continuous
    obtain ⟨ε, hε, hερ, hsmall⟩ := exists_small_of_continuousOn Q hU hρ hQ.continuousOn hK hRange
      (fun q hq ↦ by obtain ⟨p, rfl⟩ := hq; exact hZero p) hη
    exact ⟨ε, hε, fun y m hm ↦ hsmall _ (M.A.features_range_subset ⟨y, rfl⟩) _ hm⟩
  intro f hf hclose
  have hcloseρ : ∀ y ∈ d₀.val.surface, ‖incl (f y) - incl (u.toFun y)‖ < ρ :=
    fun y hy ↦ (hclose y hy).trans_le hεbρ
  have hfi : ContDiffOn ℝ ∞ (fun y ↦ incl (f y)) d₀.val.surface :=
    contMDiffOn_iff_contDiffOn.1 ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hf)
  have hui : ContDiffOn ℝ ∞ (fun y ↦ incl (u.toFun y)) d₀.val.surface :=
    contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn u.smooth)
  refine ⟨?_, ?_, ?_⟩
  · exact hQ.comp (M.A.contDiffOn_features.prodMk (hfi.sub hui))
      (fun y hy ↦ ⟨hRangeA ⟨y, rfl⟩, mem_ball_zero_iff.2 (hcloseρ y hy)⟩)
  · intro y hy
    obtain ⟨h1, h2⟩ := hRecA y hy (f y) (hcloseρ y hy)
    refine ⟨(ball_subset_ball (min_le_right _ _)) h1, ?_⟩
    rw [M.tube_eq]
    exact h2
  · intro i y hy hfy
    have hsupp : f y ∈ (graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).support := by
      rw [graphBranes_support]
      exact hfy
    have hys : y ∈ d₀.val.surface := d₀.val.side_subset_surface i hy
    exact hBdry i y hy (f y) hsupp (hclose y hys)

end JainFirst.Unconditional.Polygon.Recover
