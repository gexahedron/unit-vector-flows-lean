module

public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedPoisson
import all JainFirst.Unconditional.Extraction.EnergyArea.SelectedTerms
import all JainFirst.Unconditional.Extraction.EnergyArea.CurvatureTerms
import all JainFirst.Unconditional.Extraction.EnergyArea.AnnulusIntegrals
import all JainFirst.Unconditional.Extraction.EnergyArea.Assembly

/-!
# The uniform curvature cost of the selected geometry (package EA-1)

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g after (8.12) ("the integral is
bounded independently of the map") and §9i, Lemma 9.5 (consistency: on the thin parts the data are
the strip data): for each arity and labels the curvature of the selected perturbation datum has
an integrable majorant whose integral is bounded **uniformly over all marked domains**, including
domains arbitrarily close to degeneration.

The proof: at a point `z` of the disc, with half-plane coordinate `w = W(z)` and `A = dW(z)`,

`|R(z, p)| ≤ κ ‖A‖² · curvatureDensity (marks) w`  (`selectedGeometry_curvature_le`),

where the exterior derivative is bounded by `SelectedTerms.selectedForm_hasFDerivAt_alt_le` and the
Poisson part by `SelectedPoisson.selectedForm_poisson_le`; `κ` depends only on the arity, the labels
and the seed parameter (compactness bounds of `SeedBounds`). Since `‖A‖² ≤ |det A|`, the change of
variables (`HalfPlaneJacobian.integrableOn_jacobian_and_le`) and the scale-invariant integral bound
of the density (`AnnulusIntegrals.integrable_curvatureDensity_and_le`) give the majorant
`g = κ |det dW| · curvatureDensity ∘ W` with `∫ g ≤ κ · curvatureDensityBound n` for every domain.

Main result: `selectedGeometry_uniformCurvatureCost : UniformCurvatureCost (selectedGeometry G φ a)`
for every seed parameter `a` (arity one: `selectedGeometry_curvatureCost_unary`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)

/-- A finite family of monotone bounds has a common bound. -/
theorem exists_common_bound {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i C C', C ≤ C' → P i C → P i C') (h : ∀ i, ∃ C, 0 ≤ C ∧ P i C) :
    ∃ C, 0 ≤ C ∧ ∀ i, P i C := by
  classical
  choose C hC0 hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i ↦ hmono i _ _ ?_ (hC i)⟩
  exact Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)

theorem sphereProductForm_isNondegenerate :
    (sphereProductForm (Dart E)).IsNondegenerate :=
  SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

variable {n : ℕ}

theorem selectedHamiltonian_smooth (X : Fin (n + 1) → Option V2.Label) (B : ConsecutiveMarkBlock n) :
    ContMDiff (𝓘(ℝ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      ((blockPairData (Polygon.selectedPair G φ) X B).hamiltonian) :=
  (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian.contMDiff

/-- **The constants of the selected data at fixed arity, labels and seed parameter.** -/
theorem exists_selected_constants (a : Λ) (X : Fin (n + 1) → Option V2.Label) :
    ∃ Hmax Cη P1 P2 : ℝ, 0 ≤ Hmax ∧ 0 ≤ Cη ∧ 0 ≤ P1 ∧ 0 ≤ P2 ∧
      (∀ B : ConsecutiveMarkBlock n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        |(blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, x)| ≤ Hmax) ∧
      (∀ r ∈ Finset.Icc 2 n, ∀ ζ ∈ coreDisc, ∀ x, ‖Polygon.selectedSeed E r a ζ x‖ ≤ Cη ∧
        ‖fderiv ℝ (fun ζ ↦ Polygon.selectedSeed E r a ζ x) ζ‖ ≤ Cη) ∧
      (∀ B : ConsecutiveMarkBlock n, ∀ r ∈ Finset.Icc 2 n, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ ζ ∈ coreDisc, ∀ (u : ℂ) (x : Mₛ),
        |(sphereProductForm (Dart E)).poissonBracket
          (fun y ↦ (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, y))
          (fun y ↦ Polygon.selectedSeed E r a ζ y u) x| ≤ P1 * ‖u‖) ∧
      (∀ r ∈ Finset.Icc 2 n, ∀ r' ∈ Finset.Icc 2 n, ∀ ζ ∈ coreDisc, ∀ ζ' ∈ coreDisc,
        ∀ (u u' : ℂ) (x : Mₛ),
        |(sphereProductForm (Dart E)).poissonBracket (fun y ↦ Polygon.selectedSeed E r a ζ y u)
          (fun y ↦ Polygon.selectedSeed E r' a ζ' y u') x| ≤ P2 * ‖u‖ * ‖u'‖) := by
  have hσ := sphereProductForm_isNondegenerate (E := E)
  have hmem {r : ℕ} (hr : r ∈ Finset.Icc 2 n) : r < n + 1 := by
    have := (Finset.mem_Icc.mp hr).2; omega
  obtain ⟨Hmax, hH0, hH⟩ := exists_common_bound
    (fun (B : ConsecutiveMarkBlock n) C ↦ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      |(blockPairData (Polygon.selectedPair G φ) X B).hamiltonian (t, x)| ≤ C)
    (fun _ _ _ hle h t ht x ↦ (h t ht x).trans hle)
    (fun B ↦ exists_hamiltonian_bound (selectedHamiltonian_smooth G φ X B).continuous)
  obtain ⟨Cη, hC0, hC⟩ := exists_common_bound
    (fun (i : Fin (n + 1)) C ↦ ∀ ζ ∈ coreDisc, ∀ x,
      ‖Polygon.selectedSeed E i a ζ x‖ ≤ C ∧
        ‖fderiv ℝ (fun ζ ↦ Polygon.selectedSeed E i a ζ x) ζ‖ ≤ C)
    (fun _ _ _ hle h ζ hζ x ↦ ⟨(h ζ hζ x).1.trans hle, (h ζ hζ x).2.trans hle⟩)
    (fun i ↦ exists_seed_bounds (η := Polygon.selectedSeed E i a) (selectedSeed_smooth' a i))
  obtain ⟨P1, hP10, hP1⟩ := exists_common_bound
    (fun (q : ConsecutiveMarkBlock n × Fin (n + 1)) P ↦ ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ coreDisc,
      ∀ (u : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ (blockPairData (Polygon.selectedPair G φ) X q.1).hamiltonian (t, y))
        (fun y ↦ Polygon.selectedSeed E q.2 a ζ y u) x| ≤ P * ‖u‖)
    (fun _ _ _ hle h t ht ζ hζ u x ↦ (h t ht ζ hζ u x).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
    (fun q ↦ exists_poisson_neck_seed_bound hσ (selectedHamiltonian_smooth G φ X q.1)
      (η := Polygon.selectedSeed E q.2 a) (selectedSeed_smooth' a q.2))
  obtain ⟨P2, hP20, hP2⟩ := exists_common_bound
    (fun (q : Fin (n + 1) × Fin (n + 1)) P ↦ ∀ ζ ∈ coreDisc, ∀ ζ' ∈ coreDisc,
      ∀ (u u' : ℂ) (x : Mₛ),
      |(sphereProductForm (Dart E)).poissonBracket
        (fun y ↦ Polygon.selectedSeed E q.1 a ζ y u)
        (fun y ↦ Polygon.selectedSeed E q.2 a ζ' y u') x| ≤ P * ‖u‖ * ‖u'‖)
    (fun _ _ _ hle h ζ hζ ζ' hζ' u u' x ↦ (h ζ hζ ζ' hζ' u u' x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        (norm_nonneg _)))
    (fun q ↦ exists_poisson_seed_seed_bound hσ (η := Polygon.selectedSeed E q.1 a)
      (η' := Polygon.selectedSeed E q.2 a) (selectedSeed_smooth' a q.1) (selectedSeed_smooth' a q.2))
  refine ⟨Hmax, Cη, P1, P2, hH0, hC0, hP10, hP20, hH, fun r hr ↦ hC ⟨r, hmem hr⟩,
    fun B r hr ↦ hP1 (B, ⟨r, hmem hr⟩), fun r hr r' hr' ↦ hP2 (⟨r, hmem hr⟩, ⟨r', hmem hr'⟩)⟩

/-- The density splits into the annulus part and the core-disc part. -/
theorem curvatureDensity_eq (x : Fin n → ℝ) (w : ℂ) :
    curvatureDensity x w =
      (∑ B : ConsecutiveMarkBlock n, blockAnnuli x B w / ‖w - x B.first‖ ^ 2) +
        ∑ B : ConsecutiveMarkBlock n, coreIndicator x B w / B.width x ^ 2 := by
  unfold curvatureDensity coreIndicator
  rw [Finset.sum_add_distrib]

theorem curvature_combine_aux {x y c1 c2 c3 A2 s1 s2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc3 : 0 ≤ c3) (hA2 : 0 ≤ A2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hx : |x| ≤ c1 * A2 * s1 + c2 * A2 * s2) (hy : |y| ≤ c3 * A2 * s2) :
    |x - y| ≤ (c1 + c2 + c3) * A2 * (s1 + s2) := by
  refine (abs_sub _ _).trans ?_
  have e1 : c1 * A2 * s1 ≤ (c1 + c2 + c3) * A2 * s1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA2) hs1
  have e2 : c2 * A2 * s2 + c3 * A2 * s2 ≤ (c1 + c2 + c3) * A2 * s2 := by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA2) hs2
  nlinarith

/-- **Pointwise curvature bound.** At a stable arity, at every point of the open disc and every
target point, the curvature of the selected datum is at most
`κ ‖dW(z)‖² · curvatureDensity (marks) (W z)`, with `κ` independent of the domain. -/
theorem selectedGeometry_curvature_le (a : Λ) (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (d : PolygonDomain n), ∀ z ∈ openDisc, ∀ p : Mₛ,
      |NativeCompactness.curvature ((Polygon.selectedGeometry G φ a).polygonData n X d) z p| ≤
        κ * ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 *
          curvatureDensity (finiteCoordinate d) (outputHalfPlaneCoordinate d z) := by
  obtain ⟨Hmax, Cη, P1, P2, hH0, hC0, hP10, hP20, hH, hC, hP1, hP2⟩ :=
    exists_selected_constants G φ a X
  have hM := maskSlope_nonneg
  have hS := seedSlope_nonneg n
  refine ⟨2 * Hmax * maskSlope / Real.pi + (n : ℝ) * (2 * 2 ^ n * (seedSlope n + 1) * Cη) +
    (2 * 2 ^ n * P1 + 4 ^ n * P2 * (n * Fintype.card (ConsecutiveMarkBlock n))) * n,
    by positivity, fun d z hz p ↦ ?_⟩
  have hK : ∀ᶠ w in 𝓝 z, ∀ x, ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm
      w x = selectedTermForm G φ a X d w x :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw x ↦
      selectedGeometry_form_eq_terms G φ a hn X d (openDisc_mem_surface d hw) x
  obtain ⟨T, hT, hTb⟩ := selectedForm_hasFDerivAt_alt_le G φ a X d hz p hC0 hH hC
  have hP := selectedForm_poisson_le G φ a (by omega) X d hz p hP10 hP20 hP1 hP2
  rw [curvature_eq_alt_sub_poissonBracket _ hK hT, curvatureDensity_eq]
  exact curvature_combine_aux (by positivity) (by positivity) (by positivity) (sq_nonneg _)
    (Finset.sum_nonneg fun B _ ↦ div_nonneg (blockAnnuli_nonneg _ _ _) (sq_nonneg _))
    (Finset.sum_nonneg fun B _ ↦ div_nonneg (coreIndicator_nonneg _ _ _) (sq_nonneg _)) hTb hP

/-- **EA-1: the uniform curvature cost of the selected geometry**, for every seed parameter.
For each arity `n ≥ 1` and labels there is one constant `C` such that for every marked domain the
curvature of the selected datum has an integrable majorant on the open disc with integral at most
`C`, uniformly in the target point (Seidel §8g after (8.12); §9i, Lemma 9.5). -/
theorem selectedGeometry_uniformCurvatureCost (a : Λ) :
    UniformCurvatureCost (Polygon.selectedGeometry G φ a) := by
  intro n hn X
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · exact selectedGeometry_curvatureCost_unary G φ a X
  obtain ⟨κ, hκ, hbound⟩ := selectedGeometry_curvature_le G φ a hn2 X
  refine ⟨κ * curvatureDensityBound n, fun d ↦ ?_⟩
  have hy := coordinate_strictMono d
  obtain ⟨hint, hle⟩ := integrable_curvatureDensity_and_le (finiteCoordinate d) hy.monotone
  obtain ⟨hJ, hJle⟩ := integrableOn_jacobian_and_le d (curvatureDensity_nonneg _) hint
  refine ⟨fun z ↦ κ * (|(fderiv ℝ (outputHalfPlaneCoordinate d) z).det| *
      curvatureDensity (finiteCoordinate d) (outputHalfPlaneCoordinate d z)),
    hJ.const_mul κ, ?_, fun z hz p ↦ ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hJle.trans hle) hκ
  · refine (hbound d z hz p).trans ?_
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_fderiv_sq_le_abs_det d hz)
      (curvatureDensity_nonneg _ _)) hκ

end JainFirst.Unconditional.Extraction.EnergyArea
