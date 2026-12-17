module

public import JainFirst.Pairwise.GraphVertexNativeMaslov
public import JainFirst.DiscAreaClass
public import JainFirst.Floer.GraphStageSphereArea
public import JainFirst.Floer.StableDiscs
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.Pairwise.NativeVertexAreaSupport
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.Disc

/-!
# Physical energy and the actual native graph vertex Maslov

The literal support integration formula applies to every smooth original
disc. The actual determinant calibration gives monotonicity on the full
integral class. Positivity supplies the sharp tame energy and Maslov gaps.
For the round structure, the complete native Maslov-two disc has its original
single-vertex class and whole-map reconstruction at its own boundary value.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeVertexArea NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [DecidableEq E] in
/-- Physical integration of every smooth original graph vertex disc
equals `2π` times its original integer degree sum. -/
theorem graphVertexDisc_area
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    u.area (sphereProductForm (Dart E)) =
      (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ u.relClass e : ℤ) : ℝ) := by
  let := nativeVertexSupportCharts G φ
  let := nativeVertexSupport_isManifold G φ
  let := nativeVertexSupport_compactSpace G φ
  have hL : IsSmoothEmbedding (nativeVertexModel V) (sphereProductModel (Dart E)) ∞
      (Subtype.val : G.vertexConstraint → Dart E → UnitSphere) := by
    rw [← nativeVertexSupportDiffeomorph_val G φ]
    exact isSmoothEmbedding_comp_diffeomorph (nativeVertexSupportDiffeomorph G φ)
      (nativeVertexParam_isLagrangianEmbedding G φ).isSmoothEmbedding
  have h := DiscAreaComparison.area_eq_relativeArea hL
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (vertex_support_form_zero G φ) u
  change u.area (sphereProductForm (Dart E)) = nativeVertexSupportArea G φ u.relClass at h
  rw [h, nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees]

/-- Monotonicity is an identity of the physical integral and the actual
squared tangent determinant winding on the same original full class. -/
theorem graphVertexDisc_area_eq_pi_nativeMaslov
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    u.area (sphereProductForm (Dart E)) =
      Real.pi * (mixedStageDiscMaslov G φ none u.relClass : ℝ) := by
  rw [graphVertexDisc_area G φ, mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
  push_cast
  ring

/-- The native Maslov-two and physical area-`2π` conditions are identical
for every smooth original disc, independently of its holomorphic structure. -/
theorem graphVertexDisc_area_eq_two_pi_iff
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    u.area (sphereProductForm (Dart E)) = 2 * Real.pi ↔
      mixedStageDiscMaslov G φ none u.relClass = 2 := by
  rw [graphVertexDisc_area_eq_pi_nativeMaslov G φ]
  constructor
  · intro h
    have hR : (mixedStageDiscMaslov G φ none u.relClass : ℝ) = 2 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hR
  · intro h
    rw [h]
    norm_num
    ring

omit [DecidableEq E] in
include φ in
/-- The original physical area has the integer `2π` period. -/
theorem graphVertexDisc_area_mem_two_pi
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    ∃ n : ℤ, u.area (sphereProductForm (Dart E)) = (2 * Real.pi) * (n : ℝ) :=
  ⟨∑ e : E, vertexDegrees G φ u.relClass e, graphVertexDisc_area G φ u⟩

omit [DecidableEq E] in
include φ in
/-- Constancy on the whole closed source forces zero area through the
original full relative class. -/
theorem graphVertexDisc_area_zero_of_not_nonconstant
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) (hu : ¬ u.Nonconstant) :
    u.area (sphereProductForm (Dart E)) = 0 := by
  rw [graphVertexDisc_area G φ, disc_relClass_eq_zero_of_not_nonconstant u hu, map_zero]
  change (2 * Real.pi) * ((∑ _e : E, (0 : ℤ) : ℤ) : ℝ) = 0
  simp

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

omit [DecidableEq E] in
include φ in
/-- Every nonconstant vertex disc costs at least `2π` for every tame
structure on the original graph product. -/
theorem graphVertexDisc_two_pi_le_area_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
    (hu : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area (sphereProductForm (Dart E)) := by
  obtain ⟨n, hn⟩ := graphVertexDisc_area_mem_two_pi G φ u.val
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u hJ hu
  rw [hn] at hp ⊢
  have hnR : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hnI : (0 : ℤ) < n := by exact_mod_cast hnR
  have hge : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  nlinarith [Real.pi_pos]

/-- The actual native determinant is nonnegative on every tame
holomorphic original vertex disc. -/
theorem graphVertexNativeMaslov_nonneg_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J) :
    0 ≤ mixedStageDiscMaslov G φ none u.val.relClass := by
  have h := u.area_nonneg hJ
  rw [graphVertexDisc_area_eq_pi_nativeMaslov G φ] at h
  have hR : (0 : ℝ) ≤ (mixedStageDiscMaslov G φ none u.val.relClass : ℝ) :=
    nonneg_of_mul_nonneg_right h Real.pi_pos
  exact_mod_cast hR

/-- For a tame original vertex disc, native Maslov zero is equivalent
to constancy of its entire original closed map. -/
theorem graphVertexNativeMaslov_zero_iff_constant_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J) :
    mixedStageDiscMaslov G φ none u.val.relClass = 0 ↔ ¬ u.val.Nonconstant := by
  constructor
  · intro h hn
    have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u hJ hn
    rw [graphVertexDisc_area_eq_pi_nativeMaslov G φ, h, Int.cast_zero, mul_zero] at hp
    exact lt_irrefl _ hp
  · intro h
    rw [disc_relClass_eq_zero_of_not_nonconstant u.val h, map_zero]

/-- Every nonconstant tame original vertex disc has actual native
determinant Maslov at least two. -/
theorem graphVertexNativeMaslov_two_le_of_nonconstant
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
    (hu : u.val.Nonconstant) : 2 ≤ mixedStageDiscMaslov G φ none u.val.relClass := by
  have h := graphVertexDisc_two_pi_le_area_of_tame G φ hJ u hu
  rw [graphVertexDisc_area_eq_pi_nativeMaslov G φ] at h
  have hR : (2 : ℝ) ≤ (mixedStageDiscMaslov G φ none u.val.relClass : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hR

omit [DecidableEq E] in
include φ in
/-- Below the first area period, the entire original integral relative
class vanishes; no quotient of the degree lattice is substituted. -/
theorem graphVertexDisc_small_area_relClass_zero
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
    (hu : u.val.area (sphereProductForm (Dart E)) < 2 * Real.pi) :
    u.val.relClass = 0 := by
  apply disc_relClass_eq_zero_of_not_nonconstant
  intro hn
  exact hu.not_ge (graphVertexDisc_two_pi_le_area_of_tame G φ hJ u hn)

omit [DecidableEq E] in
include φ in
/-- In a finite family of actual tame discs of total physical area `2π`,
one original disc carries all the area and every other closed map is constant. -/
theorem graphVertexDiscFamily_unique_nonconstant_at_two_pi {ι : Type} [Fintype ι]
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : ι → HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
    (hE : ∑ i, (u i).val.area (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ i, (u i).val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      (u i).val.Nonconstant ∧ ∀ j, j ≠ i → ¬ (u j).val.Nonconstant := by
  have ha (i : ι) := (u i).area_nonneg hJ
  have hda (i : ι) (hi : 0 < (u i).val.area (sphereProductForm (Dart E))) :
      2 * Real.pi ≤ (u i).val.area (sphereProductForm (Dart E)) := by
    apply graphVertexDisc_two_pi_le_area_of_tame G φ hJ
    by_contra hn
    exact hi.ne' (graphVertexDisc_area_zero_of_not_nonconstant G φ (u i).val hn)
  obtain ⟨i, hi, hrest, _⟩ := exists_single_disc_at_two_pi
    (a := fun i ↦ (u i).val.area (sphereProductForm (Dart E)))
    (b := fun _ : Empty ↦ (0 : ℝ)) ha (fun _ ↦ le_rfl) hda
    (fun j ↦ j.elim) (by simpa using hE)
  refine ⟨i, hi, ?_, ?_⟩
  · by_contra hn
    have hz := graphVertexDisc_area_zero_of_not_nonconstant G φ (u i).val hn
    rw [hi] at hz
    linarith [Real.pi_pos]
  · intro j hj hn
    have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos (u j) hJ hn
    rw [hrest j hj] at hp
    exact lt_irrefl _ hp

/-- Every actual round native Maslov-two disc has one of the original
full diagonal insertion classes, at any fixed complementary support point. -/
theorem graphVertexNative_round_class
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ none u.val.relClass = 2) (p : G.vertexConstraint) :
    ∃ v i, u.val.relClass = graphVertexDiscClass G φ v i p := by
  let w : discBoundary := ⟨1, by simp⟩
  let a : MarkedDisc (potentialProductStructure (Dart E)) 1 u.val.relClass :=
    ⟨u, rfl, ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  let q : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) (u.val.eval w) :=
    ⟨⟨u.val.relClass, hμ⟩, ⟨Quotient.mk _ a, rfl⟩⟩
  let vi := graphVertexNativeMaslovTwoFibreEquiv G φ (u.val.eval w) q
  refine ⟨vi.1, vi.2, ?_⟩
  exact (graphVertexNativeMaslovTwoFibreEquiv_class G φ (u.val.eval w) q).trans
    (graphVertexDiscClass_eq G φ vi.1 vi.2 (u.val.eval w) p)

/-- The whole actual round native Maslov-two map is its original moving
vertex projection inserted at its own boundary evaluation; every other
vertex projection is constant on the entire closed disc. -/
theorem graphVertexNative_round_single_factor
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ none u.val.relClass = 2) (w : discBoundary) :
    ∃ v i, u.val.relClass = graphVertexDiscClass G φ v i (u.val.eval w) ∧
      EqOn u.val (vertexDiscInsertion G φ v (u.val.eval w)
        (vertexDiscProjection G φ v u.val)) closedDisc ∧
      ∀ v', v' ≠ v → ¬ (vertexDiscProjection G φ v' u.val).Nonconstant := by
  obtain ⟨v, i, hi⟩ := graphVertexNative_round_class G φ u hμ (u.val.eval w)
  let a : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i (u.val.eval w)) :=
    ⟨u, hi, ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  refine ⟨v, i, hi, ?_, ?_⟩
  · exact graphVertexMarked_reconstruct G φ v i (u.val.eval w) a
  · exact graphVertexMarked_inactive_constant G φ v i (u.val.eval w) a

/-- Precisely the original full diagonal insertion classes are realized
among all native determinant Maslov-two round marked classes. -/
theorem graphVertexNativeMaslovTwoClass_has_disc_iff (B : DiscClass G.vertexConstraint)
    (hμ : mixedStageDiscMaslov G φ none B = 2) (p : G.vertexConstraint) :
    Nonempty (DiscModuli (potentialProductStructure (Dart E)) 1 B) ↔
      ∃ v i, B = graphVertexDiscClass G φ v i p := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨r, _⟩ := Quotient.exists_rep q
    have hr : mixedStageDiscMaslov G φ none r.map.val.relClass = 2 := by
      rw [r.class_eq]
      exact hμ
    obtain ⟨v, i, hi⟩ := graphVertexNative_round_class G φ r.map hr p
    exact ⟨v, i, r.class_eq.symm.trans hi⟩
  · rintro ⟨v, i, rfl⟩
    exact ⟨(graphVertexClassEvaluationHomeomorph G φ v i p).symm p⟩

/-- In every realized full native Maslov-two class, the actual original
marked quotient evaluates homeomorphically to the original graph vertex support. -/
theorem graphVertexNativeMaslovTwoClass_evaluation_homeomorph
    (B : DiscClass G.vertexConstraint) (hμ : mixedStageDiscMaslov G φ none B = 2)
    (q : DiscModuli (potentialProductStructure (Dart E)) 1 B) :
    ∃ h : DiscModuli (potentialProductStructure (Dart E)) 1 B ≃ₜ G.vertexConstraint,
      ∀ u, h u = DiscModuli.eval 0 u := by
  obtain ⟨p⟩ : Nonempty G.vertexConstraint := ⟨DiscModuli.eval 0 q⟩
  obtain ⟨v, i, rfl⟩ := (graphVertexNativeMaslovTwoClass_has_disc_iff G φ B hμ p).1 ⟨q⟩
  exact ⟨graphVertexClassEvaluationHomeomorph G φ v i p,
    graphVertexClassEvaluationHomeomorph_apply G φ v i p⟩

/-- Every realized full native Maslov-two vertex class contributes
exactly one original marked conformal orbit through every original support point. -/
theorem graphVertexNativeMaslovTwoClass_fibre_card
    (B : DiscClass G.vertexConstraint) (hμ : mixedStageDiscMaslov G φ none B = 2)
    (q : DiscModuli (potentialProductStructure (Dart E)) 1 B) (p : G.vertexConstraint) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure (Dart E)) B p) = 1 := by
  obtain ⟨v, i, rfl⟩ := (graphVertexNativeMaslovTwoClass_has_disc_iff G φ B hμ p).1 ⟨q⟩
  exact graphVertexClassFibre_card G φ v i p p

end JainFirst.Pairwise.GraphCoefficients
