module

public import JainFirst.Pairwise.MixedStageStageMaslovDegree
public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageDiscSupport
public import JainFirst.Pairwise.GraphStageDiscDegrees
import all JainFirst.Pairwise.NativeStageActualArea

/-!
# Actual determinant Maslov, physical area, and the original stage discs

The Maslov homomorphism in every statement is the original squared tangent
determinant winding `mixedStageDiscMaslov`. Its now proved native degree
calibration identifies physical area with π times that integer, on the
same full integral class. No Maslov function or numerical calibration is
supplied. Positivity holds for any tame structure; the entire hemisphere
normal form uses the fixed round structure.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeGraphStage

open Floer Floer.V4 GraphCoefficients
open GraphCoefficients.NativeStageArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Actual determinant Maslov two is exactly original total degree one,
on every full relative class at every literal stage. -/
theorem maslov_two_iff_degree_one (s : Finset E) (B : DiscClass (edgeStage s)) :
    mixedStageDiscMaslov G φ (some s) B = 2 ↔ ∑ e : E, stageDegrees s B e = 1 := by
  rw [mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]
  omega

/-- The original physical support integration pairing is π times the
actual determinant winding, on the same integral relative class. -/
theorem relativeArea_eq_pi_mul_maslov (s : Finset E) (B : DiscClass (edgeStage s)) :
    nativeStageSupportArea s B = Real.pi * (mixedStageDiscMaslov G φ (some s) B : ℝ) := by
  rw [nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees,
    mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]
  push_cast
  ring

/-- Physical integration of any smooth original stage disc, without a
holomorphic hypothesis, reads its actual determinant Maslov integer. -/
theorem disc_area_eq_pi_mul_maslov (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    u.area (sphereProductForm (Dart E)) =
      Real.pi * (mixedStageDiscMaslov G φ (some s) u.relClass : ℝ) := by
  rw [graphStageDisc_area, mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]
  push_cast
  ring

/-- The original area-two-π and actual determinant-Maslov-two conditions
are equivalent on every original smooth stage disc. -/
theorem disc_maslov_two_iff_area_two_pi (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    mixedStageDiscMaslov G φ (some s) u.relClass = 2 ↔
      u.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
  rw [maslov_two_iff_degree_one, graphStageDisc_area_eq_two_pi_iff]

/-- Every actual inserted hemisphere has determinant Maslov two in the
full original stage relative group. -/
theorem hemisphere_maslov (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) :
    mixedStageDiscMaslov G φ (some s) (graphStageDiscClass s e he b k p) = 2 :=
  (maslov_two_iff_degree_one G φ s _).2
    (graphStageDiscClass_sum_stageDegrees s e he b k p)

/-- At the final all-antidiagonal stage the actual determinant Maslov
integer is divisible by four on every full relative class. -/
theorem univ_maslov_eq_four_mul (B : DiscClass (edgeStage (Finset.univ : Finset E))) :
    mixedStageDiscMaslov G φ (some Finset.univ) B =
      4 * ∑ e : E, stageDiagonalDegree Finset.univ e (Finset.mem_univ e) B := by
  rw [mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]
  simp_rw [graphStageDegrees_of_mem Finset.univ _ (Finset.mem_univ _)]
  rw [← Finset.mul_sum]
  ring

/-- The original Maslov homomorphism of the fully replaced stage misses
two on all classes, independently of any holomorphic representative. -/
theorem univ_maslov_ne_two (B : DiscClass (edgeStage (Finset.univ : Finset E))) :
    mixedStageDiscMaslov G φ (some Finset.univ) B ≠ 2 := by
  rw [univ_maslov_eq_four_mul]
  omega

section Tame

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

/-- Tameness makes the original determinant Maslov integer nonnegative
on every actual holomorphic disc. -/
theorem disc_maslov_nonneg (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) :
    0 ≤ mixedStageDiscMaslov G φ (some s) u.val.relClass := by
  have ha := u.area_nonneg hJ
  rw [disc_area_eq_pi_mul_maslov G φ] at ha
  have hm : (0 : ℝ) ≤ (mixedStageDiscMaslov G φ (some s) u.val.relClass : ℝ) :=
    nonneg_of_mul_nonneg_right ha Real.pi_pos
  exact_mod_cast hm

/-- The original closed disc is constant exactly when its actual
determinant Maslov integer is zero, for every tame target structure. -/
theorem disc_maslov_zero_iff_constant (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) :
    mixedStageDiscMaslov G φ (some s) u.val.relClass = 0 ↔ ¬ u.val.Nonconstant := by
  rw [← graphStageDisc_area_zero_iff_of_tame s hJ u, disc_area_eq_pi_mul_maslov G φ]
  simp [Real.pi_ne_zero]

/-- Every nonconstant original tame stage disc has actual determinant
Maslov at least two. -/
theorem two_le_disc_maslov (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hu : u.val.Nonconstant) :
    2 ≤ mixedStageDiscMaslov G φ (some s) u.val.relClass := by
  have ha := graphStageDisc_two_pi_le_area_of_tame s hJ u hu
  rw [disc_area_eq_pi_mul_maslov G φ] at ha
  have hm : (2 : ℝ) ≤ (mixedStageDiscMaslov G φ (some s) u.val.relClass : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hm

/-- Below actual Maslov two a tame original disc vanishes in its full
relative group, with no passage to its degree-vector quotient. -/
theorem disc_relClass_zero_of_maslov_lt_two (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hu : mixedStageDiscMaslov G φ (some s) u.val.relClass < 2) :
    u.val.relClass = 0 := by
  apply disc_relClass_eq_zero_of_not_nonconstant
  intro hn
  exact hu.not_ge (two_le_disc_maslov G φ s hJ u hn)

/-- The final stage has actual determinant minimal Maslov at least four,
uniformly over every tame target structure. -/
theorem univ_four_le_disc_maslov
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicDisc (sphereProductModel (Dart E))
      (edgeStage (Finset.univ : Finset E)) J) (hu : u.val.Nonconstant) :
    4 ≤ mixedStageDiscMaslov G φ (some Finset.univ) u.val.relClass := by
  have hp := two_le_disc_maslov G φ Finset.univ hJ u hu
  rw [univ_maslov_eq_four_mul] at hp ⊢
  omega

end Tame

/-- Every actual Maslov-two round disc has a full original hemisphere
class, at any fixed original point of the same stage. -/
theorem maslov_two_disc_class (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ (some s) u.val.relClass = 2) (p : edgeStage s) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool),
      u.val.relClass = graphStageDiscClass s e he b k p :=
  graphStageDisc_degreeOne_support s u ((maslov_two_iff_degree_one G φ s _).1 hμ) p

/-- The full original closed map of every actual Maslov-two round disc
is one literal Blaschke hemisphere with its own marked evaluation as
the unchanged constant complement. -/
theorem maslov_two_disc_normalForm (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ (some s) u.val.relClass = 2) (w : Circle) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool) (c : Circle) (a : Complex.UnitDisc),
      u.val.relClass = graphStageDiscClass s e he b k (u.val.eval w) ∧
      EqOn u.val
        (fun z ↦ Function.update (u.val.eval w).val (e,b)
          (OnePoint.homeomorphSphere ((EquatorDisc.standard k c) (blaschkeFactor (a : ℂ) z))))
        closedDisc :=
  graphStageDisc_areaTwoPi_normalForm s u
    ((disc_maslov_two_iff_area_two_pi G φ s u.val).1 hμ) w

end JainFirst.Pairwise.NativeGraphStage
