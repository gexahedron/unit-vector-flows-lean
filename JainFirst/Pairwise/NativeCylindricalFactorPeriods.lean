module

public import JainFirst.Pairwise.NativeCylindricalFactorTrine
import all JainFirst.Pairwise.NativeGraphVertexActualArea
import all JainFirst.Pairwise.NativeVertexAreaSupport
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea

/-!
# Even area periods of actual embedded trine products

The full relative integration pairing takes values in `2πℤ`: twice every
relative class lifts to an ambient class, whose actual sphere-product area
is in `4πℤ`. This supplies the additive area character needed by the bubble
mass budget. The separate Maslov calibration keeps its actual determinant
winding; no character chosen here is substituted into that calibration.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 GraphCoefficients GraphCoefficients.NativeVertexArea
open GraphCoefficients.NativeVertexSupport JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iπ" => sphereProductModel D
local notation "IV" => nativeVertexModel V

omit [DecidableEq E] in
include G φ in
/-- The area of every full relative class on an actual embedded trine
product is an integral multiple of `2π`, using the actual ambient degrees. -/
theorem trineProduct_area_integralPeriod
    (β : SmoothEmbedding IV Iπ ∞ (V → TrineLevel) (D → UnitSphere))
    (hvan : mpullback IV Iπ β (sphereProductForm D).val = 0)
    (b : DiscClass (M := D → UnitSphere) (range β)) :
    ∃ k : ℤ, factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan b =
        2 * Real.pi * (k : ℝ) := by
  let := factorCharts β
  let := factor_isManifold β
  let := factor_sigmaCompact β
  let := nativeVertexSupportCharts G φ
  let := nativeVertexSupport_isManifold G φ
  let := nativeVertexSupport_sigmaCompactSpace G φ
  obtain ⟨a, ha⟩ := embeddedTrineProduct_relative_double_lifts β.isSmoothEmbedding.isEmbedding b
  have h := relativeArea_absolute_agreement
    (factor_contMDiff_val β) Topology.IsEmbedding.subtypeVal
    (vertex_support_inclusion_smooth G φ) Topology.IsEmbedding.subtypeVal
    (sphereProductForm D)
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed)
    (factor_pullback_zero β (sphereProductForm D) hvan) (vertex_support_form_zero G φ) a
  change factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan
        ((TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) (range β)).singularHomologyπ Zₘ 2 a) =
      nativeVertexSupportArea G φ ((vertexPair G).singularHomologyπ Zₘ 2 a) at h
  have hd := ConcreteCategory.congr_hom (vertexDegrees_absolute G φ) a
  change vertexDegrees G φ ((vertexPair G).singularHomologyπ Zₘ 2 a) = ambientDegrees a at hd
  rw [ha, map_nsmul, nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees, hd] at h
  have hsum : (∑ e : E, ambientDegrees a e) =
      2 * ∑ e : E, (dartDegree (e, false) a + dartDegree (e, true) a) := by
    calc
      _ = ∑ e : E, 2 * (dartDegree (e, false) a + dartDegree (e, true) a) := by
        apply Finset.sum_congr rfl
        intro e _he
        exact ambientDegrees_apply a e
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hsum] at h
  refine ⟨∑ e : E, (dartDegree (e, false) a + dartDegree (e, true) a), ?_⟩
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  push_cast at h ⊢
  nlinarith

/-- Discrete integration periods determine an additive even integer
character. This is the area-period interface, independent of any Maslov
choice or geometric section. -/
theorem exists_even_area_character {A : Type} [AddCommGroup A]
    (area : A →+ ℝ) (hperiod : ∀ b : A, ∃ k : ℤ, area b = 2 * Real.pi * (k : ℝ)) :
    ∃ μ : A →+ ℤ, (∀ b, Even (μ b)) ∧ ∀ b, area b = Real.pi * (μ b : ℝ) := by
  let k : A → ℤ := fun b ↦ (hperiod b).choose
  have hk (b : A) : area b = 2 * Real.pi * (k b : ℝ) := (hperiod b).choose_spec
  have hkzero : k 0 = 0 := by
    have h := hk 0
    rw [map_zero] at h
    have he : (k 0 : ℝ) = 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast he
  have hkadd (b c : A) : k (b + c) = k b + k c := by
    have hb := hk b
    have hc := hk c
    have hbc := hk (b + c)
    rw [map_add] at hbc
    have he : (k (b + c) : ℝ) = (k b : ℝ) + (k c : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast he
  let μ : A →+ ℤ := {
    toFun := fun b ↦ 2 * k b
    map_zero' := by rw [hkzero, mul_zero]
    map_add' := by intro b c; rw [hkadd, mul_add] }
  refine ⟨μ, fun b ↦ ⟨k b, by change 2 * k b = k b + k b; ring⟩, ?_⟩
  intro b
  change area b = Real.pi * ((2 * k b : ℤ) : ℝ)
  rw [hk]
  push_cast
  ring

end JainFirst.Pairwise.NativeCylindricalFactor
