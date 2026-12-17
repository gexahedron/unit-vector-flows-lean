module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! The moving-boundary graph construction at one tangent space.
The source graph is an almost complex curve for the original equation
in the chosen geometric coordinates; a large base area term absorbs
the horizontal-to-vertical contribution without changing that equation. -/

@[expose] public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The almost complex structure in the horizontal splitting with lift
`a ↦ (a, T a)`. This is the direct sum conjugated by a triangular shear. -/
def graphStructure (J₀ : AlmostComplexStructure U) (J₁ : AlmostComplexStructure V)
    (T : U →ₗ[ℝ] V) : AlmostComplexStructure (U × V) where
  toLinearMap := (J₀.toLinearMap.comp (LinearMap.fst ℝ U V)).prod
    ((J₁.toLinearMap.comp (LinearMap.snd ℝ U V - T.comp (LinearMap.fst ℝ U V))) +
      T.comp (J₀.toLinearMap.comp (LinearMap.fst ℝ U V)))
  square_neg := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change J₀ (J₀ p.1) = -p.1
      exact J₀.apply_apply p.1
    · change J₁ ((J₁ (p.2 - T p.1) + T (J₀ p.1)) - T (J₀ p.1)) +
        T (J₀ (J₀ p.1)) = -p.2
      rw [add_sub_cancel_right, J₀.apply_apply, J₁.apply_apply, map_neg]
      abel

theorem graphStructure_apply (J₀ : AlmostComplexStructure U) (J₁ : AlmostComplexStructure V)
    (T : U →ₗ[ℝ] V) (p : U × V) :
    graphStructure J₀ J₁ T p = (J₀ p.1, J₁ (p.2 - T p.1) + T (J₀ p.1)) := rfl

/-- In a graph chart the original inhomogeneous equation is exactly the
homogeneous equation on the graph, not merely an estimate on a projection. -/
theorem graphStructure_equation_iff (J₀ : AlmostComplexStructure U)
    (J₁ : AlmostComplexStructure V) (T : U →ₗ[ℝ] V)
    (s : U) (vₛ vₜ : V) :
    (J₀ s, vₜ) = graphStructure J₀ J₁ T (s, vₛ) ↔
      vₜ - T (J₀ s) = J₁ (vₛ - T s) := by
  rw [graphStructure_apply, Prod.mk.injEq]
  simp only [true_and]
  exact sub_eq_iff_eq_add.symm

/-- The product two-form evaluated on its graph complex rotation. -/
theorem graphStructure_product_pairing (J₀ : AlmostComplexStructure U)
    (J₁ : AlmostComplexStructure V) (T : U →ₗ[ℝ] V)
    (B₀ : LinearMap.BilinForm ℝ U) (B₁ : LinearMap.BilinForm ℝ V)
    (C : ℝ) (p : U × V) :
    C * B₀ p.1 (graphStructure J₀ J₁ T p).1 +
        B₁ p.2 (graphStructure J₀ J₁ T p).2 =
      C * B₀ p.1 (J₀ p.1) + B₁ p.2 (J₁ p.2) +
        B₁ p.2 (T (J₀ p.1) - J₁ (T p.1)) := by
  rw [graphStructure_apply]
  simp only [map_add, map_sub]
  ring

/-- Quantitative positivity of the graph form from the retained vertical
tameness and a bound on the mixed contribution on the confined region. -/
theorem graph_product_pairing_positive
    (J₀ : AlmostComplexStructure U) (J₁ : AlmostComplexStructure V) (T : U →ₗ[ℝ] V)
    (B₀ : LinearMap.BilinForm ℝ U) (B₁ : LinearMap.BilinForm ℝ V)
    {μ b C : ℝ} (hμ : 0 < μ) (hC : b ^ 2 / (2 * μ) + 1 ≤ C)
    (hB₀ : ∀ a, ‖a‖ ^ 2 ≤ B₀ a (J₀ a))
    (hB₁ : ∀ v, μ * ‖v‖ ^ 2 ≤ B₁ v (J₁ v))
    (hMix : ∀ a v, -(b * ‖a‖ * ‖v‖) ≤ B₁ v (T (J₀ a) - J₁ (T a)))
    (p : U × V) :
    ‖p.1‖ ^ 2 + (μ / 2) * ‖p.2‖ ^ 2 ≤
      C * B₀ p.1 (graphStructure J₀ J₁ T p).1 +
        B₁ p.2 (graphStructure J₀ J₁ T p).2 := by
  rw [graphStructure_product_pairing]
  let A := ‖p.1‖
  let B := ‖p.2‖
  have hY : b * A * B ≤ (μ / 2) * B ^ 2 + b ^ 2 / (2 * μ) * A ^ 2 := by
    have hnon := div_nonneg (sq_nonneg (μ * B - b * A)) (by positivity : 0 ≤ 2 * μ)
    have he : (μ * B - b * A) ^ 2 / (2 * μ) =
        (μ / 2) * B ^ 2 - b * A * B + b ^ 2 / (2 * μ) * A ^ 2 := by
      field_simp
      ring
    rw [he] at hnon
    linarith
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ b ^ 2 / (2 * μ) + 1).trans hC
  have h0 := mul_le_mul_of_nonneg_left (hB₀ p.1) hC0
  have h1 := hB₁ p.2
  have h2 := hMix p.1 p.2
  have h3 := mul_le_mul_of_nonneg_right hC (sq_nonneg A)
  change A ^ 2 + μ / 2 * B ^ 2 ≤ _
  linarith

/-- Pull back the actual vertical structure by the spatial derivative
of the fixed pointwise fibre gauge. -/
def pulledGraphStructure {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : AlmostComplexStructure E) (F : V ≃ₗ[ℝ] E) : AlmostComplexStructure V where
  toLinearMap := F.symm.toLinearMap.comp (J.toLinearMap.comp F.toLinearMap)
  square_neg := by
    apply LinearMap.ext
    intro a
    change F.symm (J (F (F.symm (J (F a))))) = -a
    rw [F.apply_symm_apply, J.apply_apply, map_neg, F.symm_apply_apply]

/-- The horizontal lift in the straightened graph includes both the
original Hamiltonian and the actual source derivative of the gauge. -/
def pulledGraphConnection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : V ≃ₗ[ℝ] E) (B : U →ₗ[ℝ] E) (t : U →ₗ[ℝ] ℝ) (X : E) : U →ₗ[ℝ] V :=
  F.symm.toLinearMap.comp (t.smulRight X - B)

/-- Chain-rule form of the exact graph equation. The auxiliary gauge
does not change the actual Floer equation that it represents. -/
theorem pulledGraph_equation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J₀ : AlmostComplexStructure U) (J : AlmostComplexStructure E)
    (F : V ≃ₗ[ℝ] E) (B : U →ₗ[ℝ] E) (t : U →ₗ[ℝ] ℝ) (X : E)
    (s : U) (vₛ vₜ : V) (hs : t s = 0) (ht : t (J₀ s) = 1)
    (he : B (J₀ s) + F vₜ - X = J (B s + F vₛ)) :
    (J₀ s, vₜ) = graphStructure J₀ (pulledGraphStructure J F)
      (pulledGraphConnection F B t X) (s, vₛ) := by
  rw [graphStructure_equation_iff]
  apply F.injective
  change F (vₜ - F.symm (t (J₀ s) • X - B (J₀ s))) =
    F (F.symm (J (F (vₛ - F.symm (t s • X - B s)))))
  rw [ht, hs, zero_smul, one_smul, map_sub, F.apply_symm_apply, F.apply_symm_apply, map_sub,
    F.apply_symm_apply]
  rw [show F vₛ - (0 - B s) = B s + F vₛ by abel, ← he]
  abel

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_product_pairing_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_product_pairing_positive

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.pulledGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.pulledGraph_equation
