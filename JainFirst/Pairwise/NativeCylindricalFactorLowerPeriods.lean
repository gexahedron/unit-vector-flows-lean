module

public import JainFirst.Pairwise.NativeCylindricalFactorLower
public import JainFirst.Pairwise.NativeCylindricalFactorPeriods
public import JainFirst.Pairwise.NativeCylindricalFactorDiscArea
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# Even area periods of the original moved lower cylindrical brane

The complete original moved factor satisfies the actual `FactorEvenPeriods`
interface used by the bubble mass budget. The proof retains the same
Hamiltonian flow, selected edge, carrier, smooth-disc class and physical
integral; neither evenness nor a period normalization is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 GraphCoefficients.NativeVertexSupport
open CylindricalGraphBraneAttachment NativeCylindricalReindex
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "D" => Dart E
local notation "RD" => RemainingDart edge
local notation "Iπ" => sphereProductModel D
local notation "IV" => nativeVertexModel V
local notation "IC" => compactModel edge

include G φ in
/-- The actual regrouped relative integration pairing has integral `2π`
periods on every full relative class. -/
theorem regroupedTrineProduct_area_integralPeriod
    (β₀ : SmoothEmbedding IV Iπ ∞ (V → TrineLevel) (D → UnitSphere))
    (β₁ : SmoothEmbedding IV IC ∞ (V → TrineLevel) (Compact edge))
    (hβ : ∀ x, coordinateDiffeomorph edge (β₀ x) = β₁ x)
    (hvan₀ : mpullback IV Iπ β₀ (sphereProductForm D).val = 0)
    (hvan₁ : mpullback IV IC β₁ (compactForm edge).val = 0)
    (b : DiscClass (M := Compact edge) (range β₁)) :
    ∃ k : ℤ, factorArea (compactForm edge) (compactForm_closed edge) β₁ hvan₁ b =
      2 * Real.pi * (k : ℝ) := by
  let r := factorPairIso (coordinateDiffeomorph edge) β₀ β₁ hβ
  obtain ⟨b₀, hb₀⟩ := (TopPair.singularHomologyMapIso Zₘ r 2).toLinearEquiv.surjective b
  change TopPair.singularHomologyMap r.hom Zₘ 2 b₀ = b at hb₀
  rw [← hb₀]
  have h := factorArea_transport (coordinateDiffeomorph edge) β₀ β₁ hβ (sphereProductForm D)
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) hvan₀
    (compactForm edge) (compactForm_closed edge) hvan₁ (coordinates_form_pullback edge) b₀
  change factorArea (compactForm edge) (compactForm_closed edge) β₁ hvan₁
    (TopPair.singularHomologyMap r.hom Zₘ 2 b₀) = _ at h
  rw [h]
  exact trineProduct_area_integralPeriod G φ β₀ hvan₀ b₀

/-- The lower period premise of the actual cylindrical bubble mass budget,
proved for the existing moved lower embedding and the original compact form.
The statement is the exact unfolded `FactorEvenPeriods` interface, so the
geometric proof does not import the later analytic bubble-budget module. -/
theorem movedLower_factorEvenPeriods (P : StripData (sphereProductForm D)) :
    ∃ μ : DiscClass (M := Compact edge) (range (movedLowerEmbedding G φ edge P)) →+ ℤ,
      (∀ b, Even (μ b)) ∧ ∀ u : Disc IC (range (movedLowerEmbedding G φ edge P)),
        u.area (compactForm edge) = Real.pi * (μ u.relClass : ℝ) := by
  let β := movedLowerEmbedding G φ edge P
  let hv := movedLower_form_zero G φ edge P
  let area : DiscClass (M := Compact edge) (range β) →+ ℝ :=
    (factorArea (compactForm edge) (compactForm_closed edge) β hv).hom.toAddMonoidHom
  have hperiod (b : DiscClass (M := Compact edge) (range β)) :
      ∃ k : ℤ, area b = 2 * Real.pi * (k : ℝ) := by
    have hv₀ : mpullback IV Iπ (flowedVertexEmbedding G φ P) (sphereProductForm D).val = 0 :=
      mpullback_eq_zero_of_isLagrangianMap (sphereProductForm_isSymplectic D).isNondegenerate
        (chordFlowForward_lagrangianEmbedding P (sphereProductForm_isSymplectic D)
          (nativeVertexParam_isLagrangianEmbedding G φ) 1).isLagrangianMap
    exact regroupedTrineProduct_area_integralPeriod G φ edge (flowedVertexEmbedding G φ P)
      β (fun _ ↦ rfl) hv₀ hv b
  obtain ⟨μ, hμ, harea⟩ := exists_even_area_character area hperiod
  refine ⟨μ, hμ, ?_⟩
  intro u
  exact (factor_disc_area_eq β (compactForm edge) (compactForm_closed edge) hv u).trans
    (harea u.relClass)

end JainFirst.Pairwise.NativeCylindricalFactor
