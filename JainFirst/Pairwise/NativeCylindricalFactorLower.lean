module

public import JainFirst.Pairwise.NativeCylindricalFactorTrine
public import JainFirst.Pairwise.NativeCylindricalFactorTransport
public import JainFirst.Pairwise.NativeCylindricalFactorWinding
public import JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse
public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Area--Maslov calibration of the original moved cylindrical lower factor

The factor is precisely the existing `movedLowerEmbedding`: the original
vertex trine product, the prescribed forward Hamiltonian flow, and the
original selected-edge coordinate map. The full integral relative identity
is proved using actual relative integration and the actual squared complex
tangent determinant. No factor monotonicity, numerical Maslov agreement,
Hamiltonian determinant naturality or relative-class generation is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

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
local notation "Ambient" => (D → UnitSphere)
local notation "Iπ" => sphereProductModel D
local notation "IV" => nativeVertexModel V
local notation "IC" => compactModel edge
local notation "Fₖ" => (ℂ × ℂ) × (RD → ℂ)
local notation "Yₖ" => RiemannSphereProduct × (RD → OnePoint ℂ)
local notation "C₀" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "C₁" => coordDetCore (F := Fₖ) (compactComplexCoordinates edge)

/-- The actual regrouped compact form is closed. -/
theorem compactForm_closed : mextDeriv (compactForm edge).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    ((isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).prod
      (sphereProductForm_isSymplectic RD)).isClosed

/-- The prescribed coordinate map preserves the original rough two-form. -/
theorem coordinates_form_pullback :
    mpullback Iπ IC (coordinateDiffeomorph edge) (compactForm edge).val =
      (sphereProductForm D).val := by
  have h := congrArg (fun form : SmoothTwoForm Iπ (D → UnitSphere) ↦ form.val)
    (coordinates_mpullback edge)
  rw [SmoothForm.coe_mpullback] at h
  exact h

local instance calibratedLowerCoordinates : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (RD → ℂ) (RD → OnePoint ℂ)

local instance calibratedLowerManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × ℂ)) (I' := 𝓘(ℂ, RD → ℂ))
    RiemannSphereProduct (RD → OnePoint ℂ)

include G φ in
/-- The area--winding identity for every actual nonzero section after the
prescribed selected-edge regrouping of an embedded trine product. -/
theorem regroupedTrineProduct_area_eq_winding
    (β₀ : SmoothEmbedding IV Iπ ∞ (V → TrineLevel) Ambient)
    (β₁ : SmoothEmbedding IV IC ∞ (V → TrineLevel) (Compact edge))
    (hβ : ∀ x, coordinateDiffeomorph edge (β₀ x) = β₁ x)
    (hvan₀ : mpullback IV Iπ β₀ (sphereProductForm D).val = 0)
    (hvan₁ : mpullback IV IC β₁ (compactForm edge).val = 0)
    (sec : ∀ p : Compact edge, (C₁).Fiber p)
    (hsec : Continuous fun p ↦ (⟨p, sec p⟩ : (C₁).TotalSpace))
    (hnz : ∀ p : range β₁, sec p.val ≠ 0)
    (b : DiscClass (M := Compact edge) (range β₁)) :
    factorArea (compactForm edge) (compactForm_closed edge) β₁ hvan₁ b =
      Real.pi * (complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of (Compact edge)) (range β₁)) (C := C₁) sec hsec hnz) b : ℝ) := by
  let f := coordinateDiffeomorph edge
  let r := factorPairIso f β₀ β₁ hβ
  have hST : ∀ p : Ambient, p ∈ range β₀ ↔ f p ∈ range β₁ := by
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hβ x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, f.injective ((hβ x).trans hx)⟩
  obtain ⟨b₀, hb₀⟩ := (TopPair.singularHomologyMapIso Zₘ r 2).toLinearEquiv.surjective b
  change TopPair.singularHomologyMap r.hom Zₘ 2 b₀ = b at hb₀
  rw [← hb₀]
  let t := inverseBundleSection (X := TopCat.of Ambient) (Y := TopCat.of (Compact edge)) C₀ C₁ f.toHomeomorph
    (edgeInverseDeterminantFibreEquiv edge) sec
  have ht : Continuous fun p ↦ (⟨p, t p⟩ : (C₀).TotalSpace) :=
    continuous_inverseBundleSection (X := TopCat.of Ambient) (Y := TopCat.of (Compact edge)) C₀ C₁ f.toHomeomorph
      (edgeInverseDeterminantFibreEquiv edge)
      (continuous_edgeInverseDeterminantFibreEquiv edge) sec hsec
  have htnz : ∀ p : range β₀, t p.val ≠ 0 :=
    inverseBundleSection_ne_zero (X := TopCat.of Ambient) (Y := TopCat.of (Compact edge)) C₀ C₁ f.toHomeomorph
      (edgeInverseDeterminantFibreEquiv edge) (range β₀) (range β₁) hST sec hnz
  have hw := inverseBundleSection_winding (X := TopCat.of Ambient) (Y := TopCat.of (Compact edge)) C₀ C₁ f.toHomeomorph
    (edgeInverseDeterminantFibreEquiv edge)
    (continuous_edgeInverseDeterminantFibreEquiv edge)
    (range β₀) (range β₁) hST sec hsec hnz b₀
  calc
    _ = factorArea (sphereProductForm D)
        ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β₀ hvan₀ b₀ :=
      factorArea_transport f β₀ β₁ hβ (sphereProductForm D)
        ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) hvan₀
        (compactForm edge) (compactForm_closed edge) hvan₁ (coordinates_form_pullback edge) b₀
    _ = Real.pi * (complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of Ambient) (range β₀)) (C := C₀) t ht htnz) b₀ : ℝ) :=
      trineProduct_area_eq_winding G φ β₀ hvan₀ t ht htnz b₀
    _ = _ := by
      rw [hw]
      rfl

/-- The same original vertex parametrization after the prescribed original
forward Hamiltonian flow, before the selected edge is regrouped. -/
def flowedVertexEmbedding (P : StripData (sphereProductForm D)) :
    SmoothEmbedding IV Iπ ∞ (V → TrineLevel) Ambient :=
  SmoothEmbedding.ofIsSmoothEmbedding (chordFlow P 0 1 ∘ vertexBraneParam G φ)
    (chordFlowForward_lagrangianEmbedding P (sphereProductForm_isSymplectic D)
      (nativeVertexParam_isLagrangianEmbedding G φ) 1).isSmoothEmbedding

/-- The exact cylindrical lower factor has ambient double lifts on its full
integral relative homology, retaining the original flow and carrier. -/
theorem movedLower_relative_double_lifts
    (P : StripData (sphereProductForm D))
    (b : DiscClass (M := Compact edge) (range (movedLowerEmbedding G φ edge P))) :
    ∃ a : ↥((TopCat.toSSet.obj (TopCat.of (Compact edge))).homology Zₘ 2),
      (TopPair.ofSubset (X := TopCat.of (Compact edge))
        (range (movedLowerEmbedding G φ edge P))).singularHomologyπ Zₘ 2 a = (2 : ℕ) • b :=
  embeddedTrineProduct_relative_double_lifts
    (movedLowerEmbedding G φ edge P).isSmoothEmbedding.isEmbedding b

/-- Isotropy of the exact existing moved lower embedding for the actual
regrouped compact form. -/
theorem movedLower_form_zero (P : StripData (sphereProductForm D)) :
    mpullback IV IC (movedLowerEmbedding G φ edge P) (compactForm edge).val = 0 := by
  change mpullback IV IC (movedLowerParam G φ edge P) (compactForm edge).val = 0
  exact mpullback_eq_zero_of_isLagrangianMap
    ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic RD).isNondegenerate)
    (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap

/-- Full lower-factor Maslov--area calibration for the actual moved vertex
brane. This is definitionally the existing `LowerFactorMaslovArea` premise
at its actual source, without importing the later analytic reduction. -/
theorem movedLower_factorMaslovArea (P : StripData (sphereProductForm D)) :
    FactorMaslovArea (F := Fₖ) (compactForm edge) (compactForm_closed edge)
      (compactComplexCoordinates edge) (movedLowerEmbedding G φ edge P)
      (movedLower_form_zero G φ edge P) := by
  intro _R₀ _h₀ _hReal sec hsec hnz _hray b
  have hv : mpullback IV Iπ (flowedVertexEmbedding G φ P) (sphereProductForm D).val = 0 :=
    mpullback_eq_zero_of_isLagrangianMap (sphereProductForm_isSymplectic D).isNondegenerate
      (chordFlowForward_lagrangianEmbedding P (sphereProductForm_isSymplectic D)
        (nativeVertexParam_isLagrangianEmbedding G φ) 1).isLagrangianMap
  exact regroupedTrineProduct_area_eq_winding G φ edge (flowedVertexEmbedding G φ P)
    (movedLowerEmbedding G φ edge P) (fun _ ↦ rfl) hv
    (movedLower_form_zero G φ edge P) sec hsec hnz b

end JainFirst.Pairwise.NativeCylindricalFactor
