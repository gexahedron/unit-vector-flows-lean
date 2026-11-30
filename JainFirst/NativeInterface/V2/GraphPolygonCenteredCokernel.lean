module

public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonCenteredCokernel
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual

/-! The actual centered graph polygon operator has a continuous weighted
cokernel representative with interior unique continuation. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Tube" => A.tube G φ labels
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Frz" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
/-- The graph polygon's exact centered derivative has the ordinary weighted
adjoint representation and interior continuation. -/
theorem exists_graphPolygon_center_cokernel
    (hTube : T.tube = (Tube)) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω)) (window : Lp ℝ p (μ))
    (hCenter : (0, Center) ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (FiniteSet U r))
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (ℓ : PolygonLp (V := Fibre) (Sₐ) p →L[ℝ] ℝ)
    (hℓ : ∀ v : (W) × B, ℓ (fderiv ℝ (polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV)
      window _ _ _ h₀.continuousOn h₁.continuousOn) (0,Center) v) = 0) :
    ∃ η : ℂ → Fibre →L[ℝ] ℝ, ContinuousOn η openDisc ∧ MemLp η q (Sₐ).measure ∧
      (∀ y : PolygonLp (V := Fibre) (Sₐ) p, ℓ y = ∫ w, η w (y w) ∂(Sₐ).measure) ∧
      ∀ W₀ : Set ℂ, IsOpen W₀ → W₀.Nonempty → W₀ ⊆ openDisc → EqOn η 0 W₀ → ℓ = 0 := by
  let a := (Center)
  let τ := (Mₐ).discTransport a
  let σ := (Mₐ).discTransportInverse a
  let Q (w : ℂ) := graphPolygonResidualInput hn d₀ δ A a w 0
  let Jc := (Jfr) ∘ Q
  let Bc := (fiberHadamardFactor (Frz)) ∘ Q
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hParam : a ∈ (Mₐ).transportParameters := harmonicNormalizedSource_center_mem hn d₀
  have hτ : EqOn τ id d₀.val.surface := harmonicNormalizedSource_center_id hn d₀
  have hi := (harmonicNormalizedSource_transport_realized hn d₀ hParam).2.1
  have hσ : EqOn σ id d₀.val.surface := by
    intro w hw
    have h : σ (τ w) = w := hi hw
    rw [show τ w = w from hτ hw] at h
    exact h
  have hDom : (Mₐ).domain a = d₀.val := harmonicNormalizedSource_center hn d₀
  have hOpen : IsOpen (FiniteSet U r) := (hU.prod isOpen_ball).preimage
    (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).continuous
  have hFeature (w : d₀.val.surface) : (reassoc) (a,(bg j) w) = Q w.val := by
    rw [graphPolygonSectionBackground_apply, harmonicBlockSourceFeature_apply, hJet w]
    rfl
  have hNear (w : d₀.val.surface) : (a,(bg j) w) ∈ FiniteSet U r := by
    have hm := hCenter (subset_closure (mem_range_self w))
    simpa only [relativeJetFeatures_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]
      using hm
  have hQMap : MapsTo Q openDisc (U ×ˢ ball (0 : Fibre) r) := by
    intro w hw
    let z : d₀.val.surface := ⟨w,DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw⟩
    change Q z.val ∈ _
    rw [← hFeature z]
    exact hNear z
  have hQ : ContDiffOn ℝ ∞ Q openDisc :=
    (contDiffOn_graphPolygonResidualInput hn d₀ δ A a).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun w hw ↦ ⟨DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw, mem_univ _⟩)
  have hJc : ContDiffOn ℝ ∞ Jc openDisc :=
    (contDiffOn_graphPolygonResidualComplex G φ labels (u 0) hn d₀ δ P X J hJ).comp hQ
      (fun w hw ↦ hGuard (hQMap hw))
  have hFrz := (contDiffOn_graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ).mono hGuard
  have hBc : ContDiffOn ℝ ∞ Bc openDisc :=
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr) hFrz).comp hQ hQMap
  have hSquare (w : ℂ) (hw : w ∈ openDisc) : Jc w * Jc w = -1 := by
    obtain ⟨e,he⟩ := T.exists_vertical_of_tube_eq hTube w 0 (mem_ball_self T.radius_pos)
    exact graphPolygonResidualComplex_input_sq G φ labels hn d₀ δ A P J hJ degree X hParam
      (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw) 0 e he
  apply exists_polygonSpatialSection_center_cokernel (Sₐ) d₀.val p F (bg j) (readV) window hS hτ hσ
    hOpen h₀ h₁ a hCenter ?_ Jc Bc hJc hBc hSquare ?_ hp hpt hq hqt ℓ hℓ
  · intro v w
    have hDiff := ((h₁ _ (hNear w)).contDiffAt (hOpen.mem_nhds (hNear w))).differentiableAt (by simp)
    rw [graphPolygonSectionBackground_apply] at hDiff
    rw [graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply]
    apply fderiv_polygonWindowCoefficient_vertical_zero a (harmonicBlockSourceFeature hn d₀ w,j w)
      0 (T.read v w) ?_ hDiff
    intro z
    rfl
  · intro w hw
    let z : d₀.val.surface := ⟨w,DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw⟩
    change (LC) ((reassoc) (a,(bg j) z)) = _
    rw [hFeature z, graphPolygonResidualLinearCoefficient,
      graphPolygonResidualPrincipal_input_eq G φ labels hn d₀ δ A P J hJ X hParam z.property,
      hDom]
    rfl

end JainFirst.NativeInterface.V2
