module

public import JainFirst.Unconditional.Polygon.Centre.SelectedCentre
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The selected native local model at a centre, with all its certificates retained

`SelectedLocalModel G φ hn X a d₀ x z u` records, for a native polygon `u` of
`selectedGeometry G φ a` on a normalized stable domain `d₀` with chords `x`, `z`, EVERY witness and
EVERY clause of `V4.exists_graphPolygonSeed_localModel` at the selected data (pair `selectedPair`,
seed coefficient `selectedSeedCoefficient`, weight `δ⋆ = selectedWeight`): the reference field `A`,
the feature jet `j`, the value tube `T` (with `T.tube = A.tube` and the two-sided vertical bound),
the coefficient window (`base`, `r`, `χ`, `window`), the smoothness certificates `h₀ h₁ hH₁` of the
three coefficient maps, the region and the LITERAL section
`SelectedLocalModel.sectionMap = polygonAffineParameterSection … (polygonSpatialSection …)`
(the quasilinear feature form, by definition), its smoothness, the centre residual, the centre zero,
the residual identity at every smooth tube point of the region, and native polygons at zeros.

`exists_selectedLocalModel`: such a model exists at every centre (no hypothesis).
This is the single shared construction for centre parity (C3) and tube recovery.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "κ⋆" => Polygon.selectedSeedCoefficient E

variable (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
  (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
  (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
  (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))

local notation "B" => (Fin (n - 2) → ℝ)
local notation "Z" => ((Fin (n + 1) → ℝ) × (Dt → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Features" => ((B × ℂ) × TJet)
local notation "labels" => FloerGeometry.sideLabels X
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "μₛ" => polygonSurfaceMeasure (Sₕ) d₀.val
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "Wₕ" A:max => PolygonW1p (Sₕ) d₀.val (planes A) 4
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ (δ⋆)
  (P⋆) X (J₀) (hJ)
local notation "WC" => graphPolygonResidualWindowCoefficient G φ (labels) (u.toFun 0) hn d₀ (δ⋆)
  (P⋆) X (J₀) (hJ)
local notation "HC" => graphPolygonSeedParameterCoefficient G φ (labels) (u.toFun 0) hn d₀ (δ⋆)
  (P⋆) (J₀) (hJ) X (κ⋆)
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ (δ⋆)
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j:max => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" A:max T:max => graphPolygonSectionRead hn d₀ (δ⋆) 4 (planes A)
  (PolygonValueTube.read T)

/-- The coefficient domain of the local model. -/
abbrev modelDomain (base : Set Features) (r : ℝ) : Set (B × ((ℂ × TJet) × Fibre)) :=
  (reassoc) ⁻¹' (base ×ˢ ball (0 : Fibre) r)

/-- The region of the local model. -/
abbrev modelRegion (A : GraphPolygonReferenceField d₀.val u.toFun) (j : d₀.val.surface →ᵇ TJet)
    (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
    (base : Set Features) (r : ℝ) : Set ((Wₕ A) × B) :=
  polygonSpatialRegion (Sₕ) d₀.val 4 (planes A) (bg j) (readV A T) (modelDomain (n := n) base r)

/-- The literal section of the local model (quasilinear feature form, by definition). -/
abbrev modelSection (A : GraphPolygonReferenceField d₀.val u.toFun) (j : d₀.val.surface →ᵇ TJet)
    (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
    (base : Set Features) (r : ℝ) (window : Lp ℝ 4 (μₛ))
    (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (modelDomain (n := n) base r))
    (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (modelDomain (n := n) base r))
    (hH₁ : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) (modelDomain (n := n) base r)) :
    Λ × ((Wₕ A) × B) → PolygonLp (V := Fibre) (Sₕ) 4 :=
  polygonAffineParameterSection (Sₕ) d₀.val 4 (planes A) (bg j) (readV A T) window hH₁.continuousOn
    (polygonSpatialSection (Sₕ) d₀.val 4 (planes A) (bg j) (readV A T) window ((LC) ∘ (reassoc))
      ((WC) ∘ (reassoc)) (modelDomain (n := n) base r) h₀.continuousOn h₁.continuousOn)

/-- **The selected native local model at the centre `(a, d₀, x, z, u)`**: every witness and clause
of `V4.exists_graphPolygonSeed_localModel` at the selected data. -/
structure SelectedLocalModel where
  /-- The reference field. -/
  A : GraphPolygonReferenceField d₀.val u.toFun
  /-- The feature first jet. -/
  j : d₀.val.surface →ᵇ TJet
  /-- The value tube. -/
  T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4
  /-- The open coefficient base. -/
  base : Set Features
  /-- The coefficient fibre radius. -/
  r : ℝ
  /-- The seed window cutoff. -/
  χ : ℂ → ℝ
  /-- The weighted seed window. -/
  window : Lp ℝ 4 (μₛ)
  tube_eq : T.tube = A.tube G φ (labels)
  vertical_bound : ∃ C : ℝ, 0 < C ∧ ∀ w v (hv : v ∈ ball (0 : Fibre) T.radius) (k : Fibre),
    ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv k)‖ ≤ C * ‖k‖ ∧
    ‖k‖ ≤ C * ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv k)‖
  jet_eq : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₕ) A.features w.val
  isOpen_base : IsOpen base
  r_pos : 0 < r
  r_le_radius : r ≤ T.radius
  guard : base ×ˢ ball (0 : Fibre) r ⊆ (Ω)
  χ_smooth : ContDiff ℝ ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ (range d₀.val.puncture)ᶜ
  window_eq : window =ᵐ[(μₛ)] fun w ↦ (Sₕ).weight w.val * χ w.val
  isOpen_region : IsOpen (modelRegion G φ a hn X d₀ x z u A j T base r)
  centre_mem : ((0 : Wₕ A), Center) ∈ modelRegion G φ a hn X d₀ x z u A j T base r
  region_subset : modelRegion G φ a hn X d₀ x z u A j T base r ⊆ T.region ((Src).transportParameters)
  h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (modelDomain (n := n) base r)
  h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (modelDomain (n := n) base r)
  hH₁ : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) (modelDomain (n := n) base r)
  smooth : ContDiffOn ℝ ∞ (modelSection G φ a hn X d₀ x z u A j T base r window h₀ h₁ hH₁)
    ((univ : Set Λ) ×ˢ modelRegion G φ a hn X d₀ x z u A j T base r)
  centre_residual : ∀ param : Λ,
    modelSection G φ a hn X d₀ x z u A j T base r window h₀ h₁ hH₁ (param, (0, Center)) =ᵐ[(Sₕ).measure]
      fun w ↦ T.weightedFrame 0 u.toFun w
        (((selectedGeometry G φ param).polygonData n X d₀.val).residualAlong u.toFun w
          ((Sₕ).first w))
  centre_zero : modelSection G φ a hn X d₀ x z u A j T base r window h₀ h₁ hH₁ (a, (0, Center)) = 0
  residual : ∀ b ∈ modelRegion G φ a hn X d₀ x z u A j T base r, ∀ (ξ : ℂ → Fibre),
    ContDiffOn ℝ ∞ ξ d₀.val.surface →
    (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₕ).measure] weightedJet (Sₕ) d₀.val ξ →
    ∀ param : Λ,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
        ((Src).domain b.2).surface ∧
      modelSection G φ a hn X d₀ x z u A j T base r window h₀ h₁ hH₁ (param, b) =ᵐ[(Sₕ).measure]
        fun w ↦ (Sₕ).weight w • T.transportedFrame b.1 ((Src).discTransport b.2)
          ((Src).discTransportInverse b.2) w
          (((selectedGeometry G φ param).polygonData n X ((Src).domain b.2)).residualAlong
            (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
            (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w ((Sₕ).first w)))
  zeros : ∀ b ∈ modelRegion G φ a hn X d₀ x z u A j T base r, ∀ param : Λ,
    modelSection G φ a hn X d₀ x z u A j T base r window h₀ h₁ hH₁ (param, b) = 0 →
      ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
      ∃ w : Floer.Polygon ((selectedGeometry G φ param).polygonData n X ((Src).domain b.2))
        ((V2.decoratedLabels G) ∘ (labels)) ((selectedGeometry G φ a).endPaths X x z),
        w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2

namespace SelectedLocalModel

variable {G φ a hn X d₀ x z u}
variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- The chart state space `W^{1,4}_{δ⋆}` of the model. -/
abbrev W : Type := Wₕ M.A

/-- The region of the model. -/
abbrev region : Set (M.W × B) := modelRegion G φ a hn X d₀ x z u M.A M.j M.T M.base M.r

/-- The literal universal section of the model. -/
abbrev sectionMap : Λ × (M.W × B) → PolygonLp (V := Fibre) (Sₕ) 4 :=
  modelSection G φ a hn X d₀ x z u M.A M.j M.T M.base M.r M.window M.h₀ M.h₁ M.hH₁

/-- The literal fixed-domain derivative at the centre (the operator of package C3). -/
abbrev centreDerivative : M.W →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  (((fderiv ℝ M.sectionMap (a, ((0 : M.W), Center))).comp
    (ContinuousLinearMap.inr ℝ Λ (M.W × B))).comp (ContinuousLinearMap.inl ℝ M.W B))

end SelectedLocalModel

include x z in
/-- **Existence of the selected native local model at every centre.** -/
theorem exists_selectedLocalModel : Nonempty (SelectedLocalModel G φ a hn X d₀ x z u) := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, hNorm, hJet, hU, hr, hrT, hGuard, hχC, hχCompact,
    hχSupp, hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, hMark, hZero0, hRes, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ (selectedPair G φ) (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) (selectedDegree G φ) (Polygon.selectedSeedCoefficient E)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u (selectedWeight G φ)
      (selectedWeight_pos G φ) (fun a b t ht ↦ selectedPair_freezeSmooth_ends G φ a b t ht)
  exact ⟨⟨A, j, T, base, r, χ, window, hTube, hNorm, hJet, hU, hr, hrT, hGuard, hχC, hχCompact,
    hχSupp, hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, hMark, hZero0, hRes, hZeros⟩⟩

end JainFirst.Unconditional.Polygon.Capping
