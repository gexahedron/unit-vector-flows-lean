module

public import JainFirst.Floer.V5.Native.GraphPolygonSelectedUniversal
public import JainFirst.NativeInterface.V2.GraphPolygonAffineCenteredTests
public import JainFirst.NativeInterface.V2.GraphPolygonSeedCoefficient
public import JainFirst.NativeInterface.PolygonAffineJointSurjection
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-! Joint surjectivity of the actual completed graph polygon operator with the selected coherent Hamiltonian parameters. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold Matrix.Norms.Operator TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace JainFirst.Floer.V5.Native

open NativeInterface NativeInterface.V2 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3500000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → HamiltonianSeedParameters →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,HamiltonianSeedParameters →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Tube" => A.tube G φ labels
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

local notation "Λ" => HamiltonianSeedParameters
local notation "M" => (D → UnitSphere)
local notation "I₁" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) Iₛ)
local notation "Covector" => (ℂ →L[ℝ] ℝ)
local notation "Field" => C^∞⟮I₁, OnePoint ℂ × M; 𝓘(ℝ,Covector), Covector⟯
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree

local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ
local notation "GeomSeed" a:max => blockSeedParameterGeometry (fun r t z x ↦ κ r z x t)
  (blockSeedParameterCoefficients_smooth_of_CLM κ hκ) (Geom) a
local notation "Q" a:max => FloerGeometry.polygonData (GeomSeed a) n X (Subtype.val d₀)

/-- At the true chart center the full derivative is onto the original native
target, once the fixed-parameter derivative has the native Fredholm property. -/
theorem surjective_graphPolygonAffineSection_joint_of_fredholm
    (hTube : T.tube = (Tube))
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    (window : Lp ℝ p (μ)) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hWin : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (hCenter : (0, Center) ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (FiniteSet U r))
    (hH : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) (FiniteSet U r))
    (f : ℕ → Field) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (hTag : ∀ r s j ζ x, κ r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
      if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (param : Λ) :
    let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
    let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH.continuousOn base
    let c : (W) × B := (0,Center)
    (∀ a, sectionMap (a,c) =ᵐ[(Sₐ).measure] fun z ↦
      T.weightedFrame 0 u z ((Q a).residualAlong u z ((Sₐ).first z))) →
    (fderiv ℝ (fun b ↦ sectionMap (param,b)) c).IsFredholm →
    Surjective (fderiv ℝ sectionMap (param,c)) := by
  dsimp only
  let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
    ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
  let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH.continuousOn base
  let c : (W) × B := (0,Center)
  let C := polygonParameterOperator (Sₐ) d₀.val p F (bg j) (readV) window
    ((HC) ∘ (reassoc)) (FiniteSet U r) hH.continuousOn c
  let L₀ := fderiv ℝ (fun b ↦ sectionMap (param,b)) c
  intro hPhysical hFredholm
  have hOpen : IsOpen (FiniteSet U r) := (hU.prod isOpen_ball).preimage
    (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).continuous
  have hBase : DifferentiableAt ℝ base c :=
    ((contDiffOn_polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window hOpen h₀ h₁).contDiffAt
      ((isOpen_polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) hOpen).mem_nhds hCenter)).differentiableAt
      (by simp)
  obtain ⟨Jc,Bc,hJc,hBc,hSq,hTest⟩ := exists_graphPolygonAffine_center_tests
    G φ labels hn d₀ δ A P J hJ degree X T hTube j hJet hU hr hGuard window hCenter
      h₀ h₁ hH param χ hχ hWin
  apply surjective_fderiv_polygonAffineParameterSection_joint (Sₐ) d₀.val p F (bg j) (readV) window
    hOpen hH base param c hCenter hBase
  change Surjective (L₀.coprod C)
  refine surjective_graphPolygonSelectedUniversal G φ labels hn d₀ δ A P J hJ degree X T κ hκ hTube hu
    param (sectionMap (param,c)) L₀ C hFredholm Jc Bc hJc hBc hSq hTest hp hpt hq hqt f w hw hDense hTag ?_
  intro a
  rw [← polygonAffineParameterSection_add_right (Sₐ) d₀.val p F (bg j) (readV) window
    hH.continuousOn base param a c]
  exact hPhysical (param+a)

end JainFirst.Floer.V5.Native
