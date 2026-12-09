module

public import JainFirst.Pairwise.TrineHeightGluingComponents
public import JainFirst.Pairwise.TrineHeightGluingNonlinearBackground
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearReadout
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceWholeBackground
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# A whole-strip finite model for the actual trine splice

The original component jets, the literal middle first jet, and the smooth
overlap weights form one bounded background. Its coefficient functions
have one common compact range and one nonlinear remainder bound for all
sufficiently long necks.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Jets" => TrineSpatialJetFeatures
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

abbrev TrineGluingMiddleJetFeatures := PairFeatures × (Point →L[ℝ] PairFeatures)
abbrev TrineGluingWholeFeatures := Jets × Jets × TrineGluingMiddleJetFeatures × ℝ × ℝ

local notation "MiddleJet" => TrineGluingMiddleJetFeatures
local notation "Whole" => TrineGluingWholeFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace MiddleJet := FiniteDimensional.proper ℝ MiddleJet
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

/-- The complete principal coefficient in the common splice fibre. -/
def trineSpatialGluingWholePrincipal
    (f g : C(Square,P)) (D : StripData trineProductForm)
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre) : Whole × Fibre → Fibre →L[ℝ] Fibre :=
  assembleSpatialSpliceCoefficient
    (trineSpatialSpliceExteriorPrincipal f D eL)
    (trineSpatialSpliceExteriorPrincipal g D eR)
    (compactSplicePrincipal (compactChordSplice
      (trineGluingChordReadout f D ψ) (trineGluingChordReadout g D ψ) eL eR)
      (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph))

/-- The complete lower-order residual in the same splice fibre. -/
def trineSpatialGluingWholeResidual
    (f g : C(Square,P)) (D : StripData trineProductForm)
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre) : Whole × Fibre → Fibre :=
  assembleSpatialSpliceCoefficient
    (trineSpatialSpliceExteriorResidual f D eL)
    (trineSpatialSpliceExteriorResidual g D eR)
    (compactSpliceLowerOrder (compactChordSplice
      (trineGluingChordReadout f D ψ) (trineGluingChordReadout g D ψ) eL eR)
      (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph))

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D middle output) (v : Strip D input middle)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))

/-- The literal background keeps the original shifted component jets
and the complete clipped middle first jet. -/
def trineSpatialGluingWholeBackground
    (left right : Point →ᵇ Jets) (ℓ : ℝ) : Point →ᵇ Whole :=
  spatialSpliceWholeBackground left right
    (spatialSpliceMiddleBackground
      (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)) ℓ

theorem trineSpatialGluingWholeBackground_apply
    (left right : Point →ᵇ Jets) (ℓ : ℝ) (z : Point) :
    trineSpatialGluingWholeBackground u v T S left right ℓ z =
      (left (z+(ℓ,0)),right (z-(ℓ,0)),
        spatialSpliceMiddleBackground
          (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
          (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
          (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth) z,
        spatialSpliceExteriorWeight false z.1,spatialSpliceExteriorWeight true z.1) :=
  spatialSpliceWholeBackground_apply _ _ _ _ _

/-- Original component charts and the produced middle data give a single
finite coefficient domain with a quantitative fibre estimate. All
constants are independent of the neck length. -/
theorem exists_trineSpatialGluingWholeCoefficientBounds
    {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)
    (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
    {r : ℝ} (hr : 0 < r)
    (heL : MapsTo eL (ball 0 r) (ball 0 L.tube.radius))
    (heR : MapsTo eR (ball 0 r) (ball 0 R.tube.radius)) (hρ : r ≤ N.radius) :
    let G := trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR
    let F := trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
    ∃ (K U : Set Whole) (C : ℝ), IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ 0 ≤ C ∧
      ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r) ∧ ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r) ∧
      (∀ q ∈ K, ∀ x y : Fibre, x ∈ ball 0 (r/2) → y ∈ ball 0 (r/2) →
        ‖G (q,x)-G (q,y)‖ ≤ C*‖x-y‖ ∧
        ‖fiberHadamardFactor F (q,x)-fiberHadamardFactor F (q,y)‖ ≤ C*‖x-y‖) ∧
      ∀ᶠ ℓ : ℝ in atTop,
        let b := trineSpatialGluingWholeBackground u v T S L.background R.background ℓ
        closure (range b) ⊆ K ∧ b ∈ boundedCompositionDomain U ∧
          ContDiffOn ℝ ∞ (b : Point → Whole) openStrip := by
  intro G F
  let U : Set Whole := L.features ×ˢ R.features ×ˢ N.domain ×ˢ (univ : Set ℝ) ×ˢ (univ : Set ℝ)
  let K : Set Whole := closure (range L.background) ×ˢ closure (range R.background) ×ˢ
    N.compact ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hU : IsOpen U := L.features_open.prod (R.features_open.prod
    (N.domain_isOpen.prod (isOpen_univ.prod isOpen_univ)))
  have hK : IsCompact K := L.background.isBounded_range.isCompact_closure.prod
    (R.background.isBounded_range.isCompact_closure.prod
      (N.compact_isCompact.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKU : K ⊆ U := by
    intro q hq
    exact ⟨L.background_mem hq.1,R.background_mem hq.2.1,
      N.compact_subset hq.2.2.1,mem_univ _,mem_univ _⟩
  obtain ⟨hGL,hFL⟩ := contDiffOn_trineSpatialSpliceExteriorCoefficients u.map D eL
    L.principal_smooth L.zeroth_smooth heL
  obtain ⟨hGR,hFR⟩ := contDiffOn_trineSpatialSpliceExteriorCoefficients v.map D eR
    R.principal_smooth R.zeroth_smooth heR
  have hGM := N.principal_smooth.mono (prod_mono Subset.rfl (ball_subset_ball hρ))
  have hFM := N.lower_smooth.mono (prod_mono Subset.rfl (ball_subset_ball hρ))
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r) :=
    contDiffOn_assembleSpatialSpliceCoefficient _ _ _ hGL hGR hGM
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r) :=
    contDiffOn_assembleSpatialSpliceCoefficient _ _ _ hFL hFR hFM
  obtain ⟨C,hC,hLip⟩ := exists_spatialSplice_fibre_lipschitz_of_compact G F hK hU hKU hr hG hF
  refine ⟨K,U,C,hK,hU,hKU,hC,hG,hF,hLip,?_⟩
  filter_upwards [N.background_range] with ℓ hℓ
  let b := trineSpatialGluingWholeBackground u v T S L.background R.background ℓ
  have hb : closure (range b) ⊆ K := spatialSpliceWholeBackground_closure_range
    L.background R.background _ ℓ isClosed_closure isClosed_closure N.compact_isCompact.isClosed
    subset_closure subset_closure (subset_closure.trans hℓ)
  refine ⟨hb,hb.trans hKU,?_⟩
  apply contDiffOn_spatialSpliceWholeBackground
  · exact (contDiffOn_trineSpatialJetBackground u T L.background L.background_jet).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  · exact (contDiffOn_trineSpatialJetBackground v S R.background R.background_jet).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  · exact contDiffOn_spatialSpliceMiddleBackground _ _ ℓ _ _

end JainFirst.Pairwise.TrineAmbient
