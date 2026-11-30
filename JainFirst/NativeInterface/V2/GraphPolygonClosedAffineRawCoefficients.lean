module

public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonTransportedWeakCRClosed
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! The exact closed-surface weak equation of the completed graph polygon,
with its smooth coefficient domain and genuine target-frame readback. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3900000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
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
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
/-- The concrete closed-surface coefficients of the literal graph tube are smooth on a genuine relative neighborhood. -/
theorem exists_graphPolygonClosedAffineRawCoefficients
    (hTube : T.tube = (Tube))
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (b : (W) × B) (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (hParam : b.2 ∈ (Mₐ).transportParameters)
    {K : Base × Fibre → Y →L[ℝ] (ℝ →L[ℝ] Fibre)}
    (hK : ContDiffOn ℝ ∞ K (U ×ˢ ball (0 : Fibre) r)) (param : Y) :
    let e := (Mₐ).domain b.2
    let σ := (Mₐ).discTransportInverse b.2
    let J₁ (z : ℂ) (x : Fibre) := (Jfr) (graphPolygonResidualInput hn d₀ δ A b.2 (σ z) x)
    let R₁ (z : ℂ) (x : Fibre) :=
      let q := graphPolygonResidualInput hn d₀ δ A b.2 (σ z) x
      fiberHadamardFactor (Frz) q x + (WC) q (χ (σ z)) + K q param (χ (σ z))
    ∃ U' : Set (ℂ × Fibre), IsOpen U' ∧
      ContDiffOn ℝ ∞ (uncurry J₁) (U' ∩ (e.surface ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (uncurry R₁) (U' ∩ (e.surface ×ˢ univ)) ∧
      (∀ q ∈ U' ∩ (e.surface ×ˢ univ), J₁ q.1 q.2 * J₁ q.1 q.2 = -1) ∧
      ∀ z ∈ e.surface, (z,(T.valueAt b.1 ∘ σ) z) ∈ U' := by
  let σ := (Mₐ).discTransportInverse b.2
  let e := (Mₐ).domain b.2
  let a := T.valueAt b.1
  let q (w : ℂ) (x : Fibre) := graphPolygonResidualInput hn d₀ δ A b.2 w x
  let J₁ (z : ℂ) (x : Fibre) := (Jfr) (q (σ z) x)
  let R₁ (z : ℂ) (x : Fibre) := fiberHadamardFactor (Frz) (q (σ z) x) x +
    (WC) (q (σ z) x) (χ (σ z)) + K (q (σ z) x) param (χ (σ z))
  obtain ⟨_, _, _, _, _, hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ hParam
  have hMapsInv : MapsTo σ e.surface d₀.val.surface := (Mₐ).discTransportInverse_mapsTo hParam
  have hInside (w : ℂ) (hw : w ∈ d₀.val.surface) : q w (a w) ∈ U ×ˢ ball 0 r := by
    let z : d₀.val.surface := ⟨w, hw⟩
    have h := hb (subset_closure (mem_range_self z))
    change (reassoc) (relativeJetFeatures (bg j) (readV) b z) ∈ U ×ˢ ball 0 r at h
    rw [relativeJetFeatures_apply, graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply,
      Prod.mk_add_mk, add_zero, zero_add] at h
    change (((b.2, harmonicBlockSourceFeature hn d₀ z), j z), T.read b.1 z) ∈ U ×ˢ ball 0 r at h
    rwa [harmonicBlockSourceFeature_apply, hJet z, ← T.valueAt_eq hw] at h
  let f (y : ℂ × Fibre) := q (σ y.1) y.2
  let W₀ : Set (ℂ × Fibre) := e.surface ×ˢ univ
  have hMapσ : MapsTo (fun y : ℂ × Fibre ↦ (σ y.1,y.2)) W₀ (d₀.val.surface ×ˢ univ) :=
    fun y hy ↦ ⟨hMapsInv hy.1, mem_univ _⟩
  have hσW : ContDiffOn ℝ ∞ (fun y : ℂ × Fibre ↦ σ y.1) W₀ :=
    hσ.comp contDiffOn_fst (fun y hy ↦ hy.1)
  have hF : ContDiffOn ℝ ∞ f W₀ :=
    (contDiffOn_graphPolygonResidualInput hn d₀ δ A b.2).comp (hσW.prodMk contDiffOn_snd) hMapσ
  obtain ⟨U',hU',hUeq⟩ := continuousOn_iff'.mp hF.continuousOn (U ×ˢ ball (0 : Fibre) r) (hU.prod isOpen_ball)
  let W₁ := U' ∩ W₀
  have hfMaps : MapsTo f W₁ (U ×ˢ ball (0 : Fibre) r) := by
    intro y hy
    have hy' : y ∈ f ⁻¹' (U ×ˢ ball (0 : Fibre) r) ∩ W₀ := hUeq.symm ▸ hy
    exact hy'.1
  have hf : ContDiffOn ℝ ∞ f W₁ := hF.mono inter_subset_right
  have hJ₁ : ContDiffOn ℝ ∞ (uncurry J₁) W₁ :=
    (contDiffOn_graphPolygonResidualComplex G φ labels (u 0) hn d₀ δ P X J hJ).comp hf
      (fun _ hh ↦ hGuard (hfMaps hh))
  have hFrz := (contDiffOn_graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ).mono hGuard
  have hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr) hFrz
  have hWC := (contDiffOn_graphPolygonResidualCoefficients G φ labels (u 0) hn d₀ δ P X J hJ hU hr hGuard).2
  have hWin : ContDiffOn ℝ ∞ (fun y : ℂ × Fibre ↦ χ (σ y.1)) W₁ :=
    hχ.comp_contDiffOn (hσW.mono inter_subset_right)
  have hR₁ : ContDiffOn ℝ ∞ (uncurry R₁) W₁ :=
    (((hHad.comp hf hfMaps).clm_apply contDiffOn_snd).add
      ((hWC.comp hf hfMaps).clm_apply hWin)).add
      ((((hK.comp hf hfMaps).clm_apply contDiffOn_const).clm_apply hWin))
  have hClose (z : ℂ) (hz : z ∈ e.surface) : (z,a (σ z)) ∈ W₁ := by
    have h : (z,a (σ z)) ∈ f ⁻¹' (U ×ˢ ball (0 : Fibre) r) ∩ W₀ :=
      ⟨hInside _ (hMapsInv hz),hz,mem_univ _⟩
    rwa [hUeq] at h
  have hSq (y : ℂ × Fibre) (hy : y ∈ W₁) : J₁ y.1 y.2 * J₁ y.1 y.2 = -1 := by
    have hw := hMapsInv hy.2.1
    have ha : y.2 ∈ ball (0 : Fibre) T.radius := ball_subset_ball hrT (hfMaps hy).2
    obtain ⟨E,hE⟩ := T.exists_vertical_of_tube_eq hTube (σ y.1) y.2 ha
    exact graphPolygonResidualComplex_input_sq G φ labels hn d₀ δ A P J hJ degree X hParam hw y.2 E hE
  exact ⟨U',hU',hJ₁,hR₁,hSq,fun z hz ↦ (hClose z hz).1⟩

end JainFirst.NativeInterface.V2
