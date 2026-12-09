module

public import JainFirst.NativeInterface.V2.GraphPolygonCompletedSpatialComposition
public import JainFirst.NativeInterface.V2.BlockPolygonAffineWindow
public import JainFirst.NativeInterface.V2.GraphPolygonSeedCoefficient
public import JainFirst.NativeInterface.PolygonAffineJointDerivative
public import JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures

/-! One actual C∞ completed graph polygon section for the shared Banach
Hamiltonian parameter and the original native spatial coordinates. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4000000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read

include hκ in
/-- The same original weighted window and spatial tube admit a jointly
smooth section for every Banach Hamiltonian parameter. -/
theorem exists_graphPolygonAffineComposition
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (hCollar : HarmonicBlockCollarSolution P J hJ degree X d₀ u)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val) :
    ∃ (ε : ℝ) (K : Set ℂ) (χ : ℂ → ℝ) (window : Lp ℝ p (μ)) (r : ℝ) (base : Set Base),
      let V := ball (Center) ε
      let U := (reassoc) ⁻¹' (base ×ˢ ball (0 : Fibre) r)
      let C₀ := (LC) ∘ (reassoc)
      let Cw := (WC) ∘ (reassoc)
      let H₁ := (HC) ∘ (reassoc)
      let Region := polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) U
      0 < ε ∧ IsCompact K ∧ K ⊆ openDisc ∧ EqOn χ 1 K ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ (range d₀.val.puncture)ᶜ ∧
      (window =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val) ∧
      (∀ a ∈ (Src).transportParameters, ∀ w ∈ openDisc,
        χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
          harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w) ∧
      (∀ a ∈ V, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
        blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0) ∧
      (∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
        ((V ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw))) ∧
      V ⊆ (Src).transportParameters ∧ 0 < r ∧ r ≤ T.radius ∧ IsOpen base ∧
      base ×ˢ ball (0 : Fibre) r ⊆ (Ω) ∧ IsOpen Region ∧ (0,Center) ∈ Region ∧
      (∀ b ∈ Region, b.2 ∈ V) ∧
      ∃ (hC₀ : ContDiffOn ℝ ∞ C₀ U) (hCw : ContDiffOn ℝ ∞ Cw U) (hH₁ : ContDiffOn ℝ ∞ H₁ U),
        let baseSection := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window C₀ Cw U
          hC₀.continuousOn hCw.continuousOn
        ContDiffOn ℝ ∞ (polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window
          hH₁.continuousOn baseSection) ((univ : Set Y) ×ˢ Region) := by
  obtain ⟨ε,hε,K,hVT,hK,hKD,hKoff,hHC⟩ :=
    exists_harmonicBlockSeedAmbientSlotDomain hn d₀ δ κ hκ
  obtain ⟨χ,hχ,hχCompact,hχSupport,hχK,window,hWindow,hKeep⟩ :=
    exists_harmonicBlockAffineWeightedWindow P J hJ degree X hn d₀ δ u hu hCollar hK
      (hKD.trans (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)) p
  obtain ⟨r₀,U₀,e,hCf,hCw,hr₀,hU₀,hGuard,he,_,hc,_,_,_⟩ :=
    exists_graphPolygonCompletedSpatialComposition G φ labels hn d₀ δ A P J hJ X p F j hJet T.read window
  let V := ball (Center) ε
  let base := U₀ ∩ {q : Base | q.1.1 ∈ V}
  let r := min r₀ T.radius
  have hr : 0 < r := lt_min hr₀ T.radius_pos
  have hBase : IsOpen base := hU₀.inter (isOpen_ball.preimage (by fun_prop))
  let U := (reassoc) ⁻¹' (base ×ˢ ball (0 : Fibre) r)
  let U' := (reassoc) ⁻¹' (U₀ ×ˢ ball (0 : Fibre) r₀)
  have hRe := contDiff_graphPolygonSectionReassociate (E := E) (n := n)
  have hU : IsOpen U := (hBase.prod isOpen_ball).preimage hRe.continuous
  have hUU' : U ⊆ U' := fun q hq ↦ ⟨hq.1.1,ball_subset_ball (min_le_left _ _) hq.2⟩
  have hG : base ×ˢ ball (0 : Fibre) r ⊆ (Ω) :=
    fun _ hq ↦ hGuard ⟨hq.1.1,ball_subset_ball (min_le_left _ _) hq.2⟩
  let Uregion := polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) U
  have hCenter : (0,Center) ∈ Uregion := by
    intro q hq
    have hCenterOld := hc hq
    have hF : closure (range (relativeJetFeatures (bg j) (readV) ((0,Center) : (W) × B))) ⊆
        {q : B × Feature | q.1 = Center ∧ q.2.2 = 0} := by
      apply closure_minimal _ ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
      rintro _ ⟨z,rfl⟩
      rw [relativeJetFeatures_apply, graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply]
      simp
    have hq' := hF hq
    change (reassoc) q ∈ base ×ˢ ball (0 : Fibre) r
    refine ⟨⟨hCenterOld.1,?_⟩,?_⟩
    · change q.1 ∈ V
      rw [hq'.1]
      exact mem_ball_self hε
    · change q.2.2 ∈ ball (0 : Fibre) r
      rw [hq'.2]
      exact mem_ball_self hr
  have hParam (b : (W) × B) (hb : b ∈ Uregion) : b.2 ∈ V := by
    let w : d₀.val.surface := ⟨0,DiscBoundaryExpansion.openDisc_subset_surface d₀.val (mem_ball_self zero_lt_one)⟩
    have h := hb (subset_closure (mem_range_self w))
    exact (show (reassoc) (relativeJetFeatures (bg j) (readV) b w) ∈ base ×ˢ ball (0 : Fibre) r from h).1.2
  have hH₁ : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) U :=
    (contDiffOn_graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ
      isOpen_ball hHC).comp hRe.contDiffOn (fun _ hq ↦ ⟨hG hq,hq.1.2⟩)
  have hC₀ := hCf.mono hUU'
  have hCw' := hCw.mono hUU'
  refine ⟨ε,K,χ,window,r,base,hε,hK,hKD,hχK,hχ,hχCompact,hχSupport,hWindow,hKeep,hKoff,hHC,hVT,hr,min_le_right _ _,
    hBase,hG,isOpen_polygonSpatialRegion _ _ _ _ _ _ hU,hCenter,hParam,hC₀,hCw',hH₁,?_⟩
  exact contDiffOn_polygonAffineParameterSection _ _ _ _ _ _ _ hU hH₁ _
    (contDiffOn_polygonSpatialSection _ _ _ _ _ _ _ hU hC₀ hCw')

end JainFirst.NativeInterface.V2
