module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndDisplacementEnergy
public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonEndEnergy

/-! Finite energy of a zero represented by the actual transported polygon
tube follows from the genuine reference longitudinal jets and native
weighted displacement. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.PolygonEndLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E O : Type} [Fintype E] {n : ℕ} {d d' : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  {L : O → Set (Dart E → UnitSphere)} (F : FloerGeometry (form := sphereProductForm (Dart E)) L)
  (X : Fin (n+1) → O)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Raw" => (D → Vec3)
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "Ω" => sphereProductForm D
local notation "Q'" => FloerGeometry.polygonData F n X d'

theorem integrableOn_graphPolygonTransported_energy_of_reference
    (hF : F.MatchesEnds) (Q : PolygonData d (Ω))
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 < δ) (hC : CylindricalOnEnds Q S δ)
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d.surface)
    (background : d.surface →ᵇ (Feature × (Feature × Feature)))
    (hBackground : ∀ w : d.surface, background w = polygonFeatureFirstJet d S A.features w.val)
    {P : Fin (n+1) → ℂ → Submodule ℝ Fibre} (b : PolygonW1p S d P 4)
    {ξ : ℂ → Fibre} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hRaw : (b.val : ℂ → Jet) =ᵐ[S.measure] weightedJet S d ξ)
    {r : ℝ} (hr : 0 ≤ r) (hBound : ∀ z ∈ d.surface, ‖ξ z‖ ≤ r)
    {σ : ℂ → ℂ} (hσ : ContDiffOn ℝ ∞ σ d'.surface) (hMaps : MapsTo σ d'.surface d.surface)
    (hEnd : ∀ i : Fin (n+1), EqOn (σ ∘ ((Q').endChart i).toFun) (Q.endChart i).toFun
      (endHalfStrip (decide (i = 0))))
    (hRef : ∀ i : Fin (n+1), MemLp (fun z : Point ↦
      fderiv ℝ (sphereProductInclusion D ∘ u ∘ (Q.endChart i).toFun) z (1,0)) 2
        ((volume : Measure Point).restrict (endInterior i))) :
    let m (w : ℂ) := A.tube G φ labels (w,ξ w)
    let w := m ∘ σ
    PerturbedCR (Q') w → IntegrableOn ((Q').energyDensity w) openDisc := by
  dsimp only
  intro hEq
  let m (w : ℂ) := A.tube G φ labels (w,ξ w)
  let w := m ∘ σ
  have hm : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ m d.surface :=
    (A.contMDiffOn_tube G φ labels hu).comp (contDiffOn_id.prodMk hξ).contMDiffOn
      (fun _ hz ↦ ⟨hz,mem_univ _⟩)
  have hw : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ w d'.surface := hm.comp hσ.contMDiffOn hMaps
  apply integrableOn_sphereProductPolygon_energy_of_end_longitudinal D F hF X d' w hw hEq
  intro i
  let e := (Q.endChart i).toFun
  let ν := (volume : Measure Point).restrict (endInterior i)
  let a := (sphereProductInclusion D) ∘ m ∘ e
  let c := (sphereProductInclusion D) ∘ u ∘ e
  have hEndSurf : MapsTo e (endInterior i) d.surface := fun _ hq ↦ (Q.endChart i).mapsTo_surface (interior_subset hq)
  have he : ContDiffOn ℝ ∞ e (endInterior i) := (Q.endChart i).smooth.mono interior_subset
  have hba : ContDiffOn ℝ ∞ a (endInterior i) :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn hm).contDiffOn).comp he hEndSurf
  have hbc : ContDiffOn ℝ ∞ c (endInterior i) :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn hu).contDiffOn).comp he hEndSurf
  have hDiff := memLp_two_graphPolygon_end_longitudinalDifference G φ labels A Q hS hδ hC
    background hBackground b hξ hRaw hr hBound i
  have hA : MemLp (fun z : Point ↦ fderiv ℝ a z (1,0)) 2 ν := by
    change MemLp (fun z : Point ↦ fderiv ℝ (a-c) z (1,0)) 2 ν at hDiff
    have h := hDiff.add (hRef i)
    refine MemLp.ae_eq ?_ h
    filter_upwards [ae_restrict_mem (isOpen_interior.measurableSet : MeasurableSet (endInterior i))] with z hz
    have haD := ((hba z hz).contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)
    have hcD := ((hbc z hz).contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)
    have hAC := (haD.hasFDerivAt.sub hcD.hasFDerivAt).fderiv
    change fderiv ℝ (a-c) z (1,0) + fderiv ℝ c z (1,0) = fderiv ℝ a z (1,0)
    rw [hAC,sub_apply,sub_add_cancel]
  refine MemLp.ae_eq ?_ hA
  let a' := (sphereProductInclusion D) ∘ w ∘ ((Q').endChart i).toFun
  have hre : EqOn a a' (endInterior i) := by
    intro z hz
    change sphereProductInclusion D (m (e z)) = sphereProductInclusion D (m (σ (((Q').endChart i).toFun z)))
    exact (congrArg (sphereProductInclusion D ∘ m) (hEnd i (interior_subset hz))).symm
  filter_upwards [ae_restrict_mem (isOpen_interior.measurableSet : MeasurableSet (endInterior i))] with z hz
  exact DFunLike.congr_fun (hre.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)).fderiv_eq (1,0)

end JainFirst.Floer.V4
