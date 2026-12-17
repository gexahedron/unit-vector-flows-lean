module

public import JainFirst.Pairwise.TrineSpatialGluingFibreRadius
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceGrowingFeatureJets
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCoefficientRegion
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
public import JainFirst.StripGluingSplice
import all JainFirst.StripGluingSplice
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

/-!
# Uniform nonlinear coefficients with the actual moving middle frame

The two limiting component derivatives need only agree after their fixed
fibre changes. Their common value may vary with transverse time. Compactness
of the true stationary first jets gives a common displaced coefficient
domain and a uniform quadratic remainder constant.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer Floer.V4 JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "FeatureJet" => (Feature × (Point →L[ℝ] Feature))
local notation "Endo" => (E →L[ℝ] E)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- A stationary end jet with the cutoff value and derivative retained as
independent compact parameters. -/
@[expose] def movingFrameStationaryFeatureJet
    (l : ℝ → X) (r : ℝ → Y) (p : ℝ × ℝ × ℝ) : FeatureJet :=
  ((l p.1,r p.1,p.2.1),
    ((fderiv ℝ l p.1).comp dt).prod
      (((fderiv ℝ r p.1).comp dt).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))

/-- The full compact stationary family includes both transverse edges
and every cutoff value and derivative needed by the actual neck. -/
@[expose] def movingFrameStationaryFeatureSet (l : ℝ → X) (r : ℝ → Y) : Set FeatureJet :=
  movingFrameStationaryFeatureJet l r ''
    (Width ×ˢ Width ×ˢ Icc (-cutoffDerivativeBound) cutoffDerivativeBound)

/-- Compact stationary first jets of the actual splice retain an arbitrary
common invertible transverse frame. No identity normalization is imposed. -/
theorem exists_compactChordSplice_movingFrame_stationaryFeatures
    (fL : X × E → E) (fR : Y × E → E) (eL eR : E ≃L[ℝ] E)
    {UL : Set (X × E)} {UR : Set (Y × E)}
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hfL : ContDiffOn ℝ ∞ fL UL) (hfR : ContDiffOn ℝ ∞ fR UR)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (M : ℝ → E ≃L[ℝ] E)
    (hEL : ∀ t ∈ Width, (l t,0) ∈ UL ∧ fL (l t,0) = 0 ∧
      (fiberDerivative fL (l t,0)).IsInvertible ∧
      (fiberDerivative fL (l t,0)).comp eL.toContinuousLinearMap = (M t).toContinuousLinearMap)
    (hER : ∀ t ∈ Width, (r t,0) ∈ UR ∧ fR (r t,0) = 0 ∧
      (fiberDerivative fR (r t,0)).IsInvertible ∧
      (fiberDerivative fR (r t,0)).comp eR.toContinuousLinearMap = (M t).toContinuousLinearMap) :
    let F := compactChordSplice fL fR eL eR
    ∃ (K : Set FeatureJet) (O : Set (Feature × E)),
      IsCompact K ∧ IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
      (∀ q ∈ K, (q.1,0) ∈ O ∧ F (q.1,0) = 0 ∧
        (fiberDerivative F (q.1,0)).IsInvertible) ∧
      K = movingFrameStationaryFeatureSet l r ∧
      ∀ z : Point, z.2 ∈ Width →
        spatialSpliceStationaryFeatureJet l r (fun t ↦ (fderiv ℝ l t).comp dt)
          (fun t ↦ (fderiv ℝ r t).comp dt) z ∈ K := by
  intro F
  let d (t : ℝ) := (fderiv ℝ l t).comp dt
  let e (t : ℝ) := (fderiv ℝ r t).comp dt
  let k := movingFrameStationaryFeatureJet l r
  let D := cutoffDerivativeBound
  let K := k '' (Width ×ˢ Width ×ˢ Icc (-D) D)
  have hd : Continuous d := (hl.continuous_fderiv (by simp)).clm_comp continuous_const
  have he : Continuous e := (hr.continuous_fderiv (by simp)).clm_comp continuous_const
  have hk : Continuous k := by
    have h₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ (l p.1,r p.1,p.2.1)) :=
      (hl.continuous.comp continuous_fst).prodMk
      ((hr.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    have h₂' : Continuous (fun p : ℝ × ℝ × ℝ ↦
        (e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((he.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).smul continuous_const))
    have h₂ : Continuous (fun p : ℝ × ℝ × ℝ ↦
        (d p.1).prod ((e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hd.comp continuous_fst).prodMk h₂')
    exact h₁.prodMk h₂
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hk
  let O : Set (Feature × E) := Prod.fst ⁻¹' compactChordSpliceBase fL fR UL UR ∩
    (compactChordSpliceLeft fL fR eL eR ⁻¹' UL ∩ compactChordSpliceRight fL fR eL eR ⁻¹' UR)
  have hO : IsOpen O ∧ ContDiffOn ℝ ∞ F O :=
    compactChordSplice_open_smooth fL fR eL eR UL UR hUL hUR hfL hfR
  have hKreg (q : FeatureJet) (hq : q ∈ K) : (q.1,0) ∈ O ∧ F (q.1,0) = 0 ∧
      (fiberDerivative F (q.1,0)).IsInvertible := by
    obtain ⟨⟨t,b,a⟩,hKp,rfl⟩ := hq
    obtain ⟨hL₀,hL₂,hLi,hLA⟩ := hEL t hKp.1
    obtain ⟨hR₀,hR₂,hRi,hRA⟩ := hER t hKp.1
    have hMem : ((k (t,b,a)).1,0) ∈ O := by
      refine ⟨⟨hL₀,hR₀,hLi,hRi⟩,?_⟩
      simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,k,
        movingFrameStationaryFeatureJet,map_zero]
        using And.intro hL₀ hR₀
    have hD₀ : DifferentiableAt ℝ fL (l t,0) :=
      ((hfL _ hL₀).contDiffAt (hUL.mem_nhds hL₀)).differentiableAt (by simp)
    have hD₁ : DifferentiableAt ℝ fR (r t,0) :=
      ((hfR _ hR₀).contDiffAt (hUR.mem_nhds hR₀)).differentiableAt (by simp)
    have hD' : DifferentiableAt ℝ F ((k (t,b,a)).1,0) :=
      ((hO.2 _ hMem).contDiffAt (hO.1.mem_nhds hMem)).differentiableAt (by simp)
    have hDerivative : fiberDerivative F ((k (t,b,a)).1,0) = (M t).toContinuousLinearMap := by
      rw [fiberDerivative_compactChordSplice_eq_jacobian fL fR eL eR
        (k (t,b,a)).1 hD₀ hD₁ hD' hLi hRi]
      change b • (fiberDerivative fL (l t,0)).comp eL.toContinuousLinearMap +
        (1-b) • (fiberDerivative fR (r t,0)).comp eR.toContinuousLinearMap = _
      rw [hLA,hRA,← add_smul]
      simp
    refine ⟨hMem,?_,⟨M t,hDerivative.symm⟩⟩
    simp only [F,compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
      k,movingFrameStationaryFeatureJet,map_zero,hL₂,hR₂,smul_zero,add_zero]
  refine ⟨K,O,hK,hO.1,hO.2,hKreg,rfl,?_⟩
  intro z hz
  exact ⟨(z.2,pregluingCutoff z.1,deriv pregluingCutoff z.1),
    ⟨hz,⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩,
      abs_le.mp (abs_deriv_cutoff_le z.1)⟩,rfl⟩

variable [ProperSpace X] [ProperSpace Y]
  [ProperSpace ((ℝ × ℝ) →L[ℝ] (X × Y × ℝ))]

/-- The literal translated first jets lie in one compact coefficient
region for every sufficiently long neck. The fibre Lipschitz constants
are derived from this compact region, uniformly in the neck length. -/
theorem exists_compactChordSplice_movingFrame_coefficientBackground
    (fL : X × E → E) (fR : Y × E → E) (eL eR : E ≃L[ℝ] E)
    (J : E → Endo) {UL : Set (X × E)} {UR : Set (Y × E)} {V : Set E}
    (hUL : IsOpen UL) (hUR : IsOpen UR) (hV : IsOpen V)
    (hfL : ContDiffOn ℝ ∞ fL UL) (hfR : ContDiffOn ℝ ∞ fR UR)
    (hJ : ContDiffOn ℝ ∞ J V) (hJ₀ : 0 ∈ V)
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (M : ℝ → E ≃L[ℝ] E)
    (hEL : ∀ t ∈ Width, (l t,0) ∈ UL ∧ fL (l t,0) = 0 ∧
      (fiberDerivative fL (l t,0)).IsInvertible ∧
      (fiberDerivative fL (l t,0)).comp eL.toContinuousLinearMap = (M t).toContinuousLinearMap)
    (hER : ∀ t ∈ Width, (r t,0) ∈ UR ∧ fR (r t,0) = 0 ∧
      (fiberDerivative fR (r t,0)).IsInvertible ∧
      (fiberDerivative fR (r t,0)).comp eR.toContinuousLinearMap = (M t).toContinuousLinearMap)
    (hTailL : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Width,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-(fderiv ℝ l t).comp dt‖ < ε)
    (hTailR : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atBot, ∀ t ∈ Width,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-(fderiv ℝ r t).comp dt‖ < ε) :
    let F := compactChordSplice fL fR eL eR
    ∃ (K U : Set FeatureJet) (ρ C : ℝ), IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
      0 < ρ ∧ 0 ≤ C ∧
      ContDiffOn ℝ ∞ (compactSplicePrincipal F J) (U ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (compactSpliceLowerOrder F J) (U ×ˢ ball 0 ρ) ∧
      (∀ q ∈ K, ∀ x y : E, x ∈ ball 0 (ρ/2) → y ∈ ball 0 (ρ/2) →
        ‖compactSplicePrincipal F J (q,x)-compactSplicePrincipal F J (q,y)‖ ≤ C*‖x-y‖ ∧
        ‖fiberHadamardFactor (compactSpliceLowerOrder F J) (q,x)-
          fiberHadamardFactor (compactSpliceLowerOrder F J) (q,y)‖ ≤ C*‖x-y‖) ∧
      ∀ᶠ ℓ : ℝ in atTop, closure (range (spatialSpliceMiddleBackground L R ℓ hL hR)) ⊆ K := by
  intro F
  obtain ⟨K,O,hK,hO,hFO,hReg,_hKeq,hKmem⟩ :=
    exists_compactChordSplice_movingFrame_stationaryFeatures fL fR eL eR
      hUL hUR hfL hfR l r hl hr M hEL hER
  obtain ⟨U,η,ρ,hU,hη,hρ,hKη,hKU,hG,hLower⟩ :=
    exists_compactSpliceCoefficientRegion F J hK hO hV hFO hJ (fun q hq ↦ by
      obtain ⟨h₀,h₁,h₂⟩ := hReg q hq
      refine ⟨h₀,?_,h₂⟩
      change compactChordSplice fL fR eL eR (q.1,0) ∈ V
      rw [h₁]
      exact hJ₀)
  obtain ⟨C,hC,hLip⟩ := exists_spatialSplice_fibre_lipschitz_of_compact
    (compactSplicePrincipal F J) (compactSpliceLowerOrder F J) hKη hU hKU hρ hG hLower
  refine ⟨cthickening η K,U,ρ,C,hKη,hU,hKU,hρ,hC,hG,hLower,hLip,?_⟩
  let d := fun t ↦ (fderiv ℝ l t).comp dt
  let e := fun t ↦ (fderiv ℝ r t).comp dt
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    eventually_spatialSpliceMiddleFeatureJet_close L R hL hR l r d e hTailL hTailR hη] with ℓ hℓ hNear
  apply closure_minimal _ hKη.isClosed
  rintro _ ⟨z,rfl⟩
  rw [spatialSpliceMiddleBackground_read]
  let w := spatialSpliceMiddleClip z
  have hRegW : w ∈ Icc (-4 : ℝ) 4 ×ˢ Width := spatialSpliceMiddleClip_mem z
  have hW : w ∈ S := hRegW.2
  have hLong : |w.1| ≤ ℓ/2 :=
    (abs_le.mpr (show -4 ≤ w.1 ∧ w.1 ≤ 4 from hRegW.1)).trans (by linarith only [hℓ])
  exact mem_cthickening_of_dist_le _ _ η K (hKmem w hRegW.2) (hNear w hW hLong).le

end JainFirst.Pairwise.TrineGluing
