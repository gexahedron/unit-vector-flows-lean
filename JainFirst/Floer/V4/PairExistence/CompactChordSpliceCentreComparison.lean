module

public import JainFirst.Floer.V4.PairExistence.CompactChordSpliceActualFrame
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCentreUniform
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceGrowingFeatureJets
public import JainFirst.StripGluingSplice
import all JainFirst.StripGluingSplice
import all JainFirst.Native.BlockF2ClosedCore

/-! The exact dual chart splice has uniformly stationary symbols and
inverse-frame jets on its growing neck. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.StripGluing
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "FeatureJet" => (Feature × (Point →L[ℝ] Feature))
local notation "Endo" => (E →L[ℝ] E)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

variable (fL : X × E → E) (fR : Y × E → E) (eL eR : E ≃L[ℝ] E)
  (J : E → Endo) {UL : Set (X × E)} {UR : Set (Y × E)} {V : Set E}

local notation "F" => compactChordSplice fL fR eL eR

/-- The exact stationary end features lie in a common compact jet set
inside the regularity domain of the actual two-component formula. -/
theorem exists_compactChordSplice_stationaryFeatures
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hfL : ContDiffOn ℝ ∞ fL UL) (hfR : ContDiffOn ℝ ∞ fR UR)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hEL : ∀ t ∈ Width, (l t,0) ∈ UL ∧ fiberDerivative fL (l t,0) = eL.symm.toContinuousLinearMap ∧ fL (l t,0) = 0)
    (hER : ∀ t ∈ Width, (r t,0) ∈ UR ∧ fiberDerivative fR (r t,0) = eR.symm.toContinuousLinearMap ∧ fR (r t,0) = 0) :
    ∃ (K : Set FeatureJet) (O : Set (Feature × E)), IsCompact K ∧ IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
      (∀ q ∈ K, (q.1,0) ∈ O ∧ F (q.1,0) = 0 ∧ fiberDerivative F (q.1,0) = 1) ∧
      ∀ z : Point, z.2 ∈ Width →
        spatialSpliceStationaryFeatureJet l r (fun t ↦ (fderiv ℝ l t).comp dt)
          (fun t ↦ (fderiv ℝ r t).comp dt) z ∈ K := by
  let d (t : ℝ) := (fderiv ℝ l t).comp dt
  let e (t : ℝ) := (fderiv ℝ r t).comp dt
  let k (p : ℝ × ℝ × ℝ) : FeatureJet :=
    ((l p.1,r p.1,p.2.1),(d p.1).prod ((e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
  let D := cutoffDerivativeBound
  let K := k '' (Width ×ˢ Width ×ˢ Icc (-D) D)
  have hd : Continuous d := (hl.continuous_fderiv (by simp)).clm_comp continuous_const
  have he : Continuous e := (hr.continuous_fderiv (by simp)).clm_comp continuous_const
  have hk : Continuous k := by
    have h₁ := (hl.continuous.comp continuous_fst).prodMk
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
  have hKreg (q : FeatureJet) (hq : q ∈ K) : (q.1,0) ∈ O ∧ F (q.1,0) = 0 ∧ fiberDerivative F (q.1,0) = 1 := by
    obtain ⟨⟨t,b,a⟩,hKp,rfl⟩ := hq
    obtain ⟨hL₀,hL₁,hL₂⟩ := hEL t hKp.1
    obtain ⟨hR₀,hR₁,hR₂⟩ := hER t hKp.1
    have hMem : ((k (t,b,a)).1,0) ∈ O := by
      refine ⟨⟨hL₀,hR₀,⟨eL.symm,hL₁.symm⟩,⟨eR.symm,hR₁.symm⟩⟩,?_⟩
      simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,k,map_zero]
        using And.intro hL₀ hR₀
    have hD₀ : DifferentiableAt ℝ fL (l t,0) :=
      ((hfL _ hL₀).contDiffAt (hUL.mem_nhds hL₀)).differentiableAt (by simp)
    have hD₁ : DifferentiableAt ℝ fR (r t,0) :=
      ((hfR _ hR₀).contDiffAt (hUR.mem_nhds hR₀)).differentiableAt (by simp)
    have hD' : DifferentiableAt ℝ F ((k (t,b,a)).1,0) :=
      ((hO.2 _ hMem).contDiffAt (hO.1.mem_nhds hMem)).differentiableAt (by simp)
    exact ⟨hMem,compactChordSplice_zero_of_centred fL fR eL eR hL₂ hR₂,
      fiberDerivative_compactChordSplice_eq_one fL fR eL eR hD₀ hD₁ hD' hL₁ hR₁⟩
  refine ⟨K,O,hK,hO.1,hO.2,hKreg,?_⟩
  intro z hz
  exact ⟨(z.2,pregluingCutoff z.1,deriv pregluingCutoff z.1),
    ⟨hz,⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩,
      abs_le.mp (abs_deriv_cutoff_le z.1)⟩,rfl⟩

/-- Uniform readback of the actual principal, zeroth-order coefficient,
inverse frame and derivative of the inverse frame. The moving cutoff
is kept in the limiting jet throughout the growing band. -/
theorem eventually_compactChordSpliceCentreModel_close
    (hUL : IsOpen UL) (hUR : IsOpen UR) (hV : IsOpen V)
    (hfL : ContDiffOn ℝ ∞ fL UL) (hfR : ContDiffOn ℝ ∞ fR UR)
    (hJ : ContDiffOn ℝ ∞ J V) (hJ₀ : 0 ∈ V)
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hEL : ∀ t ∈ Width, (l t,0) ∈ UL ∧ fiberDerivative fL (l t,0) = eL.symm.toContinuousLinearMap ∧ fL (l t,0) = 0)
    (hER : ∀ t ∈ Width, (r t,0) ∈ UR ∧ fiberDerivative fR (r t,0) = eR.symm.toContinuousLinearMap ∧ fR (r t,0) = 0)
    (hTailL : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Width,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-(fderiv ℝ l t).comp dt‖ < ε)
    (hTailR : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atBot, ∀ t ∈ Width,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-(fderiv ℝ r t).comp dt‖ < ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ openStrip, |z.1| ≤ ℓ/2 →
      let q := spatialSpliceMiddleFeature L R ℓ
      dist (compactSpliceCentreModel F J (q z,fderiv ℝ q z)) (J 0,0,1,0) < ε := by
  let d (t : ℝ) := (fderiv ℝ l t).comp dt
  let e (t : ℝ) := (fderiv ℝ r t).comp dt
  obtain ⟨K,O,hK,hO,hFO,hKreg,hStar₀⟩ :=
    exists_compactChordSplice_stationaryFeatures fL fR eL eR hUL hUR hfL hfR l r hl hr hEL hER
  obtain ⟨η,hη,hUniform⟩ := exists_uniform_compactSpliceCentreModel F J hK hO hV hFO hJ
    (fun q hq ↦ by
      obtain ⟨hO',hz,hI⟩ := hKreg q hq
      exact ⟨hO',hz.symm ▸ hJ₀,⟨ContinuousLinearEquiv.refl ℝ E,hI.symm⟩⟩) hε
  let a (z : Point) := (l z.2,r z.2,pregluingCutoff z.1)
  have ha : ContDiff ℝ ∞ a := (hl.comp contDiff_snd).prodMk
    ((hr.comp contDiff_snd).prodMk (contDiff_pregluingCutoff.comp contDiff_fst))
  have hjet (z : Point) : (a z,fderiv ℝ a z) = spatialSpliceStationaryFeatureJet l r d e z := by
    have hL' := (hl.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hR' := (hr.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hB : HasFDerivAt (fun w : Point ↦ pregluingCutoff w.1)
      (deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have h := (contDiff_pregluingCutoff (n := 1)).differentiable (by simp) z.1
      have hh := h.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_fst : HasFDerivAt _ _ z)
      have hScale : (ContinuousLinearMap.toSpanSingleton ℝ (deriv pregluingCutoff z.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) = deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro v
        change v.1 * deriv pregluingCutoff z.1 = deriv pregluingCutoff z.1 * v.1
        exact mul_comm _ _
      rw [hScale] at hh
      exact hh
    exact Prod.ext rfl (hL'.prodMk (hR'.prodMk hB)).fderiv
  have hStar (z : Point) (hz : z.2 ∈ Width) : (a z,fderiv ℝ a z) ∈ K := by
    rw [hjet]
    exact hStar₀ z hz
  have hExact (z : Point) (hz : z ∈ openStrip) :
      compactSpliceCentreModel F J (a z,fderiv ℝ a z) = (J 0,0,1,0) := by
    have hA := hKreg _ (hStar z (Ioo_subset_Icc_self hz))
    have hNear : ∀ᶠ w : Point in 𝓝 z, (a w,fderiv ℝ a w) ∈ K := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
      exact hStar w (Ioo_subset_Icc_self hw)
    exact compactSpliceCentreModel_eq_stationary F J a z
      ((hFO _ hA.1).contDiffAt (hO.mem_nhds hA.1))
      ((hJ 0 hJ₀).contDiffAt (hV.mem_nhds hJ₀)) ha.contDiffAt
      (hNear.mono fun w hw ↦ (hKreg _ hw).2.1) (hNear.mono fun w hw ↦ (hKreg _ hw).2.2)
  filter_upwards [eventually_spatialSpliceMiddleFeatureJet_close L R hL hR l r d e hTailL hTailR hη]
    with ℓ hℓ z hz hs
  have h := hℓ z (Ioo_subset_Icc_self hz) hs
  rw [← hjet,fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at h
  have hD := (hUniform _ (hStar z (Ioo_subset_Icc_self hz)) _ h).2.2.2
  rwa [hExact z hz] at hD

end JainFirst.Floer.V4
