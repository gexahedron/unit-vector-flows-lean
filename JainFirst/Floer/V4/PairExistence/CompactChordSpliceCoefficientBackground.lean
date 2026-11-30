module

public import JainFirst.Floer.V4.PairExistence.CompactChordSpliceCentreComparison
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCoefficientRegion

/-! The actual finite moving middle backgrounds eventually stay in one
compact region where the displaced coefficient functions are smooth. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "FeatureJet" => (Feature × (Point →L[ℝ] Feature))
local notation "Endo" => (E →L[ℝ] E)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

variable [ProperSpace (Point →L[ℝ] Feature)]

/-- A single compact coefficient range and a positive displacement
radius work for every sufficiently long actual central background. -/
theorem exists_compactChordSplice_uniform_coefficientBackground
    (fL : X × E → E) (fR : Y × E → E) (eL eR : E ≃L[ℝ] E)
    (J : E → Endo) {UL : Set (X × E)} {UR : Set (Y × E)} {V : Set E}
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
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-(fderiv ℝ r t).comp dt‖ < ε) :
    let F := compactChordSplice fL fR eL eR
    ∃ (K U : Set FeatureJet) (ρ : ℝ), IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ 0 < ρ ∧
      ContDiffOn ℝ ∞ (compactSplicePrincipal F J) (U ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (compactSpliceLowerOrder F J) (U ×ˢ ball 0 ρ) ∧
      ∀ᶠ ℓ : ℝ in atTop, closure (range (spatialSpliceMiddleBackground L R ℓ hL hR)) ⊆ K := by
  let F := compactChordSplice fL fR eL eR
  obtain ⟨K,O,hK,hO,hFO,hReg,hKmem⟩ :=
    exists_compactChordSplice_stationaryFeatures fL fR eL eR hUL hUR hfL hfR l r hl hr hEL hER
  obtain ⟨U,η,ρ,hU,hη,hρ,hKη,hKU,hG,hLower⟩ :=
    exists_compactSpliceCoefficientRegion F J hK hO hV hFO hJ (fun q hq ↦ by
      obtain ⟨h₀,h₁,h₂⟩ := hReg q hq
      exact ⟨h₀,h₁.symm ▸ hJ₀,⟨ContinuousLinearEquiv.refl ℝ E,h₂.symm⟩⟩)
  refine ⟨cthickening η K,U,ρ,hKη,hU,hKU,hρ,hG,hLower,?_⟩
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

end JainFirst.Floer.V4
