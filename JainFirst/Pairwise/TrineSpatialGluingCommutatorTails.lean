module

public import JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground
public import JainFirst.Pairwise.TrineSpatialGluingStationaryFeatures
public import JainFirst.Pairwise.TrineSpatialGluingStationaryComparison
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

/-!+# Vanishing actual middle comparison defect

The original translated feature jets converge uniformly on the growing
half-neck. The complete finite stationary defect vanishes on their
compact limiting family, including both boundary times. Uniform
continuity therefore proves the actual comparison estimate without
requiring the limiting fibre frame to be the identity.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer Floer.V4 JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Point" => ℝ × ℝ
local notation "Feature" => X × Y × ℝ
local notation "Endo" => E →L[ℝ] E
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Actual opposite-end C¹ convergence proves that both finite
comparison defects tend uniformly to zero on the whole growing
half-neck, with the time-dependent inverse frame retained. -/
theorem eventually_compactChordSplice_movingFrame_defect_small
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
    ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ S, |z.1| ≤ ℓ/2 →
      let q := spatialSpliceMiddleFeature L R ℓ
      let d := compactSpliceStationaryDefect F J (q z,fderivWithin ℝ q S z)
      ‖d.1‖+‖d.2‖ < ε := by
  intro F
  obtain ⟨K,O,hK,hO,hFO,hReg,hKeq,hKmem⟩ :=
    exists_compactChordSplice_movingFrame_stationaryFeatures fL fR eL eR
      hUL hUR hfL hfR l r hl hr M hEL hER
  have hZeroAll (t : ℝ) (ht : t ∈ Width) (β : ℝ) : F ((l t,r t,β),0) = 0 := by
    have h₀ := (hEL t ht).2.1
    have h₁ := (hER t ht).2.1
    simp only [F,compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
      map_zero,h₀,h₁,smul_zero,add_zero]
  have hZero : ∀ a ∈ K, compactSpliceStationaryDefect F J a = 0 := by
    rw [hKeq]
    apply compactSpliceStationaryDefect_eq_zero_on_movingFrameStationaryFeatureSet
      F J l r hl hr ((hJ _ hJ₀).contDiffAt (hV.mem_nhds hJ₀)) ?_ hZeroAll
    intro a ha
    rw [← hKeq] at ha
    exact ⟨(hFO _ (hReg a ha).1).contDiffAt (hO.mem_nhds (hReg a ha).1),(hReg a ha).2.2⟩
  intro ε hε
  obtain ⟨η,hη,hNear⟩ := exists_uniform_compactSpliceStationaryDefect F J
    hK hO hV hFO hJ (fun a ha ↦ by
      obtain ⟨h₀,h₁,h₂⟩ := hReg a ha
      refine ⟨h₀,?_,h₂⟩
      change compactChordSplice fL fR eL eR (a.1,0) ∈ V
      rw [h₁]
      exact hJ₀) hZero hε
  filter_upwards [eventually_spatialSpliceMiddleFeatureJet_close L R hL hR l r
    (fun t ↦ (fderiv ℝ l t).comp dt) (fun t ↦ (fderiv ℝ r t).comp dt)
    hTailL hTailR hη] with ℓ hℓ z hz hs
  exact (hNear _ (hKmem z hz) _ (hℓ z hz hs)).2.2.2

end JainFirst.Pairwise.TrineGluing
