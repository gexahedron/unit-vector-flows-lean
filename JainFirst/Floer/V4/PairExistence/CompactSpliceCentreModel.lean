module

public import JainFirst.Floer.V4.PairExistence.CompactSpliceStationaryCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The stationary comparison reads the whole symbol and the actual first
jet of the inverse central frame as one continuous finite model. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "FeatureJet" => (Z × (Point →L[ℝ] Z))

/-- The actual inverse variation frame at zero displacement. -/
@[expose] def compactSpliceCentreFrame (Φ : Z × V → V) (q : Z) : Endo :=
  (fiberDerivative Φ (q,0)).inverse

/-- Both actual nontrivial symbol slots and the first jet of the
true inverse frame vary continuously with the finite features. -/
@[expose] def compactSpliceCentreModel (Φ : Z × V → V) (J : V → (V →L[ℝ] V)) (b : FeatureJet) :
    Endo × Endo × Endo × (Point →L[ℝ] Endo) :=
  (compactSplicePrincipal Φ J (b,0),
    fiberDerivative (compactSpliceLowerOrder Φ J) (b,0),
    compactSpliceCentreFrame Φ b.1,
    (fderiv ℝ (compactSpliceCentreFrame Φ) b.1).comp b.2)

variable (Φ : Z × V → V) (J : V → (V →L[ℝ] V))

private theorem contDiffAt_compactSpliceCentreFrame {q : Z}
    (hΦ : ContDiffAt ℝ ∞ Φ (q,0)) (hInv : (fiberDerivative Φ (q,0)).IsInvertible) :
    ContDiffAt ℝ ∞ (compactSpliceCentreFrame Φ) q :=
  (((hΦ.fderiv_right (m := ∞) (by simp)).comp q (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z V))).clm_inverse hInv

theorem contDiffAt_compactSpliceCentreModel {b : FeatureJet}
    (hΦ : ContDiffAt ℝ ∞ Φ (b.1,0))
    (hJ : ContDiffAt ℝ ∞ J (Φ (b.1,0)))
    (hInv : (fiberDerivative Φ (b.1,0)).IsInvertible) :
    ContDiffAt ℝ ∞ (compactSpliceCentreModel Φ J) b := by
  obtain ⟨h₀,h₁⟩ := contDiffAt_compactSpliceCoefficients Φ J (b := (b,(0 : V))) hΦ hJ hInv
  have ht : ContDiffAt ℝ ∞ (fun y : FeatureJet ↦ (y,(0 : V))) b :=
    contDiffAt_id.prodMk contDiffAt_const
  have hF := contDiffAt_compactSpliceCentreFrame Φ hΦ hInv
  have h₁' := (((h₁.fderiv_right (m := ∞) (by simp)).comp b ht).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ FeatureJet V)))
  have h₃ := ((hF.fderiv_right (m := ∞) (by simp)).comp b contDiffAt_fst).clm_comp contDiffAt_snd
  exact (h₀.comp b ht).prodMk (h₁'.prodMk ((hF.comp b contDiffAt_fst).prodMk h₃))

/-- At the exact limiting features the entire model has its stationary
symbol, a stationary inverse frame and zero frame derivative. -/
theorem compactSpliceCentreModel_eq_stationary
    (q : Point → Z) (w : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q w,0)) (hJ : ContDiffAt ℝ ∞ J 0)
    (hq : ContDiffAt ℝ ∞ q w)
    (hzero : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hframe : (fun z : Point ↦ fiberDerivative Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 1) :
    compactSpliceCentreModel Φ J (q w,fderiv ℝ q w) = (J 0,0,1,0) := by
  have hS := compactSpliceCoefficients_eq_stationary Φ J q w hΦ
    (hJ.differentiableAt (by simp)) hq hzero hframe
  have hInv : (fiberDerivative Φ (q w,0)).IsInvertible := by
    rw [show fiberDerivative Φ (q w,0) = 1 from hframe.self_of_nhds]
    exact ⟨ContinuousLinearEquiv.refl ℝ V,rfl⟩
  have hL := (contDiffAt_compactSpliceCentreFrame Φ hΦ hInv).differentiableAt (by simp)
  have hv : Φ (q w,0) = 0 := hzero.self_of_nhds
  have hD : ContDiffAt ℝ ∞ (compactSpliceLowerOrder Φ J) ((q w,fderiv ℝ q w),(0 : V)) :=
    (contDiffAt_compactSpliceCoefficients Φ J hΦ
      (show ContDiffAt ℝ ∞ J (Φ (q w,0)) from hv.symm ▸ hJ) hInv).2
  have hD' := (hasFDerivAt_fiberDerivative (compactSpliceLowerOrder Φ J)
    (hD.differentiableAt (by simp))).fderiv
  have hg : (compactSpliceCentreFrame Φ ∘ q) =ᶠ[𝓝 w] fun _ ↦ 1 :=
    hframe.mono fun z hz ↦ by
      change fiberDerivative Φ (q z,0) = 1 at hz
      change (fiberDerivative Φ (q z,0)).inverse = 1
      rw [hz,show (1 : Endo) = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap from rfl,
        ContinuousLinearMap.inverse_equiv]
      rfl
  refine Prod.ext hS.1 (Prod.ext (hD'.symm.trans hS.2) (Prod.ext (hg.self_of_nhds) ?_))
  change (fderiv ℝ (compactSpliceCentreFrame Φ) (q w)).comp (fderiv ℝ q w) = 0
  rw [← fderiv_comp w hL (hq.differentiableAt (by simp)),hg.fderiv_eq,fderiv_const_apply]

end JainFirst.Floer.V4
