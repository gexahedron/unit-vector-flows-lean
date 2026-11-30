module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground

/-! The actual translated feature and derivative are uniformly close to
their end profiles throughout the growing central band. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "S" => Floer.closedStrip

/-- The stationary comparison uses the same time, cutoff, and cutoff
derivative as the actual translated paths. -/
@[expose] def spatialSpliceStationaryFeatureJet (l : ℝ → X) (r : ℝ → Y)
    (Dl : ℝ → Point →L[ℝ] X) (Dr : ℝ → Point →L[ℝ] Y) (z : Point) :
    Feature × (Point →L[ℝ] Feature) :=
  ((l z.2,r z.2,pregluingCutoff z.1),
    (Dl z.2).prod ((Dr z.2).prod (deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)))

/-- Any uniform value-and-first-derivative convergence on the actual
tails gives convergence on the entire growing band after translation. -/
theorem eventually_spatialSpliceMiddleFeatureJet_close
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (Dl : ℝ → Point →L[ℝ] X) (Dr : ℝ → Point →L[ℝ] Y)
    (h₀ : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-Dl t‖ < ε)
    (h₁ : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-Dr t‖ < ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ S, |z.1| ≤ ℓ/2 →
      dist (spatialSpliceMiddleFeature L R ℓ z,
        fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z)
        (spatialSpliceStationaryFeatureJet l r Dl Dr z) < ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h₀ ε hε)
  obtain ⟨b,hb⟩ := eventually_atBot.1 (h₁ ε hε)
  filter_upwards [eventually_ge_atTop (max (2*a) (-2*b))] with ℓ hℓ z hz hs
  have hRange := abs_le.mp hs
  change z.2 ∈ Icc (0 : ℝ) 1 at hz
  have hLeft := ha (z.1+ℓ) (by linarith [le_trans (le_max_left _ _) hℓ,hRange.1]) z.2 hz
  have hRight := hb (z.1-ℓ) (by linarith [le_trans (le_max_right _ _) hℓ,hRange.2]) z.2 hz
  rw [dist_eq_norm,spatialSpliceStationaryFeatureJet,fderivWithin_spatialSpliceMiddleFeature L R ℓ hL hR hz]
  have hValue : ‖spatialSpliceMiddleFeature L R ℓ z-(l z.2,r z.2,pregluingCutoff z.1)‖ < ε := by
    change ‖(L (z.1+ℓ,z.2+0),R (z.1-ℓ,z.2-0),pregluingCutoff z.1)-
        (l z.2,r z.2,pregluingCutoff z.1)‖ < ε
    simp only [add_zero,sub_zero,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_lt_iff]
    exact ⟨hLeft.1,hRight.1,hε⟩
  let A := fderivWithin ℝ L S (z+(ℓ,0))
  let B := fderivWithin ℝ R S (z-(ℓ,0))
  let C := deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hJet : A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C) =
      (A-Dl z.2).prod ((B-Dr z.2).prod 0) := by
    ext <;> simp
  have hA : ‖A-Dl z.2‖ < ε := by
    have e : z+(ℓ,0) = (z.1+ℓ,z.2) := by ext <;> simp
    simpa only [A,e] using hLeft.2
  have hB : ‖B-Dr z.2‖ < ε := by
    have e : z-(ℓ,0) = (z.1-ℓ,z.2) := by ext <;> simp
    simpa only [B,e] using hRight.2
  have hRest : ‖(B-Dr z.2).prod (0 : Point →L[ℝ] ℝ)‖ < ε := by
    rw [ContinuousLinearMap.opNorm_prod]
    exact max_lt hB (by simpa only [norm_zero] using hε)
  have hD : ‖A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C)‖ < ε := by
    rw [hJet,ContinuousLinearMap.opNorm_prod]
    exact max_lt hA hRest
  change max ‖spatialSpliceMiddleFeature L R ℓ z-(l z.2,r z.2,pregluingCutoff z.1)‖
      ‖A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C)‖ < ε
  exact max_lt hValue hD

end JainFirst.Floer.V4
