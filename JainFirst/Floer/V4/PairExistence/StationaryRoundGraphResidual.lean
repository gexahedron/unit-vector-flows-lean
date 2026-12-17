module

public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphTube
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowResidual
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.Strip

/-!
# The actual smooth-core residual on the selected round graph tubes

In the genuine Hamiltonian tube frame, the geometric residual is the
homogeneous coordinate Cauchy–Riemann residual of the fixed round structure.
The formula holds for every smooth represented trial section on the open strip.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "hσ" => sphereProductForm_isSymplectic (Dart D)
local notation "J₀" => potentialProductStructure (Dart D)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This is the literal geometric formula for the nonlinear section on a
smooth represented coordinate of the selected round graph tube. -/
theorem roundGraphHeight_tube_frame_residual
    (X Y : Option V2.Label) {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₛ}
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (T : StripValueTube Iₛ (M := Mₛ) δ planes)
    (hball : ball (0 : Eₛ) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube (P X Y) ψ)
    (hFrame : ∀ t, ∀ (q : Eₛ) (hq : q ∈ ball (0 : Eₛ) T.radius),
      (T.tube_frame t q hq : Eₛ ≃L[ℝ] Eₛ) =
        chordFlowChartTubeFrame (P X Y) (hσ).isNondegenerate ψ t q (hball hq))
    {b : StripW1p δ planes 4} (hb : b ∈ T.region) (ξ : ℝ × ℝ → Eₛ)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : ℝ × ℝ → Eₛ × Eₛ × Eₛ) =ᵐ[volume.restrict openStrip] stripJet δ ξ)
    {w : ℝ × ℝ} (hw : w ∈ openStrip) :
    T.frame b w (stripResidual (P X Y) (T.map b) w) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph (ξ w)
          (fderivWithin ℝ ξ closedStrip w (0, 1)) := by
  let h := T.value_smooth ξ b hξ hjet
  have hξT : MapsTo ξ closedStrip ψ.target := by
    intro z hz
    exact h ⟨z, hz⟩ ▸ hball (T.value_ball hb ⟨z, hz⟩)
  let v := ψ.symm ∘ ξ
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ v closedStrip :=
    ψ.symm.contMDiffOn.comp hξ.contMDiffOn hξT
  have hsource : MapsTo v closedStrip ψ.source := fun _ hz ↦ ψ.toPartialEquiv.map_target (hξT hz)
  have hcoord : EqOn (ψ ∘ v) ξ closedStrip :=
    fun _ hz ↦ ψ.toPartialEquiv.right_inv (hξT hz)
  have hEq : EqOn (fun z : ℝ × ℝ ↦ chordFlow (P X Y) 0 z.2 (v z))
      (stripMap (T.map b)) closedStrip := by
    intro z hz
    rw [T.stripMap_eq_tube hb hz, hT, h ⟨z, hz⟩]
    rfl
  have hwc : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hnear : closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hvd := (hv.mdifferentiableOn (by simp) w hwc).mdifferentiableAt hnear
  let e := chordFlowTangentTransport (P X Y) (hσ).isNondegenerate (v w) w.2
  let A := partialChartFrame ψ (v w) (hsource hwc)
  have hFlow := chordFlow_movingFrame_stripResidual (P X Y) (hσ).isNondegenerate (T.map b) v hvd
    (mem_of_superset hnear hEq)
  have hG : (e.symm (stripResidual (P X Y) (T.map b) w) : Eₛ) =
      Add.add (α := Eₛ) (mfderiv 𝓘(ℝ, ℝ × ℝ) Iₛ v w (1, 0))
        ((J₀).toEndomorphism (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) Iₛ v w (0, 1))) := by
    dsimp only at hFlow
    rw [roundGraphHeightPairData_pulledStructure G φ X Y] at hFlow
    exact hFlow
  have hframeChange (q : Eₛ) (hq : q ∈ ψ.target) (he : q = ξ w) :
      (chordFlowChartTubeFrame (P X Y) (hσ).isNondegenerate ψ w.2 q hq : Eₛ ≃L[ℝ] Eₛ) =
        e.symm.trans A := by
    subst q
    rfl
  let q := T.value b ⟨w, hwc⟩
  have hq := T.value_ball hb ⟨w, hwc⟩
  have hF : (T.frame b w : Eₛ ≃L[ℝ] Eₛ) = e.symm.trans A :=
    (T.frame_eq_tubeFrame hb hwc).trans
      ((hFrame w.2 q hq).trans (hframeChange q (hball hq) (h ⟨w, hwc⟩)))
  have hFres : T.frame b w (stripResidual (P X Y) (T.map b) w) =
      A (e.symm (stripResidual (P X Y) (T.map b) w)) :=
    DFunLike.congr_fun hF (show Eₛ from stripResidual (P X Y) (T.map b) w)
  exact hFres.trans ((congrArg (fun z : Eₛ ↦ A z) hG).trans
    (partialChartFrame_stripResidual (J₀) ψ v ξ hv hsource hcoord hw))

end JainFirst.Floer.V4
