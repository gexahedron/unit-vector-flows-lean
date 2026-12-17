module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Actual end coefficient where the selected structure is round

The open chord neighbourhood supplies the same pulled structure for
all small displacements at an actual point. Differentiating this
identity gives the true zeroth-order term of the nonlinear section.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000

variable {D : Type} [Fintype D]
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => (sphereProductForm D)
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "J₀" => (potentialProductStructure D)
local notation "Point" => (ℝ × ℝ)

/-- The true fibre derivative at a frozen-round open strip point is the
autonomous chart lower-order coefficient pulled back by the true frame. -/
theorem fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Iₛ (M := P) δ planes)
    (A : StripData (I := Iₛ) σ) (axes : D → Vec3)
    (hHeight : chordVectorField A = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {z : Point} (hz : z ∈ openStrip) {U : Set (ℝ × P)} (hU : IsOpen U)
    (hRound : ∀ p ∈ U, A.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2)
    (hz₀ : (z.2, T.tube (z, 0)) ∈ U)
    (hψ : (T.undoHamiltonian A (hσ).isNondegenerate).tube (z, 0) ∈ ψ.source)
    (hzero : T.pairZerothResidualInFrame A z 0 = 0) :
    let T₀ := T.undoHamiltonian A (hσ).isNondegenerate
    let Φ := T₀.coordinateTube ψ
    let A₀ := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : Point ↦ Φ (w, 0)
    let S := stripChartZerothOrder A₀ w
    fderiv ℝ (T.pairZerothResidualInFrame A z) 0 = stripPullbackZerothOrder G H (A₀ ∘ w) S z := by
  let T₀ := T.undoHamiltonian A (hσ).isNondegenerate
  have htube : ContinuousAt (fun x : Fibre ↦ T.tube (z, x)) 0 :=
    (T.tube_contMDiffAt_of_interior hz (mem_ball_self T.radius_pos)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hnear : ∀ᶠ x : Fibre in 𝓝 (0 : Fibre), (z.2, T.tube (z, x)) ∈ U :=
    (continuousAt_const.prodMk htube).eventually (hU.mem_nhds hz₀)
  have he (x : Fibre) : chordFlow A 0 z.2 (T₀.tube (z, x)) = T.tube (z, x) := by
    rw [T.undoHamiltonian_tube A (hσ).isNondegenerate (Ioo_subset_Icc_self hz) x,
      chordFlow_trans A (hσ).isNondegenerate, chordFlow_self]
  have hJ : ∀ᶠ x : Fibre in 𝓝 (0 : Fibre), ∀ v : Fibre,
      chordFlowPulledStructure A (hσ).isNondegenerate (T₀.tube (z, x)) z.2 v =
        (J₀).toEndomorphism (T₀.tube (z, x)) v := by
    filter_upwards [hnear] with x hx
    apply chordFlowPulledStructure_eq_round_at_height A axes hHeight
    rw [he x]
    exact hRound _ hx
  exact T.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow T₀ A (hσ).isNondegenerate J₀ ψ hz
    hψ (T.forward_undoHamiltonian_tube_eventually A (hσ).isNondegenerate hz 0) hJ hzero

end JainFirst.Floer.V4

