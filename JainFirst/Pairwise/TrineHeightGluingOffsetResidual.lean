module

public import JainFirst.Pairwise.TrineHeightGluingTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.Strip

/-!
# Small weighted pregluing residual in the chosen common chart

The common chart is supplied before the estimate. The two original
strips determine the actual coordinate residual, with exponential
decay at a rate selected before the compatible datum. This allows the
same chart to be retained in the component inverses and nonlinear tube.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal residual is small in the original weight for any
already chosen common chart centred at the actual intermediate chord. -/
theorem exists_trineHeight_family_uniform_fixedChart_weightedResidual
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (input middle output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D middle output) (v : Strip D input middle)
      (ψ : Chart), middle.val chordStart ∈ ψ.source → ψ (middle.val chordStart) = 0 →
      ∀ δ : ℝ, 0 ≤ δ → ∃ C > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
        ∃ e : StripLp (E := Fibre) 4,
          (e : Point → Fibre) =ᵐ[μ]
            weightedChartPreglueResidual
              (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph)
              (chordFlowChartPreglueCoordinate D hω u v ψ ℓ) δ ∧
          ‖e‖ ≤ C * Real.exp (-(κ*ℓ)) := by
  obtain ⟨κ,hκ,hTails⟩ := exists_trineHeight_uniform_gluingTailC1 ε hε hπ
  refine ⟨κ,hκ,fun D hH hRound input middle output u v ψ hx hzero δ hδ ↦ ?_⟩
  obtain ⟨r,hr,hBall,_⟩ :=
    exists_trineHeight_gluing_round_ball D ε hH hε hπ hRound middle ψ hx hzero
  obtain ⟨K,hK,hU,hV⟩ := hTails D hH hRound input middle output u v ψ hx hzero
  obtain ⟨B,hB,hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := I₃) D hω u v ψ hκ hK hU hV
  let J := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
  let η := chordFlowChartPreglueCoordinate D hω u v ψ
  have hJ : ContDiffOn ℝ ∞ J ψ.target := contDiffOn_partialChartStructure triangleProductStructure ψ
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fibre) r).exists_bound_of_continuousOn
    (hJ.continuousOn.mono hBall)
  let K₀ := max M 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let C₀ := Real.exp δ * ((1+K₀)*B) * (2 : ℝ) ^ (1/4 : ℝ)
  let C := max B C₀
  refine ⟨C,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_chordFlowPreglue_coordinate_buffer D hω u v ψ hx hzero hr,hSize]
    with ℓ hBuffer hSizeℓ
  have hSub : chordPreglueWindow ⊆ chordPreglueBuffer := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,Ioo_subset_Icc_self hz.2⟩
  have hT : MapsTo (η ℓ) chordPreglueWindow ψ.target :=
    fun z hz ↦ hBall (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)
  have hEta := chordFlowPreglue_coordinate_smoothOn_buffer D hω u v ψ ℓ
    (fun z hz ↦ ⟨(hBuffer z hz).1,(hBuffer z hz).2.1⟩)
  obtain ⟨e,he,hNorm⟩ := exists_weightedChartPreglueResidual_L4 J (η ℓ) δ hδ
    hJ.continuousOn hT hEta hK₀ hB.le
    (fun z hz ↦ (hM _ (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)).trans (le_max_left _ _))
    hSizeℓ
  exact ⟨e,he,hNorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩

end JainFirst.Pairwise.TrineAmbient
