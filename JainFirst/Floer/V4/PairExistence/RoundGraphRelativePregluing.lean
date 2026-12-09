module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePreglueTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Floer.Strip

/-! Two matching relative-height graph strips have an actual physical
pregluing on the native strip, with an exponentially small weighted
residual and the complete differential of the neck equation. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic (Dart D)
local notation "J₀" => potentialProductStructure (Dart D)
local notation "L" X => V2.decoratedLabels G X
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "AdaptedChart" => PartialDiffeomorph Iₛ 𝓘(ℝ,Eₛ) Mₛ Eₛ ∞

set_option maxHeartbeats 6100000 in
/-- For every two actual native relative-height strips with a common
middle chord, one common normalized chord chart gives an explicit physical
pregluing for every sufficiently large length. Its exact frame residual
is represented in the original growing L4 target and decays exponentially.
The derivative estimate is for the actual chart equation in its full first
jet at the spliced coordinate, with the same exponential rate. -/
theorem exists_roundGraphRelativePair_twoStripPregluing
    (pair : Option V2.Label → Option V2.Label →
      StripData (I := sphereProductModel (Dart D)) (sphereProductForm (Dart D)))
    (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label)
    {input middle output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)}
    (u : Strip (pair X Y) middle output) (v : Strip (pair X Y) input middle)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (ψ : AdaptedChart) (hx : middle.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ Eₛ),
      ψ (middle.val chordStart) = 0 ∧
      partialChartFrame ψ (middle.val chordStart) hx =
        tangentSpaceCastModel Iₛ (middle.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (I := Iₛ) (pair X Y) 0 1 ⁻¹' L Y) Q₁ ∧
      ∃ r > (0 : ℝ), closedBall (0 : Eₛ) r ⊆ ψ.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Eₛ) r, ∀ w : Eₛ,
        chordFlowPulledStructure (pair X Y) (hσ).isNondegenerate (ψ.symm y) t w =
          (J₀).toEndomorphism (ψ.symm y) w) ∧
      ∃ κ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ R : ℝ in atTop, ∃ (m : C(Square,Mₛ)) (e : StripLp (E := Eₛ) 4),
        let η := chordFlowChartPreglueCoordinate (pair X Y) (hσ) u v ψ R
        let J := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
        EqOn (stripMap m) (chordFlowChartPreglue (pair X Y) (hσ) u v ψ R) closedStrip ∧
        ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap m) closedStrip ∧
        (∀ t : ChordInterval, m (chordStart,t) = output.val t) ∧
        (∀ t : ChordInterval, m (chordFinish,t) = input.val t) ∧
        (∀ s : ChordInterval, m (s,chordStart) ∈ L X) ∧
        (∀ s : ChordInterval, m (s,chordFinish) ∈ L Y) ∧
        (∀ z ∈ closedStrip, z.1 ≤ -1 → stripMap m z = stripMap u.map (z + (R,0))) ∧
        (∀ z ∈ closedStrip, 1 ≤ z.1 → stripMap m z = stripMap v.map (z - (R,0))) ∧
        (∀ z ∈ openStrip, 1 < |z.1| → stripResidual (pair X Y) m z = 0) ∧
        ContDiffOn ℝ ∞ η chordPreglueBuffer ∧
        MapsTo η chordPreglueBuffer (ball 0 r) ∧
        (∀ z ∈ chordPreglueBuffer, stripMap m z = chordFlowChartTube (pair X Y) ψ (z.2,η z)) ∧
        (∀ z ∈ chordPreglueWindow, ‖η z‖ + ‖fderiv ℝ η z‖ ≤ C * Real.exp (-(κ*R))) ∧
        (∀ z ∈ chordPreglueWindow,
          ‖fderiv ℝ (chartPreglueJetMap J) (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1)) -
            fderiv ℝ (chartPreglueJetMap J) (0,0,0)‖ ≤ C * Real.exp (-(κ*R))) ∧
        ‖e‖ ≤ C * Real.exp (-(κ*R)) ∧
        ∃ hTarget : MapsTo η chordPreglueWindow ψ.target,
          (e : Point → Eₛ) =ᵐ[μ] fun z ↦
            if hz : z ∈ chordPreglueWindow then
              Real.exp (δ * |z.1|) •
                chordFlowChartTubeFrame (pair X Y) (hσ).isNondegenerate ψ z.2 (η z)
                  (hTarget hz) (stripResidual (pair X Y) m z)
            else 0 := by
  obtain ⟨ψ,hx,Q₀,Q₁,hzero,hFrame,hlo,hhi⟩ :=
    exists_normalized_roundGraphRelativeChordChart G φ pair hH X Y middle
  obtain ⟨r,hr,hBall,hRoundBall⟩ :=
    exists_roundGraphRelativePreglue_round_ball G φ pair hH hRound X Y middle ψ hx hzero
  obtain ⟨κ,hκ,K,hK,hU,hV⟩ :=
    exists_roundGraphRelativePreglue_commonTailC1 G φ pair hH hRound X Y u v ψ hx hzero
  obtain ⟨B,hB,hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := Iₛ) (pair X Y) (hσ) u v ψ hκ hK hU hV
  let J := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let η := chordFlowChartPreglueCoordinate (pair X Y) (hσ) u v ψ
  have hJ : ContDiffOn ℝ ∞ J ψ.target :=
    contDiffOn_partialChartStructure (J₀) ψ
  have hZero' : (0 : Eₛ) ∈ ψ.target := hzero ▸ ψ.map_source hx
  have hJ0 : ContDiffAt ℝ 1 J 0 := (hJ.of_le (by simp)).contDiffAt (ψ.open_target.mem_nhds hZero')
  obtain ⟨D₁,hD₁,hLin⟩ := Native.BlockG2.neckCoefficient_of_C1_size J hJ0 η hB hκ hSize
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Eₛ) r).exists_bound_of_continuousOn (hJ.continuousOn.mono hBall)
  let K₀ := max M 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let D₀ := Real.exp δ * ((1+K₀)*B) * (2 : ℝ) ^ (1/4 : ℝ)
  let C := max B (max D₁ D₀)
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨ψ,hx,Q₀,Q₁,hzero,hFrame,hlo,hhi,r,hr,hBall,hRoundBall,κ,hκ,C,hC,?_⟩
  filter_upwards [eventually_chordFlowChartPreglue_compactified (pair X Y) (hσ) u v ψ hx hzero Q₀ Q₁ hlo hhi,
    eventually_chordFlowPreglue_coordinate_buffer (pair X Y) (hσ) u v ψ hx hzero hr,
    hSize,hLin] with R hMap hBuffer hSizeR hLinR
  obtain ⟨m,hMap,hSmooth,hMinus,hPlus,hLower,hUpper⟩ := hMap
  have hSub : chordPreglueWindow ⊆ chordPreglueBuffer := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,Ioo_subset_Icc_self hz.2⟩
  have hT : MapsTo (η R) chordPreglueWindow ψ.target :=
    fun z hz ↦ hBall (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)
  have hEta := chordFlowPreglue_coordinate_smoothOn_buffer (pair X Y) (hσ) u v ψ R
    (fun z hz ↦ ⟨(hBuffer z hz).1,(hBuffer z hz).2.1⟩)
  obtain ⟨e,he,heNorm⟩ := exists_weightedChartPreglueResidual_L4 J (η R) δ hδ hJ.continuousOn hT hEta hK₀ hB.le
    (fun z hz ↦ (hM _ (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)).trans (le_max_left _ _)) hSizeR
  have hPhys (z : Point) (hz : z ∈ chordPreglueBuffer) :
      stripMap m z = chordFlowChartTube (pair X Y) ψ (z.2,η R z) :=
    (hMap (show z ∈ closedStrip from hz.2)).trans
      (chordFlowPreglue_eq_tube_of_buffer (pair X Y) (hσ) u v ψ R (hBuffer z hz).1 (hBuffer z hz).2.1)
  have hR (z : Point) (hz : z ∈ chordPreglueWindow) :
      chordFlowChartTubeFrame (pair X Y) (hσ).isNondegenerate ψ z.2 (η R z) (hT hz)
        (stripResidual (pair X Y) m z) =
          chartPreglueJetMap J (η R z,fderiv ℝ (η R) z (1,0),fderiv ℝ (η R) z (0,1)) :=
    chordFlowPreglue_neckResidual (pair X Y) (hσ) u v ψ R m hMap
      (fun w hw ↦ ⟨(hBuffer w hw).1,(hBuffer w hw).2.1,hBall (ball_subset_closedBall (hBuffer w hw).2.2)⟩)
      hz (hT hz) (J₀) (hRoundBall z.2 (Ioo_subset_Icc_self hz.2) (η R z) (ball_subset_closedBall (hBuffer z (hSub hz)).2.2))
  refine ⟨m,e,hMap,hSmooth,hMinus,hPlus,hLower,hUpper,?_,?_,?_,hEta,
    fun z hz ↦ (hBuffer z hz).2.2,hPhys,?_,?_,?_,hT,?_⟩
  · intro z hz hs
    exact (hMap hz).trans (chordFlowChartPreglue_left (pair X Y) (hσ) u v ψ R hz hs)
  · intro z hz hs
    exact (hMap hz).trans (chordFlowChartPreglue_right (pair X Y) (hσ) u v ψ R hz hs)
  · exact fun z hz h ↦ chordFlowChartPreglue_residual_zero_off_neck (pair X Y) (hσ) u v ψ R m hMap hz h
  · intro z hz
    exact (hSizeR z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro z hz
    have hD : DifferentiableAt ℝ J (η R z) :=
      (hJ.contDiffAt (ψ.open_target.mem_nhds (hT hz))).differentiableAt (by simp)
    rw [(hasFDerivAt_chartPreglueJetMap J (w := (η R z, fderiv ℝ (η R) z (1,0),
      fderiv ℝ (η R) z (0,1))) hD).fderiv,
      (hasFDerivAt_chartPreglueJetMap J (w := (0,0,0)) hJ0.differentiableAt_one).fderiv]
    have hZ : StripGluing.quasilinearJetCoefficient (J 0) (fderiv ℝ J 0) 0 0 =
        StripGluing.quasilinearJetCoefficient (J 0) 0 0 0 := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [StripGluing.quasilinearJetCoefficient_apply,map_zero,
        zero_apply,add_zero]
    change ‖StripGluing.quasilinearJetCoefficient (J (η R z)) (fderiv ℝ J (η R z)) 0
      (fderiv ℝ (η R) z (0,1)) - StripGluing.quasilinearJetCoefficient (J 0) (fderiv ℝ J 0) 0 0‖ ≤ _
    rw [hZ]
    exact (hLinR z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left D₁ D₀).trans (le_max_right B (max D₁ D₀))) (Real.exp_nonneg _))
  · exact heNorm.trans (mul_le_mul_of_nonneg_right
      ((le_max_right D₁ D₀).trans (le_max_right B (max D₁ D₀))) (Real.exp_nonneg _))
  filter_upwards [he] with z hz
  rw [hz,weightedChartPreglueResidual]
  by_cases h : z ∈ chordPreglueWindow
  · rw [indicator_of_mem h,dite_eq_left h,hR z h]
  · rw [indicator_of_notMem h,dite_eq_right h]

end JainFirst.Floer.V4
