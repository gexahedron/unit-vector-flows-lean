module

public import JainFirst.Pairwise.TrineHeightGluingTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Floer.Strip

/-!
# Physical trine pregluing with its actual weighted residual

Every matching pair of original prescribed-height strips has a smooth
pregluing on the original compactified strip. It keeps both nonlinear
boundary traces and both exterior chord maps, and equals the translated
components outside the fixed neck. The actual residual in the actual
stationary tube frame has exponentially small growing L4 norm. The full
first-jet derivative of that same neck equation satisfies the corresponding
exponential comparison. All decay and chart input are derived from the
height Hamiltonian and local roundness; the strips need not be regular.

The nonlinear correction and inverse-gluing coverage remain separate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 6100000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "J₀" => triangleProductStructure
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞

/-- The common positive rate precedes the compatible datum. Each actual
matching pair has physical compactified pregluings with an exponentially
small original weighted residual and exponentially close neck derivatives.
There is no assumed pregluing, exponential end certificate, residual bound
or replacement of the original closed-strip carrier. -/
theorem exists_trineHeight_family_uniform_twoStripPregluing
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (input middle output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D middle output) (v : Strip D input middle)
      (δ : ℝ), 0 ≤ δ →
    ∃ (ψ : Chart) (hx : middle.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ Fibre),
      ψ (middle.val chordStart) = 0 ∧
      partialChartFrame ψ (middle.val chordStart) hx =
        tangentSpaceCastModel I₃ (middle.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ ∧
      ∃ r > (0 : ℝ), closedBall (0 : Fibre) r ⊆ ψ.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Fibre) r, ∀ w : Fibre,
        chordFlowPulledStructure D (hω).isNondegenerate (ψ.symm y) t w =
          (J₀).toEndomorphism (ψ.symm y) w) ∧
      ∃ C > (0 : ℝ),
      ∀ᶠ R : ℝ in atTop, ∃ (m : C(Square, P)) (e : StripLp (E := Fibre) 4),
        let η := chordFlowChartPreglueCoordinate D hω u v ψ R
        let J := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
        EqOn (stripMap m) (chordFlowChartPreglue D hω u v ψ R) Floer.closedStrip ∧
        ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap m) Floer.closedStrip ∧
        (∀ t : ChordInterval, m (chordStart, t) = output.val t) ∧
        (∀ t : ChordInterval, m (chordFinish, t) = input.val t) ∧
        (∀ s : ChordInterval, m (s, chordStart) ∈ globalTrine) ∧
        (∀ s : ChordInterval, m (s, chordFinish) ∈ globalEquators) ∧
        (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 → stripMap m z = stripMap u.map (z + (R, 0))) ∧
        (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 → stripMap m z = stripMap v.map (z - (R, 0))) ∧
        (∀ z ∈ Floer.openStrip, 1 < |z.1| → stripResidual D m z = 0) ∧
        ContDiffOn ℝ ∞ η chordPreglueBuffer ∧
        MapsTo η chordPreglueBuffer (ball 0 r) ∧
        (∀ z ∈ chordPreglueBuffer, stripMap m z = chordFlowChartTube D ψ (z.2, η z)) ∧
        (∀ z ∈ chordPreglueWindow, ‖η z‖ + ‖fderiv ℝ η z‖ ≤ C * Real.exp (-(κ * R))) ∧
        (∀ z ∈ chordPreglueWindow,
          ‖fderiv ℝ (chartPreglueJetMap J) (η z, fderiv ℝ η z (1, 0), fderiv ℝ η z (0, 1)) -
            fderiv ℝ (chartPreglueJetMap J) (0, 0, 0)‖ ≤ C * Real.exp (-(κ * R))) ∧
        ‖e‖ ≤ C * Real.exp (-(κ * R)) ∧
        ∃ hTarget : MapsTo η chordPreglueWindow ψ.target,
          (e : Point → Fibre) =ᵐ[μ] fun z ↦
            if hz : z ∈ chordPreglueWindow then
              Real.exp (δ * |z.1|) •
                chordFlowChartTubeFrame D (hω).isNondegenerate ψ z.2 (η z)
                  (hTarget hz) (stripResidual D m z)
            else 0 := by
  obtain ⟨κ, hκ, hTails⟩ := exists_trineHeight_uniform_gluingTailC1 ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound input middle output u v δ hδ ↦ ?_⟩
  obtain ⟨ψ,hx,Q₀,Q₁,hzero,hFrame,hlo,hhi⟩ :=
    exists_normalized_prescribedHeightChordChart D ε hH hε hπ middle
  obtain ⟨r,hr,hBall,hRoundBall⟩ :=
    exists_trineHeight_gluing_round_ball D ε hH hε hπ hRound middle ψ hx hzero
  obtain ⟨K,hK,hU,hV⟩ :=
    hTails D hH hRound input middle output u v ψ hx hzero
  obtain ⟨B,hB,hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := I₃) D hω u v ψ hκ hK hU hV
  let J := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let η := chordFlowChartPreglueCoordinate D hω u v ψ
  have hJ : ContDiffOn ℝ ∞ J ψ.target :=
    contDiffOn_partialChartStructure J₀ ψ
  have hZero' : (0 : Fibre) ∈ ψ.target := hzero ▸ ψ.map_source hx
  have hJ0 : ContDiffAt ℝ 1 J 0 := (hJ.of_le (by simp)).contDiffAt (ψ.open_target.mem_nhds hZero')
  obtain ⟨D₁,hD₁,hLin⟩ := Native.BlockG2.neckCoefficient_of_C1_size J hJ0 η hB hκ hSize
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fibre) r).exists_bound_of_continuousOn (hJ.continuousOn.mono hBall)
  let K₀ := max M 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let D₀ := Real.exp δ * ((1+K₀)*B) * (2 : ℝ) ^ (1/4 : ℝ)
  let C := max B (max D₁ D₀)
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨ψ,hx,Q₀,Q₁,hzero,hFrame,hlo,hhi,r,hr,hBall,hRoundBall,C,hC,?_⟩
  filter_upwards [eventually_chordFlowChartPreglue_compactified D hω u v ψ hx hzero Q₀ Q₁ hlo hhi,
    eventually_chordFlowPreglue_coordinate_buffer D hω u v ψ hx hzero hr,
    hSize,hLin] with R hMap hBuffer hSizeR hLinR
  obtain ⟨m,hMap,hSmooth,hMinus,hPlus,hLower,hUpper⟩ := hMap
  have hSub : chordPreglueWindow ⊆ chordPreglueBuffer := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,Ioo_subset_Icc_self hz.2⟩
  have hT : MapsTo (η R) chordPreglueWindow ψ.target :=
    fun z hz ↦ hBall (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)
  have hEta := chordFlowPreglue_coordinate_smoothOn_buffer D hω u v ψ R
    (fun z hz ↦ ⟨(hBuffer z hz).1,(hBuffer z hz).2.1⟩)
  obtain ⟨e,he,heNorm⟩ := exists_weightedChartPreglueResidual_L4 J (η R) δ hδ hJ.continuousOn hT hEta hK₀ hB.le
    (fun z hz ↦ (hM _ (ball_subset_closedBall (hBuffer z (hSub hz)).2.2)).trans (le_max_left _ _)) hSizeR
  have hPhys (z : Point) (hz : z ∈ chordPreglueBuffer) :
      stripMap m z = chordFlowChartTube D ψ (z.2,η R z) :=
    (hMap (show z ∈ Floer.closedStrip from hz.2)).trans
      (chordFlowPreglue_eq_tube_of_buffer D hω u v ψ R (hBuffer z hz).1 (hBuffer z hz).2.1)
  have hR (z : Point) (hz : z ∈ chordPreglueWindow) :
      chordFlowChartTubeFrame D (hω).isNondegenerate ψ z.2 (η R z) (hT hz)
        (stripResidual D m z) =
          chartPreglueJetMap J (η R z,fderiv ℝ (η R) z (1,0),fderiv ℝ (η R) z (0,1)) :=
    chordFlowPreglue_neckResidual D hω u v ψ R m hMap
      (fun w hw ↦ ⟨(hBuffer w hw).1,(hBuffer w hw).2.1,hBall (ball_subset_closedBall (hBuffer w hw).2.2)⟩)
      hz (hT hz) J₀ (hRoundBall z.2 (Ioo_subset_Icc_self hz.2) (η R z) (ball_subset_closedBall (hBuffer z (hSub hz)).2.2))
  refine ⟨m,e,hMap,hSmooth,hMinus,hPlus,hLower,hUpper,?_,?_,?_,hEta,
    fun z hz ↦ (hBuffer z hz).2.2,hPhys,?_,?_,?_,hT,?_⟩
  · intro z hz hs
    exact (hMap hz).trans (chordFlowChartPreglue_left D hω u v ψ R hz hs)
  · intro z hz hs
    exact (hMap hz).trans (chordFlowChartPreglue_right D hω u v ψ R hz hs)
  · exact fun z hz h ↦ chordFlowChartPreglue_residual_zero_off_neck D hω u v ψ R m hMap hz h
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


end JainFirst.Pairwise.TrineAmbient
