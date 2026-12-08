module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWSymbol
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTraceRange
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckTraceRank

/-! The actual ordinary W moving boundary defect in the original source.
Constant rank is invoked only on the image of the physically realized
attaching-edge features of this same face, not on fictitious data near it. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "side" => c.2.1
local notation "b" => c.2.2
local notation "S₀" => ({e : ℝ | 0 < e} × ℝ)
local notation "ε₀" => (show (0 : ℝ) < 1 by norm_num)
local notation "m₀" => (ordinaryDiscFaceCore b 0 ε₀)

private def ordinaryW_exactAttachingTrace (ε : ℝ) (hε : 0 < ε) (t : ℝ) : Submodule ℝ Fibre :=
  mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore b 0 hε)
    (((W.ordinary s).frames c).transport 0 ε hε) side t

private def ordinaryW_attaching_feature_image_map (x : S₀) : Features :=
  mixedStageCompatibleCoreSpatialFeatureMap G Aₓ (ordinaryDiscFaceCore b 0 x.1.2) (((W.ordinary s).frames c).transport 0 x.1.1 x.1.2)
    (x.2,sideTime side)

private theorem sideTime_mem_closedStrip (t : ℝ) : (t,sideTime side) ∈ Floer.closedStrip := by
  change sideTime side ∈ Icc (0 : ℝ) 1
  cases c.2.1 <;> simp [sideTime]

/-- On either of the two signed rays belonging to the one attaching
boundary, the actual moving trace has a small frozen angular defect.
The frozen covector is taken on the same native attaching frame. -/
theorem ordinaryW_middleAnnulus_frozen_covector_trace_defect
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    (ℓ : Fibre →L[ℝ] ℝ)
    (hann : ∀ v ∈ mixedStageCompatibleCoreSpatialPlanes G φ Aₓ m₀
      (((W.ordinary s).frames c).transport 0 1 ε₀) side 1,
      ℓ (ordinaryW_frozen_middle_principal s c v) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ,
      Real.exp (-2 * R) ≤ ‖sideCoordinate side 0 (t,sideTime side)‖ →
      ‖sideCoordinate side 0 (t,sideTime side)‖ ≤ Real.exp (-R) →
      let ε := Real.exp (-3 * R)
      ∀ hε : 0 < ε, ∀ v ∈ (W.ordinaryMeasured s c 0 ε hε).native.chart.planes side t,
        ‖ℓ (ordinaryW_frozen_middle_principal s c v)‖ ≤ η * ‖v‖ := by
  let f := ordinaryW_attaching_feature_image_map W s c
  let S : Set Features := range f
  let k₀ := frozenOrdinaryWFeature s c
  let x₀ : S₀ := (⟨1,ε₀⟩,1)
  have hf₀ : f x₀ = k₀ := ordinaryW_attaching_feature_far_eq W s c hw ε₀
  let q₀ : S := ⟨k₀,⟨x₀,hf₀⟩⟩
  let U₀ := nativeDiscNeckFeatureTrace G φ Aₓ m₀ side
  let M : S → (nativeDiscNeckAxisSpace G φ (stage := s) side) →L[ℝ] Fibre :=
    fun q ↦ U₀ q.val
  let ell0 := ℓ.comp (ordinaryW_frozen_middle_principal s c)
  have hHam := retainedNativeDiscAxes_hamiltonian hw c.1
  have hMid (x : S₀) :
      (ordinaryDiscFaceCore b 0 x.1.2).straightened Aₓ (stripTransportMidpoint,stripTransportMidpoint) =
        (m₀).straightened Aₓ (stripTransportMidpoint,stripTransportMidpoint) :=
    (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 x.1.2).trans
      (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 ε₀).symm
  have hDom₀ (q : S) : (q.val,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m₀ := by
    obtain ⟨x,hx⟩ := q.property
    change f x = q.val at hx
    rw [← hx,← nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ Aₓ (ordinaryDiscFaceCore b 0 x.1.2) m₀ (hMid x)]
    obtain ⟨U,_,hU⟩ := hDomains.1 s
    obtain ⟨hRange,hProd⟩ := hU c 0 x.1.1 x.1.2
    exact hProd ⟨hRange (mem_range_self (stripParameter x.2,chordParameter (sideTime side))),
      mem_ball_self W.radius_pos⟩
  have hRng (q : S) (x : S₀) (hx : f x = q.val) : (M q).range = ordinaryW_exactAttachingTrace W s c x.1.1 x.1.2 x.2 := by
    change (nativeDiscNeckFeatureTrace G φ Aₓ m₀ side q.val).range = _
    rw [← hx,← nativeDiscNeckFeatureTrace_eq_of_midpoint G φ Aₓ (ordinaryDiscFaceCore b 0 x.1.2) side m₀ (hMid x)]
    exact nativeDiscNeckFeatureTrace_range_at_edge G φ Aₓ (ordinaryDiscFaceCore b 0 x.1.2) (((W.ordinary s).frames c).transport 0 x.1.1 x.1.2) side x.2
  have hCnt : Continuous M :=
    continuousOn_univ.1 ((continuousOn_nativeDiscNeckFeatureTrace G φ Aₓ m₀ side).comp
      continuous_subtype_val.continuousOn (fun q _ ↦ hDom₀ q))
  have hRank : ∀ q, finrank ℝ (M q).range = finrank ℝ (M q₀).range := by
    intro q
    obtain ⟨x,hx⟩ := q.property
    rw [hRng q x hx,hRng q₀ x₀ hf₀,ordinaryW_exactAttachingTrace,ordinaryW_exactAttachingTrace,
      mixedStageCompatibleCoreSpatialPlanes_finrank,
      mixedStageCompatibleCoreSpatialPlanes_finrank]
  have hKill : ell0.comp (M q₀) = 0 := by
    ext v
    have hmem : M q₀ v ∈ ordinaryW_exactAttachingTrace W s c 1 ε₀ 1 := (hRng q₀ x₀ hf₀) ▸ ⟨v,rfl⟩
    exact hann _ hmem
  let U : Set S := {q | ∀ v ∈ (M q).range, ‖ell0 v‖ ≤ η * ‖v‖}
  have hNear : U ∈ 𝓝 q₀ := eventually_small_on_constantRank_nativeTrace M hCnt q₀ hRank ell0 hKill hη
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.1 hNear
  obtain ⟨C,hC,hFeat⟩ := exists_ordinaryW_discMiddleAnnulus_feature_freeze W s c hw
  have hdec : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hNearR : ∀ᶠ R : ℝ in atTop, C * Real.exp (-R) < d := by
    have hT : Tendsto (fun R : ℝ ↦ C * Real.exp (-R)) atTop (𝓝 (C*0)) :=
      tendsto_const_nhds.mul hdec
    rw [mul_zero] at hT
    exact hT.eventually (gt_mem_nhds hd)
  have hgate : ∀ᶠ R : ℝ in atTop, Real.exp (-R) < 1 / 8 :=
    hdec.eventually (gt_mem_nhds (by norm_num))
  have hPos : ∀ᶠ R : ℝ in atTop, 0 < R :=
    (eventually_ge_atTop (1 : ℝ)).mono (fun _ ↦ lt_of_lt_of_le zero_lt_one)
  filter_upwards [hPos,hgate,hNearR] with R hR hgate hclose
  intro t hin hout
  dsimp only
  intro hε v hv
  let ε := Real.exp (-3 * R)
  let x : S₀ := (⟨ε,hε⟩,t)
  let q : S := ⟨f x,mem_range_self x⟩
  have hFeat' := (hFeat 0 R hR hgate (t,sideTime side)
    (sideTime_mem_closedStrip s c t) hin hout hε).1
  have hDist : dist q q₀ < d := by
    change dist (f x) k₀ < d
    rw [dist_eq_norm]
    exact hFeat'.trans_lt hclose
  have hqU := hU (Metric.mem_ball.2 hDist)
  have hv' : v ∈ (M q).range := by
    rw [hRng q x rfl]
    unfold ordinaryW_exactAttachingTrace
    have hP : (W.ordinaryMeasured s c 0 ε hε).native.chart.planes =
        mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore b 0 hε)
          (((W.ordinary s).frames c).transport 0 ε hε) :=
      ((W.ordinary s).rows c 0 ε hε).property.2.1
    exact hP ▸ hv
  exact hqU v hv'

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_middleAnnulus_frozen_covector_trace_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_middleAnnulus_frozen_covector_trace_defect
