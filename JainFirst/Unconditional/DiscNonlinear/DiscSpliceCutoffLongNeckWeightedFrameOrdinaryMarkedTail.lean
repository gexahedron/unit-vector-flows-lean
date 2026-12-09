module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameComplement
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWMarkedNodalLift
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryMidpointCoefficients
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCompactPrincipal

/-! A real-fibre extension of the same fixed ordinary nodal lift, only on
the common marked tail of the two physical arms. This checks finite-fibre
invertibility and the original attaching trace, not an identification of
the old reference-section germs or a change of the completed native W. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (x : mixedStageChord G (P.data s) s) (side : Bool) (b : OrdinaryFaceFibre G φ P s x side)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => RoundGraphSpatialFeature E
local notation "Axis" => nativeDiscNeckAxisSpace G φ (stage := s) side
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B" => (if side then nativeStageBrane s else B₀)
local notation "N" => (B).modelSpace
local notation "c" => (show RetainedOrdinaryDiscCarrier P s from ⟨x,side,b⟩)
local notation "p₀" => ((1,sideTime side) : Point)
local notation "h₀" => (one_pos : (0 : ℝ) < 1)
local notation "m₀" => ordinaryDiscFaceCore b 0 h₀
local notation "Jₛ" => (P.data s).complexStructure

/-- The actual row's real-fibre frame candidate in the original closed
strip coordinates. No new chart or varying choice of right inverse. -/
def ordinaryWMarkedNodalFullFrame (R : N →L[ℝ] Axis) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : Point) : (N × N) →L[ℝ] Fibre :=
  let m := ordinaryDiscFaceCore b node hε
  let T := ((W.ordinary s).frames c).transport node ε hε
  let q := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T p
  markedNodalFullFrame ((ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p)).comp R)
    (mixedStageCompatibleCoreSpatialPrincipal G φ Aₛ m Jₛ ((q,(0,0)),0))

/-- Same original selected R and actual strip principal, in a two-sided
common marked-tail window. The t and Cayley-distance restrictions apply
to either arm and explicitly leave the physical disc centre out. -/
theorem ordinaryWMarkNodalLift_small_tail_full_frame
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    (y : (B).carrier) (hy : (B).embedding y = x.val (sideEndpoint side))
    (R : N →L[ℝ] Axis)
    (hR : (ordinaryWMarkedNodalAxes W s x side b (0,⟨1,h₀⟩,p₀)).comp R =
      ordinaryWMarkedNodalReadout W s x side b y)
    (hTrace : ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ t v,
      ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,(t,sideTime side)) (R v) ∈
        (W.ordinaryMeasured s c node ε hε).native.chart.planes side t) :
    ∃ (e₀ : (N × N) ≃L[ℝ] Fibre) (r : ℝ), 0 < r ∧ r ≤ 1/8 ∧
      (e₀ : (N × N) →L[ℝ] Fibre) = ordinaryWMarkedNodalFullFrame W s x side b R 0 h₀ p₀ ∧
      ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ p : Point, p ∈ Floer.closedStrip →
        |p.2 - sideTime side| < r → ‖discCoordinate side node ε p - 1‖ < r →
        let F := ordinaryWMarkedNodalFullFrame W s x side b R node hε p
        let A := (ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p)).comp R
        F.IsInvertible ∧
        ‖F.comp (e₀.symm : Fibre →L[ℝ] (N × N)) - ContinuousLinearMap.id ℝ Fibre‖ < 1/2 ∧
        (p.2 = sideTime side →
          A.range = (W.ordinaryMeasured s c node ε hε).native.chart.planes side p.1) := by
  let k₀ := frozenOrdinaryWFeature s c
  let T₀ := ((W.ordinary s).frames c).transport 0 1 h₀
  let Λ₀ := mixedStageCompatibleCoreSpatialPlanes G φ Aₛ m₀ T₀ side 1
  let Q₀ := (stripParameter 1, chordParameter (sideTime side))
  let Ω := StripProductTransport.modelSymplecticForm ((m₀).straightened Aₛ)
  let J₀ := mixedStageCompatibleCoreSpatialCompactCentreComplex G Aₛ m₀ T₀ (P.data s) Q₀
  let A (q : Feature) := (nativeDiscNeckFeatureTrace G φ Aₛ m₀ side q).comp R
  let J (q : Feature) := mixedStageCompatibleCoreSpatialPrincipal G φ Aₛ m₀ Jₛ ((q,(0,0)),0)
  let Φ (q : Feature) := markedNodalFullFrame (A q) (J q)
  have hK₀ : mixedStageCompatibleCoreSpatialFeatures G Aₛ m₀ T₀ Q₀ = k₀ :=
    ordinaryW_attaching_feature_far_eq W s c hw h₀
  have hA₀ : A k₀ = ordinaryWMarkedNodalReadout W s x side b y := by
    rw [← hK₀]
    exact hR
  have hJ₀ : J k₀ = J₀.toLinearMap.toContinuousLinearMap := by
    rw [← hK₀]
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex G φ Aₛ m₀ T₀ (P.data s) Q₀
  have hJc : Ω.Compatible J₀ :=
    mixedStageCompatibleCoreSpatialCompactCentreComplex_compatible G Aₛ m₀ T₀ (P.data s) Q₀
  have hΛ₀ : Ω.IsLagrangian Λ₀ :=
    mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ Aₛ m₀ T₀ side 1
  obtain ⟨hAr,hAi⟩ := ordinaryWMarkedNodalReadout_range W s x side b y hy
  have hA₀r : (A k₀).range = Λ₀ := by
    rw [hA₀,hAr]
    exact congrFun (congrFun ((W.ordinary s).rows c 0 1 h₀).property.2.1 side) 1
  have hA₀i : Injective (A k₀) := by
    rw [hA₀]
    exact hAi
  have hΦ₀ : (Φ k₀).IsInvertible := by
    change (markedNodalFullFrame (A k₀) (J k₀)).IsInvertible
    rw [hJ₀]
    exact markedNodalFullFrame_invertible_at_lagrangian Ω J₀ hJc Λ₀ hΛ₀ (A k₀) hA₀i hA₀r
  obtain ⟨e₀,he₀⟩ := hΦ₀
  let U : Set Feature := {q | (q,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ m₀}
  have hU : IsOpen U :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ m₀).preimage
      (continuous_id.prodMk continuous_const)
  have hU₀ : k₀ ∈ U := ordinaryW_frozen_attaching_feature_mem_native_domain W s c hw hDomains h₀
  have hAc : ContinuousOn A U :=
    (continuousOn_nativeDiscNeckFeatureTrace G φ Aₛ m₀ side).clm_comp continuousOn_const
  let i (q : Feature) : RoundGraphSpatialJetFeatures E × Fibre := ((q,(0,0)),0)
  have hi : Continuous i := by unfold i; fun_prop
  have hJc' : ContinuousOn J U :=
    (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ Aₛ m₀ Jₛ).continuousOn.comp
      hi.continuousOn (fun _ h ↦ h)
  let L (q : Feature) := (Φ q).comp (e₀.symm : Fibre →L[ℝ] (N × N))
  have hLc : ContinuousOn L U :=
    (markedNodalFullFrame_continuousOn hAc hJc').clm_comp continuousOn_const
  have hL₀ : L k₀ = ContinuousLinearMap.id ℝ Fibre := by
    apply ContinuousLinearMap.ext
    intro v
    change Φ k₀ (e₀.symm v) = v
    rw [← he₀]
    exact e₀.apply_symm_apply v
  have hLsmall : ∀ᶠ q in 𝓝 k₀, ‖L q - ContinuousLinearMap.id ℝ Fibre‖ < 1/2 := by
    have hc : ContinuousAt (fun q : Feature ↦ L q - ContinuousLinearMap.id ℝ Fibre) k₀ :=
      ((hLc k₀ hU₀).continuousAt (hU.mem_nhds hU₀)).sub continuousAt_const
    have hAt : ‖L k₀ - ContinuousLinearMap.id ℝ Fibre‖ < (1/2 : ℝ) := by
      rw [hL₀,sub_self,norm_zero]
      norm_num
    exact hc.norm.eventually_lt continuousAt_const hAt
  let B₁ := (W.ordinary s).frames c
  let z₀ : ℂ := (fibreDisc b).mark
  let K : Set (ℝ × ℂ) := Icc 0 1 ×ˢ (closedDisc : Set ℂ)
  let H : ℝ × ℂ → Feature := fun q ↦
    (q.1,(fun d ↦ ofLp (ordinaryUnwoundDisc b (z₀*q.2) d : Vec3)),fun d ↦ B₁.fixedLift d (z₀*q.2))
  have hz₀ : ‖z₀‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  have hZ (v : ℂ) (hv : v ∈ closedDisc) : z₀*v ∈ closedDisc := by
    rw [closedDisc,mem_closedBall_zero_iff,norm_mul,hz₀,one_mul]
    exact mem_closedBall_zero_iff.1 hv
  have hH : ContinuousOn H K := by
    have hP : MapsTo (fun q : ℝ × ℂ ↦ z₀*q.2) K closedDisc := fun _ h ↦ hZ _ h.2
    have hM : Continuous (fun q : ℝ × ℂ ↦ z₀*q.2) := continuous_const.mul continuous_snd
    refine continuous_fst.continuousOn.prodMk ((continuousOn_pi.2 (fun d ↦ ?_)).prodMk
      (continuousOn_pi.2 (fun d ↦ (B₁.fixedLift_smooth d).continuousOn.comp hM.continuousOn hP)))
    have hS : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun q ↦ ordinaryUnwoundDisc b q d) closedDisc :=
      (contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun y : D → UnitSphere ↦ y d)).comp_contMDiffOn
        (ordinaryUnwoundDisc_smooth b)
    exact ((contMDiff_unitSphere_raw.comp_contMDiffOn hS).contDiffOn.continuousOn).comp
      hM.continuousOn hP
  have hRef : H (sideTime side,1) = k₀ := by
    change (sideTime side, (fun d ↦ ofLp (ordinaryUnwoundDisc b (z₀*1) d : Vec3)), _) = _
    simp only [mul_one]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext d
      exact congrArg (fun v : D → UnitSphere ↦ ofLp (v d : Vec3)) (ordinaryUnwoundDisc_mark b)
    · funext d
      exact B₁.fixedLift_at_mark d
  have hRefK : (sideTime side,(1 : ℂ)) ∈ K := by
    cases side <;> simp [K,sideTime,closedDisc]
  have hHT : Tendsto H (𝓝[K] (sideTime side,1)) (𝓝 (H (sideTime side,1))) := hH _ hRefK
  rw [hRef] at hHT
  have hNear : {q : ℝ × ℂ | ‖L (H q) - ContinuousLinearMap.id ℝ Fibre‖ < 1/2} ∈
      𝓝[K] (sideTime side,1) :=
    hHT.eventually hLsmall
  obtain ⟨r₀,hr₀,hBall⟩ := Metric.mem_nhdsWithin_iff.1 hNear
  let r := min r₀ (1/8)
  refine ⟨e₀,r,lt_min hr₀ (by norm_num),min_le_right _ _,?_,?_⟩
  · change (e₀ : (N × N) →L[ℝ] Fibre) = _
    rw [he₀]
    unfold ordinaryWMarkedNodalFullFrame
    rw [← hK₀]
    rfl
  intro node ε hε hε₁ p hp ht hz
  let m := ordinaryDiscFaceCore b node hε
  let T := B₁.transport node ε hε
  let q := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T p
  let w := (p.2,discCoordinate side node ε p)
  have hHam := retainedNativeDiscAxes_hamiltonian hw x
  have hRead : q = H w := ordinary_native_feature_readback_fixedLift b hHam B₁.fixedLift node ε hε T
    (B₁.matrix_readback node ε hε) hp
  have hWk : w ∈ K :=
    ⟨hp,mem_closedBall_zero_iff.mpr (discCoordinate_norm_le_one side node hε hp)⟩
  have hWball : w ∈ ball (sideTime side,1) r₀ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(by simpa only [w,Real.dist_eq] using ht.trans_le (min_le_left _ _)),
      (by simpa only [w,dist_eq_norm] using hz.trans_le (min_le_left _ _))⟩
  have hSmall : ‖L q - ContinuousLinearMap.id ℝ Fibre‖ < 1/2 := by
    rw [hRead]
    exact hBall ⟨hWball,hWk⟩
  have hmid := (ordinaryDiscFace_straightened_transport_midpoint b hHam node hε).trans
    (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 h₀).symm
  have hSym : mixedStageCompatibleCoreSpatialPrincipal G φ Aₛ m Jₛ ((q,(0,0)),0) = J q :=
    congrFun (nativeDiscScaledSpatialCoefficients_eq_of_midpoint G φ Aₛ m m₀ Jₛ hmid).1
      (show NativeDiscScaledSpatialInput E from (((q,(0,0)),0),0))
  have hΦ : ordinaryWMarkedNodalFullFrame W s x side b R node hε p = Φ q := by
    change markedNodalFullFrame (A q)
      (mixedStageCompatibleCoreSpatialPrincipal G φ Aₛ m Jₛ ((q,(0,0)),0)) =
      markedNodalFullFrame (A q) (J q)
    exact congrArg (markedNodalFullFrame (A q)) hSym
  have hiΦ : (Φ q).IsInvertible :=
    markedNodalFullFrame_invertible_of_normalized_lt_one (Φ q) e₀ (hSmall.trans (by norm_num))
  refine ⟨?_,?_,?_⟩
  · rw [hΦ]
    exact hiΦ
  · rw [hΦ]
    exact hSmall
  intro ht'
  let A' := (ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p)).comp R
  let Λ := (W.ordinaryMeasured s c node ε hε).native.chart.planes side p.1
  have hLe : A'.range ≤ Λ := by
    rintro _ ⟨v,rfl⟩
    have hp' : p = (p.1,sideTime side) := Prod.ext rfl ht'
    change ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p) (R v) ∈ Λ
    rw [hp']
    exact hTrace node hε hε₁ p.1 v
  let Ω' := StripProductTransport.modelSymplecticForm (m.straightened Aₛ)
  have hΛ : Ω'.IsLagrangian Λ := by
    change Ω'.IsLagrangian (((W.ordinary s).rows c node ε hε).val.chart.planes side p.1)
    rw [congrFun (congrFun ((W.ordinary s).rows c node ε hε).property.2.1 side) p.1]
    exact mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ Aₛ m T side p.1
  exact markedNodalFullFrame_range_eq_of_invertible Ω' Λ hΛ A' (J q) hiΦ hLe

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkNodalLift_small_tail_full_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkNodalLift_small_tail_full_frame
