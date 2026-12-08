module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckFeatureJets
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureReadback

/-! Apply the annular freezing result to the exact already chosen ordinary
W frame. The three primary features converge to the original attaching
time, chord start in its unwound frame, and literal identity matrices. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Features" => RoundGraphSpatialFeature E
local notation "b" => c.2.2
local notation "side" => c.2.1
local notation "F₀" => (show Features from (sideTime side,
  (fun d ↦ ofLp (c.1.val chordStart d : Vec3)), fun _ ↦ 1))

theorem exists_ordinaryW_discMiddleAnnulus_feature_freeze (hw : StageWeight G φ P δ) :
    ∃ C ≥ (0 : ℝ), ∀ (node R : ℝ), 0 < R → Real.exp (-R) < 1 / 8 →
      ∀ p ∈ Floer.closedStrip,
        Real.exp (-2 * R) ≤ ‖sideCoordinate side node p‖ →
        ‖sideCoordinate side node p‖ ≤ Real.exp (-R) →
        ∀ (hε : 0 < Real.exp (-3 * R)),
        let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₓ
          (ordinaryDiscFaceCore b node hε) (((W.ordinary s).frames c).transport node
            (Real.exp (-3 * R)) hε)
        ‖χ p - F₀‖ ≤ C * Real.exp (-R) ∧
        faceSourceFactor side node (Real.exp (-3 * R)) p *
          ‖fderivWithin ℝ χ Floer.closedStrip p‖ ≤ C * Real.exp (-R) := by
  let B := (W.ordinary s).frames c
  let p₀ : ℂ := (fibreDisc b).mark
  let K := Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ)
  let H : ℝ × ℂ → Features := fun q ↦
    (q.1, (fun d ↦ ofLp (ordinaryUnwoundDisc b q.2 d : Vec3)), fun d ↦ B.fixedLift d q.2)
  let L : ℝ × ℂ → ℝ × ℂ := fun q ↦ (q.1,p₀*q.2)
  have hp₀ : ‖p₀‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  have hL : MapsTo L K K := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change p₀*q.2 ∈ closedDisc
    rw [closedDisc,mem_closedBall_zero_iff,norm_mul,hp₀,one_mul]
    exact mem_closedBall_zero_iff.1 hq.2
  have hLs : ContDiff ℝ ∞ L := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hR : ContDiffOn ℝ ∞
      (fun q : ℂ ↦ (fun d ↦ ofLp (ordinaryUnwoundDisc b q d : Vec3))) closedDisc :=
    contDiffOn_pi.2 fun d ↦ by
      have hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
          (fun q ↦ ordinaryUnwoundDisc b q d) closedDisc :=
        (contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun y : Pt ↦ y d)).comp_contMDiffOn
          (ordinaryUnwoundDisc_smooth b)
      exact (contMDiff_unitSphere_raw.comp_contMDiffOn hC).contDiffOn
  have hSnd : MapsTo (Prod.snd : ℝ × ℂ → ℂ) K closedDisc := fun _ h ↦ h.2
  have hH : ContDiffOn ℝ ∞ H K := contDiff_fst.contDiffOn.prodMk
    ((hR.comp contDiff_snd.contDiffOn hSnd).prodMk
      ((contDiffOn_pi.2 B.fixedLift_smooth).comp contDiff_snd.contDiffOn hSnd))
  obtain ⟨C,hC,hDer⟩ := exists_discMiddleAnnulus_fixed_feature_freeze (H ∘ L)
    (hH.comp hLs.contDiffOn hL)
  refine ⟨C,hC,fun node R hR hgate p hp hin hout hε ↦ ?_⟩
  let ε := Real.exp (-3 * R)
  let T := B.transport node ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₓ (ordinaryDiscFaceCore b node hε) T
  let k : Point → Features := fun q ↦ (H ∘ L) (q.2,discCoordinate side node ε q)
  have hHam := retainedNativeDiscAxes_hamiltonian hw c.1
  have hχ : EqOn χ k Floer.closedStrip :=
    ordinary_native_feature_readback_fixedLift b hHam B.fixedLift node ε hε T
      (B.matrix_readback node ε hε)
  have hMark : (H ∘ L) (sideTime side,1) = F₀ := by
    simp only [Function.comp_apply,H,L,mul_one]
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · change (fun d ↦ ofLp (ordinaryUnwoundDisc b (fibreDisc b).mark d : Vec3)) =
          (fun d ↦ ofLp (c.1.val chordStart d : Vec3))
        rw [ordinaryUnwoundDisc_mark]
      · funext d
        exact B.fixedLift_at_mark d
  obtain ⟨hVal,hJet⟩ := hDer side node R hR hgate p hp hin hout
  change ‖χ p - F₀‖ ≤ _ ∧
    faceSourceFactor side node ε p * ‖fderivWithin ℝ χ Floer.closedStrip p‖ ≤ _
  rw [hχ hp, ← hMark, fderivWithin_congr hχ (hχ hp)]
  exact ⟨hVal,hJet⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_discMiddleAnnulus_feature_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_discMiddleAnnulus_feature_freeze
