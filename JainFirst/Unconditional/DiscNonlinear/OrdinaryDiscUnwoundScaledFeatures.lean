module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundScaledTransport
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-! A fixed original marked-disc transport controls the full actual
ordinary coefficient first jet, not just frame matrix derivatives. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "Raw" => (D → (Fin 3 → ℝ))
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Rot" => (D → M₃)

variable (b : OrdinaryFaceFibre G φ P s x upper)

/-- Simultaneous control of the real background feature derivative in
the actual scaled source frame. The original time component is kept,
and the physical position and matrices are the fixed marked-disc lifts
composed with the very same original insertion. -/
theorem exists_ordinaryDisc_actual_scaled_feature_derivative
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (R : D → ℂ → M₃) (hR : ∀ d, ContDiffOn ℝ ∞ (R d) closedDisc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ T : StripProductTransport
        (MixedStageCompatibleCoreMap.straightened (ordinaryDiscFaceCore b node hε) readAxes),
        EqOn (stripMap T.matrixMap)
          (fun z d ↦ R d (ordinaryMarkedInsertion b node ε z)) Floer.closedStrip →
        ∀ z ∈ Floer.closedStrip,
          scaleFactor ε (sideCoordinate upper node z) *
            ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G readAxes
              (ordinaryDiscFaceCore b node hε) T) Floer.closedStrip z‖ ≤ C := by
  let Φ (q : ℂ) : Raw × Rot :=
    (fun d ↦ ofLp (ordinaryUnwoundDisc b q d : Vec3), fun d ↦ R d q)
  have hΦ : ContDiffOn ℝ ∞ Φ closedDisc := by
    apply ContDiffOn.prodMk _ (contDiffOn_pi.2 hR)
    apply contDiffOn_pi.2
    intro d
    have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
        (fun q ↦ ordinaryUnwoundDisc b q d) closedDisc :=
      (contMDiff_apply (i := d) :
        ContMDiff Iₛ (𝓡 2) ∞ (fun y : Pt ↦ y d)).comp_contMDiffOn
          (ordinaryUnwoundDisc_smooth b)
    exact (contMDiff_unitSphere_raw.comp_contMDiffOn hf).contDiffOn
  let K := Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ)
  let H (q : ℝ × ℂ) := (q.1, Φ q.2)
  have hSnd : MapsTo (Prod.snd : ℝ × ℂ → ℂ) K closedDisc := fun _ h ↦ h.2
  have hHΦ : ContDiffOn ℝ ∞ H K :=
    contDiff_fst.contDiffOn.prodMk (hΦ.comp contDiff_snd.contDiffOn hSnd)
  obtain ⟨C, hC, hFixed⟩ := exists_ordinaryFixedLift_scaled_actual_insertion_bound b H hHΦ
  refine ⟨C, hC, ?_⟩
  intro node ε hε hε₁ T hT z hz
  let η := ordinaryMarkedInsertion b node ε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G readAxes (ordinaryDiscFaceCore b node hε) T
  let k (q : Point) : ℝ × (Raw × Rot) := H (q.2, η q)
  have hχ : EqOn χ k Floer.closedStrip := by
    intro q hq
    refine Prod.ext (mixedStageCompatibleCoreSpatialFeatureMap_time G readAxes
      (ordinaryDiscFaceCore b node hε) T hq) ?_
    have hBase := ordinaryDiscFace_straightened_eq_fixed_disc b hH node hε hq
    apply Prod.ext
    · have hRaw : (χ q).2.1 = fun d ↦ ofLp
          (stripMap ((ordinaryDiscFaceCore b node hε).straightened readAxes) q d : Vec3) := by
        change (mixedStageCompatibleCoreSpatialFeatures G readAxes (ordinaryDiscFaceCore b node hε) T
          (stripParameter q.1, chordParameter q.2)).2.1 = _
        unfold mixedStageCompatibleCoreSpatialFeatures
        rfl
      exact hRaw.trans (congrArg (fun w : Pt ↦ fun d ↦ ofLp (w d : Vec3)) hBase)
    · change stripMap T.matrixMap q = _
      exact hT hq
  change scaleFactor ε (sideCoordinate upper node z) * ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ _
  rw [fderivWithin_congr hχ (hχ hz)]
  exact hFixed node ε hε hε₁ z hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinaryDisc_actual_scaled_feature_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinaryDisc_actual_scaled_feature_derivative

end JainFirst.Unconditional.DiscNonlinear
