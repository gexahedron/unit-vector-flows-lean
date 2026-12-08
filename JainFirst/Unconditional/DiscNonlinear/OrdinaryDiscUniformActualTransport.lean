module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscIdentityTransport
public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundScaledTransport
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMarkedConvexTransport
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport

/-! Compose a fixed lift of the side-to-zero ordinary disc with the
literal compactified original insertion, giving its actual strip frame. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 85000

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
local notation "ω₀" => (sphereProductForm_isSymplectic D).isNondegenerate

variable (b : OrdinaryFaceFibre G φ P s x upper)


local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "m₀" => ((fibreDisc b).mark : ℂ)

/-- One fixed original-disc lift and one first-jet constant before
all attachment coordinates and scales. Each resulting T is a genuine
transport of the original, time-zero ordinary face preglue. -/
theorem exists_ordinaryDiscFace_uniform_actual_transport
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian) :
    ∃ (R : D → ℂ → M₃) (C : ℝ), 0 ≤ C ∧
      (∀ d, ContDiffOn ℝ ∞ (R d) closedDisc) ∧
      (∀ d, R d m₀ = 1) ∧
      ∀ (node ε : ℝ) (hε : 0 < ε),
        ∃ T : StripProductTransport
            (MixedStageCompatibleCoreMap.straightened (ordinaryDiscFaceCore b node hε) readAxes),
          EqOn (stripMap T.matrixMap)
            (fun z d ↦ R d (ordinaryMarkedInsertion b node ε z)) Floer.closedStrip ∧
          (ε ≤ 1 → ∀ z ∈ Floer.closedStrip,
            scaleFactor ε (sideCoordinate upper node z) *
              ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip z‖ ≤ C) := by
  have hMnorm : ‖m₀‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  have hm : m₀ ∈ closedDisc := mem_closedBall_zero_iff.2 hMnorm.le
  have hK : IsCompact (closedDisc : Set ℂ) := isCompact_closedBall _ _
  have hCv : Convex ℝ closedDisc := convex_closedBall _ _
  have lifts (d : D) :
      ∃ R : ℂ → M₃, ContDiffOn ℝ ∞ R closedDisc ∧
        (∀ z ∈ closedDisc, R z ∈ SO₃) ∧
        (∀ z ∈ closedDisc, R z *ᵥ ofLp (ordinaryUnwoundDisc b m₀ d : Vec3) =
          ofLp (ordinaryUnwoundDisc b z d : Vec3)) ∧
        R m₀ = 1 := by
    let f (z : ℂ) := ordinaryUnwoundDisc b z d
    have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ f closedDisc :=
      (contMDiff_apply (i := d) :
        ContMDiff Iₛ (𝓡 2) ∞ (fun y : Pt ↦ y d)).comp_contMDiffOn
          (ordinaryUnwoundDisc_smooth b)
    have hRaw : ContDiffOn ℝ ∞ (markedDiscRawVector ∘ f) closedDisc :=
      (contMDiff_unitSphere_raw.comp_contMDiffOn hf).contDiffOn
    exact exists_marked_convex_sphere_transport hK hCv hm f hf.continuousOn hRaw
  choose R hR hSO hAct hMark using lifts
  let M (z : ℂ) (d : D) := R d z
  have hM : ContDiffOn ℝ ∞ M closedDisc := contDiffOn_pi.2 hR
  obtain ⟨C, hC, hScaled⟩ := exists_ordinaryFixedLift_scaled_derivative_bound b M hM
  refine ⟨R, C, hC, hR, hMark, fun node ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := ordinaryDiscFace_transport_of_fixed_disc_lift
    b hH R hR hMark hSO hAct node hε
  refine ⟨T, hT, fun hε₁ z hz ↦ ?_⟩
  rw [fderivWithin_congr hT (hT hz)]
  exact hScaled node ε hε hε₁ z hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinaryDiscFace_uniform_actual_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinaryDiscFace_uniform_actual_transport

end JainFirst.Unconditional.DiscNonlinear
