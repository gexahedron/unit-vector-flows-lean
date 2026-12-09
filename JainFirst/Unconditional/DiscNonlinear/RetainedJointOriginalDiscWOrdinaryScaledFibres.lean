module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformFeatures
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficients
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryMidpointCoefficients
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscFiniteCompactFibreLipschitz

/-! The same W's ordinary measured principal and Hadamard coefficients
obey one fibre Lipschitz bound. No global source norm embedding is used. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Tg" => RetainedOrdinaryDiscTag P
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "Point" => (ℝ × ℝ)
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)

theorem RetainedJointOriginalDiscW.exists_ordinary_actual_scaled_fibre_lipschitz
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ) :
    ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
      ∀ (j : Tg) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let s := j.1
        let c := j.2
        let Aₛ := retainedNativeDiscAxes G φ axes εL s
        let m := ordinaryDiscFaceCore c.2.2 node hε
        let J := (P.data s).complexStructure
        let T := ((W.ordinary s).frames c).transport node ε hε
        let G₀ := nativeDiscScaledSpatialPrincipal G φ Aₛ m J
        let Z₀ := nativeDiscScaledSpatialZeroth G φ Aₛ m J
        ∀ z ∈ Floer.closedStrip, ∀ u v : Fibre, u ∈ ball 0 r → v ∈ ball 0 r →
          let j₀ := mixedStageCompatibleCoreSpatialJetAt G Aₛ m T z
          let a := faceSourceFactor c.2.1 node ε z
          let q : Feature := ((j₀.1,(a • j₀.2.1,a • j₀.2.2)),a)
          ‖G₀ (q,u)-G₀ (q,v)‖ ≤ C*‖u-v‖ ∧
            ‖fiberHadamardFactor Z₀ (q,u)-fiberHadamardFactor Z₀ (q,v)‖ ≤ C*‖u-v‖ := by
  classical
  obtain ⟨r,K,hr,hrW,hK,hUse⟩ := W.exists_ordinary_scaled_compact_support hw
  have hf (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite Tg := by unfold RetainedOrdinaryDiscTag; infer_instance
  let A (j : Tg) := retainedNativeDiscAxes G φ axes εL j.1
  let m₀ (j : Tg) := ordinaryDiscFaceCore j.2.2.2 0 (one_pos : (0:ℝ)<1)
  let J (j : Tg) := (P.data j.1).complexStructure
  let Ω (j : Tg) := nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A j) (m₀ j)
  let q (j : Tg) (node ε : ℝ) (hε : 0<ε) (z : Point) : Feature :=
    let p := mixedStageCompatibleCoreSpatialJetAt G (A j) (ordinaryDiscFaceCore j.2.2.2 node hε)
      (((W.ordinary j.1).frames j.2).transport node ε hε) z
    let a := faceSourceFactor j.2.2.1 node ε z
    ((p.1,(a • p.2.1,a • p.2.2)),a)
  let S (j : Tg) : Set Feature :=
    {p | ∃ node ε : ℝ, ∃ hε : 0<ε, ε ≤ 1 ∧ ∃ z ∈ Floer.closedStrip, p = q j node ε hε z}
  have hΩ (j : Tg) : IsOpen (Ω j) := by
    apply (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A j) (m₀ j)).preimage
    unfold nativeDiscScaledSpatialPrimary
    fun_prop
  have hIn (j : Tg) : K j ⊆ Ω j :=
    (hUse j 0 1 (one_pos : (0:ℝ)<1) le_rfl).1
  have hProd (j : Tg) : S j ×ˢ closedBall (0 : Fibre) r ⊆ K j := by
    rintro ⟨x,v⟩ ⟨⟨node,ε,hε,hε₁,z,hz,rfl⟩,hv⟩
    exact (hUse j node ε hε hε₁).2 z hz v (mem_closedBall_zero_iff.1 hv)
  let Gref (j : Tg) := nativeDiscScaledSpatialPrincipal G φ (A j) (m₀ j) (J j)
  let Zref (j : Tg) := nativeDiscScaledSpatialZeroth G φ (A j) (m₀ j) (J j)
  obtain ⟨C,hCpos,hUseLip⟩ := exists_finite_compact_spatial_fibre_lipschitz
    Gref Zref S K Ω hr hK hΩ hIn hProd
    (fun j ↦ contDiffOn_nativeDiscScaledSpatialPrincipal G φ (A j) (m₀ j) (J j))
    (fun j ↦ contDiffOn_nativeDiscScaledSpatialZeroth G φ (A j) (m₀ j) (J j))
  refine ⟨r/2,C,half_pos hr,(half_lt_self hr).trans hrW,hCpos,?_⟩
  intro j node ε hε hε₁
  dsimp only
  intro z hz u v hu hv
  let m := ordinaryDiscFaceCore j.2.2.2 node hε
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : m.straightened (A j) o = (m₀ j).straightened (A j) o :=
    (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH node hε).trans
      (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH 0
        (one_pos : (0:ℝ)<1)).symm
  obtain ⟨hG,hZ⟩ := nativeDiscScaledSpatialCoefficients_eq_of_midpoint G φ (A j) m (m₀ j) (J j) hm
  have hq : q j node ε hε z ∈ S j := ⟨node,ε,hε,hε₁,z,hz,rfl⟩
  change ‖nativeDiscScaledSpatialPrincipal G φ (A j) m (J j) (q j node ε hε z,u) -
      nativeDiscScaledSpatialPrincipal G φ (A j) m (J j) (q j node ε hε z,v)‖ ≤ C*‖u-v‖ ∧
    ‖fiberHadamardFactor (nativeDiscScaledSpatialZeroth G φ (A j) m (J j)) (q j node ε hε z,u) -
      fiberHadamardFactor (nativeDiscScaledSpatialZeroth G φ (A j) m (J j)) (q j node ε hε z,v)‖ ≤ C*‖u-v‖
  rw [hG,hZ]
  exact hUseLip j (q j node ε hε z) hq u v hu hv

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_actual_scaled_fibre_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_actual_scaled_fibre_lipschitz

end JainFirst.Unconditional.DiscNonlinear
