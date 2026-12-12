module

public import JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import Mathlib.Tactic.Abel

/-!
The second step of the outgoing coordinate change. The input is the
already transported physical datum P (for #353, the outgoing physical
member), and C is the already selected cylindrical datum. This module
does not reconstruct the selected-edge rotation, shear, supports, or
physical character.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4.OtherFinalFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [I.Boundaryless] [CompactSpace M]
  {form : SmoothTwoForm I M}
  (P C : StripData form) (hω : form.IsSymplectic)

local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => ChordInterval
local notation "Q" => T × T

/-- Only the flow reference changes in this auxiliary datum. The physical
almost-complex family is precisely P's original family. -/
def hybrid : StripData form := { P with hamiltonian := C.hamiltonian }

theorem hybrid_flow : chordFlow (hybrid P C) = chordFlow C := by
  funext s t x
  rfl

/-- The nonzero Hamiltonian after applying C's time-to-final flow to P.
C's Hamiltonian is subtracted at the same reinserted physical point. -/
def transportedHamiltonian (q : ℝ × M) : ℝ :=
  let y := chordFlow C 1 q.1 q.2
  P.hamiltonian (q.1, y) - C.hamiltonian (q.1, y)

theorem contMDiff_transportedHamiltonian :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (transportedHamiltonian P C) := by
  have hReinsert : ContMDiff (𝓘(ℝ).prod I) I ∞
      (fun q : ℝ × M ↦ chordFlow C 1 q.1 q.2) :=
    (chordFlow_contMDiff C hω.isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  exact (P.hamiltonian.contMDiff.sub C.hamiltonian.contMDiff).comp
    (contMDiff_fst.prodMk hReinsert)

/-- Here the frame is dictated by C but transports P's actual J and H. -/
def after : StripData form :=
  { chordFinalFrameData (hybrid P C) hω with
    hamiltonian := ⟨transportedHamiltonian P C,
      contMDiff_transportedHamiltonian P C hω⟩ }

/-- The full physical defect is carried by the exact tangent map of
reinsertion. Neither Hamiltonian can be discarded unless P and C happen
to have the same Hamiltonian. -/
theorem residual_covariance (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let A := hybrid P C
    let u := chordFromFinalMap A hω.isNondegenerate v
    let e := chordFinalFrameTransport A hω.isNondegenerate (stripMap v z) z.2
    chordFrameResidual P u z = e (chordFrameResidual (after P C hω) v z) := by
  let A := hybrid P C
  let u := chordFromFinalMap A hω.isNondegenerate v
  let p := stripMap v z
  let F := chordFlow A 1 z.2
  let e := chordFinalFrameTransport A hω.isNondegenerate p z.2
  let HP : M → ℝ := fun y ↦ P.hamiltonian (z.2, y)
  let HC : M → ℝ := fun y ↦ C.hamiltonian (z.2, y)
  let G : M → ℝ := HP - HC
  have hHP : ContMDiff I 𝓘(ℝ) ∞ HP :=
    P.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hHC : ContMDiff I 𝓘(ℝ) ∞ HC :=
    C.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hG : ContMDiff I 𝓘(ℝ) ∞ G := hHP.sub hHC
  have hF : MDifferentiableAt I I F p :=
    ((chordFlow_contMDiff A hω.isNondegenerate).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.mdifferentiableAt (by simp)
  have hp : stripMap u z = F p :=
    stripMap_chordFromFinalMap A hω.isNondegenerate v (Ioo_subset_Icc_self hz)
  have hH : (fun y ↦ (after P C hω).hamiltonian (z.2, y)) = G ∘ F := by
    funext y
    change P.hamiltonian (z.2, chordFlow C 1 z.2 y) -
      C.hamiltonian (z.2, chordFlow C 1 z.2 y) =
      P.hamiltonian (z.2, chordFlow A 1 z.2 y) -
        C.hamiltonian (z.2, chordFlow A 1 z.2 y)
    rw [show chordFlow A = chordFlow C from hybrid_flow P C]
  have hNat : e (form.hamiltonianVectorField (G ∘ F) p) =
      form.hamiltonianVectorField G (F p) := by
    apply hω.isNondegenerate.map_hamiltonianVectorField_of_eval₂ hω.isNondegenerate
    · obtain ⟨a, ha⟩ := e.surjective (form.hamiltonianVectorField G (F p))
      exact ⟨a, ha⟩
    · exact chordFinalFrameTransport_area A hω p z.2
    · intro a
      rw [show e a = mfderiv I I F p a from
        chordFinalFrameTransport_apply A hω.isNondegenerate p z.2 a]
      exact (mvfderiv_comp_apply p (hG.contMDiffAt.mdifferentiableAt (by simp)) hF a).symm
  obtain ⟨hs, ht⟩ := chordFromFinalMap_derivatives A hω.isNondegenerate v hv hz
  have htime : (stripTimeDerivative P u z : E) =
      e (stripTimeDerivative (after P C hω) v z) := by
    have hdiff : (stripTimeDerivative P u z : E) =
        stripTimeDerivative A u z -
          form.hamiltonianVectorField G (stripMap u z) := by
      unfold stripTimeDerivative
      rw [show G = HP - HC from rfl, SmoothTwoForm.hamiltonianVectorField_sub
        (hHP.contMDiffAt.mdifferentiableAt (by simp))
        (hHC.contMDiffAt.mdifferentiableAt (by simp))]
      change _ - form.hamiltonianVectorField HP (stripMap u z) =
        _ - form.hamiltonianVectorField HC (stripMap u z) - _
      abel
    rw [hdiff, ht, hp, ← hNat]
    unfold stripTimeDerivative
    rw [hH, map_sub]
  have hJ (w : E) : e ((after P C hω).complexStructure.tangentEndomorphism (z.2,p) w) =
        P.complexStructure.tangentEndomorphism (z.2,F p) (e w) := by
    change e ((chordFinalFrameFamily A hω.isNondegenerate).tangentEndomorphism
      (z.2,p) w) = _
    rw [chordFinalFrameFamily_apply]
    change e (e.symm (P.complexStructure.tangentEndomorphism (z.2,F p) (e w))) = _
    exact e.apply_symm_apply _
  change chordFrameResidual P u z = e (chordFrameResidual (after P C hω) v z)
  unfold chordFrameResidual
  rw [map_add, hs, hJ]
  have he : (stripMap u z, (stripTimeDerivative P u z : E)) =
      (F p, e (stripTimeDerivative (after P C hω) v z)) := Prod.ext hp htime
  exact congrArg (fun q : M × E ↦
    e (mfderiv S I (stripMap v) z (1, 0)) +
      P.complexStructure.tangentEndomorphism (z.2,q.1) q.2) he

/-- A complete real-parameter chord is carried by the same clocked flow.
The equation uses precisely the transported Hamiltonian used for strips.
The reference C need not equal P. -/
theorem curve_defect_covariance (u : ℝ → M) (t : ℝ)
    (hu : MDifferentiableAt 𝓘(ℝ) I u t) :
    let w : ℝ → M := fun r ↦ chordFlow (I := I) (form := form) C r 1 (u r)
    let e := chordFinalFrameTransport C hω.isNondegenerate (w t) t
    e (mfderiv 𝓘(ℝ) I w t (1 : ℝ) -
        form.hamiltonianVectorField (fun y ↦ (after P C hω).hamiltonian (t, y)) (w t)) =
      mfderiv 𝓘(ℝ) I u t (1 : ℝ) -
        form.hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) (u t) := by
  let w : ℝ → M := fun r ↦ chordFlow (I := I) (form := form) C r 1 (u r)
  let A := chordFlow (I := I) (form := form) C 1 t
  let e := chordFinalFrameTransport C hω.isNondegenerate (w t) t
  let HP : M → ℝ := fun y ↦ P.hamiltonian (t, y)
  let HC : M → ℝ := fun y ↦ C.hamiltonian (t, y)
  let G : M → ℝ := HP - HC
  have hFlow : (fun r : ℝ ↦ chordFlow (I := I) (form := form) C 1 r (w r)) = u := by
    funext r
    change chordFlow C 1 r (chordFlow C r 1 (u r)) = u r
    rw [chordFlow_trans C hω.isNondegenerate, chordFlow_self]
  have hAt : A (w t) = u t := congrFun hFlow t
  have hwm : MDifferentiableAt 𝓘(ℝ) I w t :=
    (chordFlow_contMDiff C hω.isNondegenerate).contMDiffAt.mdifferentiableAt
      (by simp) |>.comp t ((mdifferentiableAt_id.prodMk mdifferentiableAt_const).prodMk hu)
  have hId : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_id t
  have hd := DFunLike.congr_fun
    (hasMFDerivAt_timeDependentFlowOf_comp
      (chordVectorField_complete C hω.isNondegenerate)
      ((chordVectorField_smooth C hω.isNondegenerate).of_le (by simp))
      hId hwm.hasMFDerivAt 1).mfderiv (1 : ℝ)
  change mfderiv 𝓘(ℝ) I (fun r : ℝ ↦ chordFlow C 1 r (w r)) t (1 : ℝ) =
    mfderiv I I A (w t) (mfderiv 𝓘(ℝ) I w t (1 : ℝ)) +
      1 • form.hamiltonianVectorField HC (A (w t)) at hd
  rw [hFlow, ← chordFinalFrameTransport_apply C hω.isNondegenerate, one_smul] at hd
  have hHP : ContMDiff I 𝓘(ℝ) ∞ HP :=
    P.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hHC : ContMDiff I 𝓘(ℝ) ∞ HC :=
    C.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hG : ContMDiff I 𝓘(ℝ) ∞ G := hHP.sub hHC
  have hA : MDifferentiableAt I I A (w t) :=
    ((chordFlow_contMDiff C hω.isNondegenerate).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.mdifferentiableAt (by simp)
  have hNat : e (form.hamiltonianVectorField (G ∘ A) (w t)) =
      form.hamiltonianVectorField G (A (w t)) := by
    apply hω.isNondegenerate.map_hamiltonianVectorField_of_eval₂ hω.isNondegenerate
    · exact e.surjective _
    · exact chordFinalFrameTransport_area C hω (w t) t
    · intro v
      rw [show e v = mfderiv I I A (w t) v from
        chordFinalFrameTransport_apply C hω.isNondegenerate (w t) t v]
      exact (mvfderiv_comp_apply (w t)
        (hG.contMDiffAt.mdifferentiableAt (by simp)) hA v).symm
  change e (mfderiv 𝓘(ℝ) I w t (1 : ℝ) -
      form.hamiltonianVectorField (G ∘ A) (w t)) =
    mfderiv 𝓘(ℝ) I u t (1 : ℝ) - form.hamiltonianVectorField HP (u t)
  rw [map_sub, hNat, hd, show G = HP - HC from rfl,
    SmoothTwoForm.hamiltonianVectorField_sub
      (hHP.contMDiffAt.mdifferentiableAt (by simp))
      (hHC.contMDiffAt.mdifferentiableAt (by simp)), hAt]
  abel

end JainFirst.Floer.V4.OtherFinalFrame
