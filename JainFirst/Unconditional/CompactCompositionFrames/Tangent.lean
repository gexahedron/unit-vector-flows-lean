module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.Flow
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! The derivative along the sphere product carries actual tangent frames to actual tangent frames under the specified Hamiltonian diffeomorphism. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)

def chordMap (t : ℝ) : Target ≃ₘ^∞⟮Iₛ,Iₛ⟯ Target where
  toFun := C.flow t
  invFun := C.back t
  left_inv := C.back_flow t
  right_inv := C.flow_back t
  contMDiff_toFun := C.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := C.back_smooth.comp (contMDiff_const.prodMk contMDiff_id)

namespace AmbientFlow

variable {C} (F : AmbientFlow C)
local notation "Amb" => (D → Vec3)

def vertical (q : ℝ × Amb) : Amb →L[ℝ] Amb :=
  (fderiv ℝ F.forward q).comp (ContinuousLinearMap.inr ℝ ℝ Amb)

theorem vertical_smooth : ContDiff ℝ ∞ F.vertical :=
  (F.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem vertical_incl {t : ℝ} (ht : t ∈ Width) (x : Target) :
    (F.vertical (t,incl x)).comp (mfderiv Iₛ 𝓘(ℝ,Amb) incl x) =
      (mfderiv Iₛ 𝓘(ℝ,Amb) incl (C.flow t x)).comp (mfderiv Iₛ Iₛ (chordMap C t) x) := by
  let d := chordMap C t
  let m := fun p : Amb ↦ F.forward (t,p)
  have hm : ContDiff ℝ ∞ m := F.smooth.comp (contDiff_const.prodMk contDiff_id)
  have he : m ∘ incl = incl ∘ d := funext (F.read t ht)
  have hd := mfderiv_congr (I := Iₛ) (I' := 𝓘(ℝ,Amb)) (x := x) he
  rw [mfderiv_comp x (hm.contMDiff.mdifferentiableAt (by simp))
      ((incl).contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp x ((incl).contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hd
  have hv : HasFDerivAt m (F.vertical (t,incl x)) (incl x) :=
    ((F.smooth.differentiable (by simp) (t,incl x)).hasFDerivAt.comp (incl x)
      (hasFDerivAt_prodMk_right t (incl x)))
  rw [hv.fderiv] at hd
  exact hd

def push (f : Base) : Base := (f.1,F.forward (f.1,f.2.1),(F.vertical (f.1,f.2.1)).comp f.2.2)

theorem push_smooth : ContDiff ℝ ∞ F.push := by
  have h : ContDiff ℝ ∞ (fun f : Base ↦ (f.1,f.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact contDiff_fst.prodMk ((F.smooth.comp h).prodMk ((F.vertical_smooth.comp h).clm_comp
    (contDiff_snd.comp contDiff_snd)))

theorem push_actual {f : Base} (ht : f.1 ∈ Width) (hf : ActualFrameFeature incl f) :
    ActualFrameFeature incl (F.push f) := by
  obtain ⟨x,hx,e,he⟩ := hf
  let d := chordMap C f.1
  refine ⟨d x,?_,e.trans (d.mfderivToContinuousLinearEquiv (by simp) x),?_⟩
  · change incl (C.flow f.1 x) = F.forward (f.1,f.2.1)
    rw [← hx, F.read f.1 ht]
  · intro v
    change F.vertical (f.1,f.2.1) (f.2.2 v) = _
    rw [he, ← hx]
    have h := DFunLike.congr_fun (F.vertical_incl ht x) (e v)
    simp only [ContinuousLinearMap.comp_apply] at h
    refine h.trans ?_
    rw [ContinuousLinearEquiv.trans_apply]
    exact congrArg (mfderiv Iₛ 𝓘(ℝ,Amb) incl (d x))
      (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe d (by simp)) (e v)).symm

end AmbientFlow

end JainFirst.Unconditional.CompactCompositionFrames
