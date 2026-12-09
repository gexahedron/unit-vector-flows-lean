module

public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# The residual in the genuine Hamiltonian moving frame

For an arbitrary smooth trial map given by the Hamiltonian tube, the time
derivative of the flow cancels the actual Hamiltonian term. The result is
the homogeneous strip residual for the actual pulled complex structure.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

/-- Exact transformation of the geometric residual by the derivative of the
native time map, for every actual trial map in the corresponding local tube. -/
theorem chordFlow_movingFrame_stripResidual (P : StripData form)
    (hω : form.IsNondegenerate) (map : C(ChordInterval × ChordInterval, M))
    (u : ℝ × ℝ → M) {w : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u w)
    (hmap : (fun z : ℝ × ℝ ↦ chordFlow P 0 z.2 (u z)) =ᶠ[𝓝 w] stripMap map) :
    let e := chordFlowTangentTransport P hω (u w) w.2
    (e.symm (NativeInterface.V2.stripResidual P map w) : E) =
      Add.add (α := E) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (1, 0))
        (chordFlowPulledStructure P hω (u w) w.2
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (0, 1))) := by
  let x := u w
  let y := chordFlow P 0 w.2 x
  let e := chordFlowTangentTransport P hω x w.2
  have hy : y = stripMap map w := hmap.eq_of_nhds
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd w
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp (chordVectorField_complete P hω)
    ((chordVectorField_smooth P hω).of_le (by simp)) hτ hu.hasMFDerivAt 0).mfderiv
  have hder (a : ℝ × ℝ) :
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap map) w a : E) =
        (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w a) : E) +
          a.2 • (chordVectorField P w.2 y : E) := by
    have hm := hmap.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    have hh := (DFunLike.congr_fun hm a).symm.trans (DFunLike.congr_fun hD a)
    let ξ : E := chordVectorField P w.2 y
    exact hh.trans (congrArg (fun v : E ↦ v + a.2 • ξ)
      (chordFlowTangentTransport_apply P hω x w.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w a)).symm)
  have hlong : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap map) w (1, 0) : E) =
      e (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (1, 0)) := by
    simpa only [zero_smul, add_zero] using hder (1, 0)
  have htime : (stripTimeDerivative P map w : E) =
      e (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (0, 1)) := by
    have hd := hder (0, 1)
    rw [one_smul, congrArg (fun p : M ↦ (chordVectorField P w.2 p : E)) hy] at hd
    change Sub.sub (α := E) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap map) w (0, 1))
      (chordVectorField P w.2 (stripMap map w)) = _
    rw [hd]
    exact add_sub_cancel_right (show E from e (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (0, 1)))
      (show E from chordVectorField P w.2 (stripMap map w))
  let a := mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (1, 0)
  let b := mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (0, 1)
  have hJ : (P.complexStructure.tangentEndomorphism (w.2, stripMap map w)
      (stripTimeDerivative P map w) : E) =
        P.complexStructure.tangentEndomorphism (w.2, y) (e b) := by
    refine (congrArg (fun z : M ↦
      (P.complexStructure.tangentEndomorphism (w.2, z) (stripTimeDerivative P map w) : E))
      hy.symm).trans ?_
    exact congrArg (fun v : E ↦ (P.complexStructure.tangentEndomorphism (w.2, y) v : E)) htime
  have hres : (NativeInterface.V2.stripResidual P map w : E) =
      (e a : E) + (P.complexStructure.tangentEndomorphism (w.2, y) (e b) : E) :=
    congrArg₂ (fun a b : E ↦ a + b) hlong hJ
  change (e.symm (NativeInterface.V2.stripResidual P map w) : E) =
    Add.add (α := E) a (e.symm (P.complexStructure.tangentEndomorphism (w.2, y) (e b)))
  rw [hres, map_add, e.symm_apply_apply]
  rfl

end JainFirst.Floer.V4
