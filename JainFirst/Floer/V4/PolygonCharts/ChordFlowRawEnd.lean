module

public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Hamiltonian flow transport for an actual half-strip map

Only local smoothness of the map enters the derivative and area identities.
There is no second chord or equation on an artificial opposite end.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form)

/-- The original map in reversed Hamiltonian time coordinates. -/
def chordFlowRawEnd (u : ℝ × ℝ → M) (q : ℝ × ℝ) : M :=
  chordFlow P q.2 0 (u q)

omit [I.Boundaryless] in
theorem chordFlowRawEnd_recover (hform : form.IsNondegenerate)
    (u : ℝ × ℝ → M) (q : ℝ × ℝ) :
    chordFlow P 0 q.2 (chordFlowRawEnd P u q) = u q := by
  rw [chordFlowRawEnd, chordFlow_trans P hform, chordFlow_self]

omit [I.Boundaryless] in
theorem contMDiffOn_chordFlowRawEnd (hform : form.IsNondegenerate)
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (chordFlowRawEnd P u) U := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  exact (chordFlow_contMDiff P hform).comp_contMDiffOn
    ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn.prodMk hu)

omit [I.Boundaryless] in
/-- The two derivatives of the actual raw map under the same Hamiltonian flow. -/
theorem chordFlowRawEnd_derivatives (hform : form.IsNondegenerate)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u z) :
    let v := chordFlowRawEnd P u
    let e := chordFlowTangentTransport P hform (v z) z.2
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) ∧
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) : E) - chordVectorField P z.2 (u z) := by
  let v := chordFlowRawEnd P u
  let w := fun q : ℝ × ℝ ↦ chordFlow P 0 q.2 (v q)
  have hw : w =ᶠ[𝓝 z] u := Eventually.of_forall (chordFlowRawEnd_recover P hform u)
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v z :=
    ((chordFlow_contMDiff P hform).contMDiffAt.comp z
      ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffAt.prodMk hu)).mdifferentiableAt (by simp)
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp (chordVectorField_complete P hform)
    ((chordVectorField_smooth P hform).of_le (by simp)) hτ hv.hasMFDerivAt 0).mfderiv
  have hDz (a : TangentSpace 𝓘(ℝ, ℝ × ℝ) z) :
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z a : E) =
        (mfderiv I I (chordFlow P 0 z.2) (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) +
          (show ℝ × ℝ from a).2 • (chordVectorField P z.2 (w z) : E) := by
    have hW : (mfderiv 𝓘(ℝ, ℝ × ℝ) I w z a : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I u z a :=
      DFunLike.congr_fun (hw.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)) a
    exact hW.symm.trans (DFunLike.congr_fun hD a)
  have hf (a : ℝ × ℝ) :
      (chordFlowTangentTransport P hform (v z) z.2
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) =
      (mfderiv I I (chordFlow P 0 z.2) (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) :=
    chordFlowTangentTransport_apply P hform (v z) z.2 _
  constructor
  · rw [hf]
    simpa only [zero_smul, add_zero] using (hDz (1, 0)).symm
  · rw [hf]
    have h := hDz (0, 1)
    have hx : (chordVectorField P z.2 (w z) : E) = chordVectorField P z.2 (u z) :=
      congrArg (fun x ↦ (chordVectorField P z.2 x : E)) hw.self_of_nhds
    rw [h, hx, one_smul, add_sub_cancel_right]

/-- The original Hamiltonian-perturbed density is the area of the straightened map. -/
theorem chordFlowRawEnd_area (hform : form.IsSymplectic)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u z) :
    let v := chordFlowRawEnd P u
    form.eval₂ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) =
      form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0))
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) : E) - chordVectorField P z.2 (u z)) := by
  let v := chordFlowRawEnd P u
  let e := chordFlowTangentTransport P hform.isNondegenerate (v z) z.2
  obtain ⟨h₁, h₂⟩ := chordFlowRawEnd_derivatives P hform.isNondegenerate hu
  refine (chordFlowTangentTransport_area P hform (v z) z.2 _ _).symm.trans ?_
  exact congrArg (fun q : M × E × E ↦ form.eval₂ q.1 q.2.1 q.2.2)
    (show (chordFlow P 0 z.2 (v z), e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)),
      e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1))) =
      (u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) : E) - chordVectorField P z.2 (u z)) from
      Prod.ext (chordFlowRawEnd_recover P hform.isNondegenerate u z) (Prod.ext h₁ h₂))

end JainFirst.Floer.V4
