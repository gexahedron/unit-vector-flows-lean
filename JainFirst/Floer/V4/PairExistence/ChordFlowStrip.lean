module

public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Moving the actual strip back by its Hamiltonian flow

The reversed time map sends each asymptotic chord to its initial point, sends the
upper boundary to the time-one preimage of the upper support, and removes the
Hamiltonian term from the equation. The resulting time-dependent complex structure
is the same conjugation used to realize the end spectral gap.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsNondegenerate) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

include hform

/-- The continuous compactified strip in the frame given by the reversed Hamiltonian time map. -/
@[expose]
def chordFlowStraightenedMap : C(ChordInterval × ChordInterval, M) where
  toFun q := chordFlow P q.2.val 0 (u.map q)
  continuous_toFun :=
    (chordFlow_contMDiff P hform).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).prodMk
        u.map.continuous)

theorem chordFlowStraightenedMap_atOutput (t : ChordInterval) :
    chordFlowStraightenedMap hform u (chordStart, t) = output.val chordStart := by
  change chordFlow P t.val 0 (u.map (chordStart, t)) = output.val chordStart
  rw [u.atOutput, ← chord_eq_flow P hform output t, chordFlow_trans P hform, chordFlow_self]

theorem chordFlowStraightenedMap_atInput (t : ChordInterval) :
    chordFlowStraightenedMap hform u (chordFinish, t) = input.val chordStart := by
  change chordFlow P t.val 0 (u.map (chordFinish, t)) = input.val chordStart
  rw [u.atInput, ← chord_eq_flow P hform input t, chordFlow_trans P hform, chordFlow_self]

theorem chordFlowStraightenedMap_atLower (a : ChordInterval) :
    chordFlowStraightenedMap hform u (a, chordStart) ∈ L₀ := by
  change chordFlow P 0 0 (u.map (a, chordStart)) ∈ L₀
  rw [chordFlow_self]
  exact u.atLower a

theorem chordFlowStraightenedMap_atUpper (a : ChordInterval) :
    chordFlowStraightenedMap hform u (a, chordFinish) ∈ chordFlow P 0 1 ⁻¹' L₁ := by
  change chordFlow P 0 1 (chordFlow P 1 0 (u.map (a, chordFinish))) ∈ L₁
  rw [chordFlow_trans P hform, chordFlow_self]
  exact u.atUpper a

/-- On the closed strip the compactified formula agrees with the smooth moving-frame formula. -/
theorem stripMap_chordFlowStraightenedMap {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (chordFlowStraightenedMap hform u) z =
      chordFlow P z.2 0 (stripMap u.map z) := by
  have ht := congrArg Subtype.val
    (show chordParameter z.2 = ⟨z.2, hz⟩ from projIcc_of_mem zero_le_one hz)
  change chordFlow P (chordParameter z.2).val 0 (stripMap u.map z) = _
  rw [ht]

/-- Smoothness holds up to both Lagrangian sides in the moving frame. -/
theorem chordFlowStraightenedMap_smooth :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (chordFlowStraightenedMap hform u)) closedStrip := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  apply ((chordFlow_contMDiff P hform).comp_contMDiffOn
    ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn.prodMk u.smooth)).congr
  intro z hz
  exact stripMap_chordFlowStraightenedMap hform u hz

/-- The forward time map transports the ordinary two strip derivatives to the
Hamiltonian-perturbed derivatives of the original native strip. -/
theorem chordFlowStraightenedMap_derivatives {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let v := stripMap (chordFlowStraightenedMap hform u)
    let e := chordFlowTangentTransport P hform (v z) z.2
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) ∧
    (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) = stripTimeDerivative P u.map z := by
  let v := stripMap (chordFlowStraightenedMap hform u)
  let w := fun x : ℝ × ℝ ↦ chordFlow P 0 x.2 (v x)
  have hnhds : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hw : w =ᶠ[𝓝 z] stripMap u.map := by
    filter_upwards [hnhds] with x hx
    change chordFlow P 0 x.2 (stripMap (chordFlowStraightenedMap hform u) x) = stripMap u.map x
    rw [stripMap_chordFlowStraightenedMap hform u (Ioo_subset_Icc_self hx),
      chordFlow_trans P hform, chordFlow_self]
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v z :=
    ((chordFlowStraightenedMap_smooth hform u).mdifferentiableOn (by simp)).mdifferentiableAt
      (mem_of_superset hnhds (fun _ hx ↦ Ioo_subset_Icc_self hx))
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp (chordVectorField_complete P hform)
    ((chordVectorField_smooth P hform).of_le (by simp)) hτ hv.hasMFDerivAt 0).mfderiv
  have hDz (a : TangentSpace 𝓘(ℝ, ℝ × ℝ) z) :
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z a : E) =
        (mfderiv I I (chordFlow P 0 z.2) (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z a) : E) +
          (show ℝ × ℝ from a).2 • (chordVectorField P z.2 (w z) : E) := by
    have hW : (mfderiv 𝓘(ℝ, ℝ × ℝ) I w z a : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z a :=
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
    have ht := hDz (0, 1)
    have hx : (chordVectorField P z.2 (w z) : E) =
        chordVectorField P z.2 (stripMap u.map z) :=
      congrArg (fun x ↦ (chordVectorField P z.2 x : E)) hw.eq_of_nhds
    change _ = (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1) : E) -
      (chordVectorField P z.2 (stripMap u.map z) : E)
    rw [ht, hx, one_smul, add_sub_cancel_right]

/-- The actual straightened strip satisfies the unperturbed Cauchy–Riemann
equation for the pulled family used in the chord spectral realization. -/
theorem chordFlowStraightenedMap_equation {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let v := stripMap (chordFlowStraightenedMap hform u)
    Add.add (α := E) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))
      (chordFlowPulledStructure P hform (v z) z.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1))) = 0 := by
  let v := stripMap (chordFlowStraightenedMap hform u)
  let e := chordFlowTangentTransport P hform (v z) z.2
  have hbase : chordFlow P 0 z.2 (v z) = stripMap u.map z := by
    change chordFlow P 0 z.2 (stripMap (chordFlowStraightenedMap hform u) z) = _
    rw [stripMap_chordFlowStraightenedMap hform u (Ioo_subset_Icc_self hz),
      chordFlow_trans P hform, chordFlow_self]
  obtain ⟨h₁, h₂⟩ := chordFlowStraightenedMap_derivatives hform u hz
  apply e.injective
  change (e ((mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) : TangentSpace I (v z)) +
    (e.symm (P.complexStructure.tangentEndomorphism (z.2, chordFlow P 0 z.2 (v z))
      (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)))) : TangentSpace I (v z))) : E) = e 0
  rw [map_add, map_zero, e.apply_symm_apply]
  change (_ : E) + _ = 0
  change (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)) : E) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) at h₁
  change (e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) : E) = stripTimeDerivative P u.map z at h₂
  rw [h₁, h₂]
  have hJ := congrArg (fun x ↦ (P.complexStructure.tangentEndomorphism (z.2, x)
    (stripTimeDerivative P u.map z) : E)) hbase
  rw [hJ]
  exact u.equation z hz

end JainFirst.Floer.V4
