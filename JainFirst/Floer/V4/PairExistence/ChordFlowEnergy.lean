module

public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The moving frame preserves the geometric strip energy

The time-dependent Hamiltonian flow preserves the symplectic form. The pulled
complex structures are compatible in the initial tangent fibres, and the same
area density is integrable on the straightened strip.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsSymplectic)

include hform

/-- The actual time maps of the native pair data preserve the given smooth two-form. -/
theorem chordFlow_mpullback (s t : ℝ) :
    TauCeti.mpullback I I (chordFlow P s t) form.1 = form.1 := by
  let H (r : ℝ) (y : M) := P.hamiltonian (r, y)
  have hH (r : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H r) :=
    (P.hamiltonian.contMDiff.comp
      ((contMDiff_const (c := r)).prodMk contMDiff_id)).of_le (by simp)
  have hX (r : ℝ) : form.IsHamiltonianVectorField (H r) (chordVectorField P r) :=
    hform.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H r)
  exact mpullback_timeDependentFlowOf_of_mextDeriv_interior_eq_zero
    (chordVectorField_complete P hform.isNondegenerate)
    ((chordVectorField_smooth P hform.isNondegenerate).of_le (by simp)) form.mdifferentiable
    ((SmoothForm.isClosed_def form).1 hform.isClosed)
    (fun r ↦ by
      rw [SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.1 (hX r),
        mextDeriv_mextDeriv_ofFunction (hH r)]) s t

/-- Tangent transport along the actual chord flow preserves the symplectic pairing. -/
theorem chordFlowTangentTransport_area (x : M) (t : ℝ) (a b : TangentSpace I x) :
    form.eval₂ (chordFlow P 0 t x)
      (chordFlowTangentTransport P hform.isNondegenerate x t a)
      (chordFlowTangentTransport P hform.isNondegenerate x t b) =
    form.eval₂ x a b := by
  rw [chordFlowTangentTransport_apply, chordFlowTangentTransport_apply]
  have h := congrArg (fun α : RoughForm I M ℝ 2 ↦ α x ![a, b])
    (chordFlow_mpullback P hform 0 t)
  simp only [mpullback_apply] at h
  simp only [SmoothBundleForm.eval₂_apply]
  convert h using 2
  ext i
  fin_cases i <;> simp

/-- The complex structure in the moving frame is compatible with the same form. -/
theorem chordFlowPulledStructure_compatible (x : M) (t : ℝ) :
    (∀ v : TangentSpace I x, v ≠ 0 →
      0 < form.eval₂ x v (chordFlowPulledStructure P hform.isNondegenerate x t v)) ∧
    ∀ v w : TangentSpace I x,
      form.eval₂ x (chordFlowPulledStructure P hform.isNondegenerate x t v)
        (chordFlowPulledStructure P hform.isNondegenerate x t w) = form.eval₂ x v w := by
  let e := chordFlowTangentTransport P hform.isNondegenerate x t
  let y := chordFlow P 0 t x
  let J := P.complexStructure.tangentEndomorphism (t, y)
  have he (a b : TangentSpace I x) : form.eval₂ y (e a) (e b) = form.eval₂ x a b :=
    chordFlowTangentTransport_area P hform x t a b
  have heJ (a : TangentSpace I x) :
      e (chordFlowPulledStructure P hform.isNondegenerate x t a) = J (e a) :=
    e.apply_symm_apply _
  constructor
  · intro v hv
    rw [← he, heJ]
    exact P.tame t y (e v) (fun h ↦ hv (e.injective (h.trans e.map_zero.symm)))
  · intro v w
    rw [← he (chordFlowPulledStructure P hform.isNondegenerate x t v) _,
      heJ, heJ, P.invariant, he]

variable {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
  (u : Strip P input output)

/-- The straightened area density is exactly the original Hamiltonian strip density. -/
theorem chordFlowStraightenedMap_density {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let v := stripMap (chordFlowStraightenedMap hform.isNondegenerate u)
    form.eval₂ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)) = stripDensity P u.map z := by
  let v := stripMap (chordFlowStraightenedMap hform.isNondegenerate u)
  have hbase : chordFlow P 0 z.2 (v z) = stripMap u.map z := by
    change chordFlow P 0 z.2 (stripMap (chordFlowStraightenedMap hform.isNondegenerate u) z) = _
    rw [stripMap_chordFlowStraightenedMap hform.isNondegenerate u (Ioo_subset_Icc_self hz),
      chordFlow_trans P hform.isNondegenerate, chordFlow_self]
  obtain ⟨h₁, h₂⟩ := chordFlowStraightenedMap_derivatives hform.isNondegenerate u hz
  refine (chordFlowTangentTransport_area P hform (v z) z.2 _ _).symm.trans ?_
  let e := chordFlowTangentTransport P hform.isNondegenerate (v z) z.2
  exact congrArg (fun q : M × E × E ↦ form.eval₂ q.1 q.2.1 q.2.2)
    (show (chordFlow P 0 z.2 (v z), e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0)),
      e (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1))) =
      (stripMap u.map z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0),
        stripTimeDerivative P u.map z) from Prod.ext hbase (Prod.ext h₁ h₂))

/-- The unperturbed symplectic area density has finite integral on the native open strip. -/
theorem chordFlowStraightenedMap_finiteEnergy :
    let v := stripMap (chordFlowStraightenedMap hform.isNondegenerate u)
    IntegrableOn (fun z : ℝ × ℝ ↦ form.eval₂ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1))) openStrip := by
  refine u.finiteEnergy.congr ?_
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact (chordFlowStraightenedMap_density P hform u hz).symm

end JainFirst.Floer.V4
