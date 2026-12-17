module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactSpectral
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwiseTrace
import all JainFirst.Floer.V4.PairExistence.ChordFlowEnergy

/-! Pull back an actual limiting trace plane along the same variational
columns that give the frozen principal/potential conjugacy. The lower
and upper normalized planes use one fixed start-chord symplectic form. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1

/-- The normalized trace plane comes from the actual original brane and
is carried to the exact original weighted trace by the given gauge. -/
theorem compactNormalizedPlane_of_actualTrace
    (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) (t : ℝ) (ht : t ∈ Width)
    (e : E ≃L[ℝ] TangentSpace I (g.val chordStart))
    (b : BraneData I M) (hLag : hω.isNondegenerate.IsLagrangianEmbedding b.model b.embedding)
    (hAt : g.val (chordParameter t) ∈ b.support)
    (F : E ≃L[ℝ] TangentSpace I (g.val (chordParameter t)))
    (G : E ≃L[ℝ] E) (Pphys : Submodule ℝ E)
    (hTrace : ∀ v, v ∈ Pphys ↔ b.TangentAt (g.val (chordParameter t)) (F v))
    (hGauge : ∀ v, (F (G v) : E) = chordFlowTangentTransport P hω.isNondegenerate
      (g.val chordStart) t (e v)) :
    let σ := (hω.isNondegenerate.symplecticFormAt (g.val chordStart)).transport e.symm.toLinearEquiv
    let Q := Pphys.comap G.toContinuousLinearMap.toLinearMap
    σ.IsLagrangian Q ∧ MapsTo G Q Pphys ∧ MapsTo G.symm Pphys Q ∧
      ∀ v ∈ Q, b.TangentAt (g.val (chordParameter t))
        (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (e v)) := by
  let x := g.val chordStart
  let y := g.val (chordParameter t)
  let σ := (hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv
  let Q := Pphys.comap G.toContinuousLinearMap.toLinearMap
  let A := chordFlowTangentTransport P hω.isNondegenerate x t
  let B : E ≃L[ℝ] E := e.trans A
  have hy : chordFlow P 0 t x = y := by
    have H := chord_eq_flow P hω.isNondegenerate g (chordParameter t)
    have ht' : (chordParameter t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    simpa only [ht'] using H
  have hB (v : E) : v ∈ Q ↔ b.TangentAt y (B v) := by
    change G v ∈ Pphys ↔ b.TangentAt y (A (e v))
    rw [hTrace, hGauge]
  obtain ⟨p,hp⟩ := hAt
  let Bp : E ≃L[ℝ] TangentSpace I (b.embedding p) := B
  have hTraceB (v : E) : Bp.symm v ∈ Q ↔ b.TangentAt (b.embedding p) v := by
    refine (hB (Bp.symm v)).trans ?_
    change b.TangentAt y (Bp (Bp.symm v)) ↔ b.TangentAt (b.embedding p) v
    rw [Bp.apply_symm_apply]
    exact (congrArg (fun z : M ↦ b.TangentAt z (show E from v)) hp.symm).to_iff
  have hForm : ((hω.isNondegenerate.symplecticFormAt (b.embedding p)).transport
      Bp.symm.toLinearEquiv) = σ := by
    apply SymplecticForm.toBilinForm_injective
    ext v w
    change ((hω.isNondegenerate.symplecticFormAt (b.embedding p)).transport Bp.symm.toLinearEquiv) v w = σ v w
    rw [SymplecticForm.transport_apply]
    change (hω.isNondegenerate.symplecticFormAt (b.embedding p)) (A (e v)) (A (e w)) =
      ((hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv) v w
    rw [SymplecticForm.transport_apply]
    change (hω.isNondegenerate.symplecticFormAt (b.embedding p)) (A (e v)) (A (e w)) =
      (hω.isNondegenerate.symplecticFormAt x) (e v) (e w)
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    exact (congrArg (fun z : M ↦ form.eval₂ z (show E from A (e v)) (show E from A (e w)))
      (hp.trans hy.symm)).trans (chordFlowTangentTransport_area P hω x t (e v) (e w))
  have hQ : σ.IsLagrangian Q := by
    rw [← hForm]
    exact isLagrangian_of_retainedBraneTrace hω.isNondegenerate b p hLag Bp.symm Q hTraceB
  refine ⟨hQ, fun _ hv ↦ hv, ?_, fun v hv ↦ (hB v).1 hv⟩
  intro v hv
  change G (G.symm v) ∈ Pphys
  rwa [G.apply_symm_apply]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- Use the already constructed physical symbol to certify smoothness of
its literal normalized ACS. No unproved smooth spectral choice is used. -/
theorem contDiffOn_normalizedACS_of_actualGauge
    (J : ℝ → AlmostComplexStructure E) (Jp : ℝ → E →L[ℝ] E)
    (G : ℝ → E ≃L[ℝ] E) (hJp : ContDiffOn ℝ ∞ Jp Width)
    (hG : ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width)
    (hG' : ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width)
    (hI : ∀ t ∈ Width, ∀ v, G t (J t v) = Jp t (G t v)) :
    ContDiffOn ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width := by
  refine (hG'.clm_comp (hJp.clm_comp hG)).congr (fun t ht ↦ ?_)
  ext v
  change J t v = (G t).symm (Jp t (G t v))
  rw [← hI t ht v, ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
