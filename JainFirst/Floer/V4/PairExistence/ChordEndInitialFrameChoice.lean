module

public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.NativeInterface.V2.Strips

/-! Any accepted literal end frame differs from the native flow frame by
one fixed initial-fibre change. We retain the accepted gap and norm in
that frame instead of transporting the number across equivalent norms. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsNondegenerate)
  {L₀ L₁ : Set M} (lower upper : BraneData I M) (g : HamiltonianChord P L₀ L₁)

/-- A fixed linear identification with the original accepted frame
intertwines the pulled operator and its two physical tangent planes. -/
theorem exists_initialFrameChoice_of_endSpectralRealization
    (hl : Injective lower.embedding) (hu : Injective upper.embedding)
    (a : lower.carrier) (b : upper.carrier)
    (ha : lower.embedding a = g.val chordStart)
    (hb : upper.embedding b = g.val chordFinish)
    {gap : ℝ} (h : EndSpectralRealization P lower upper (chordFlow P 0) g gap) :
    ∃ (R : E ≃L[ℝ] E) (J : ℝ → AlmostComplexStructure E) (F₀ F₁ : Submodule ℝ E),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : E,
        R (chordFlowPulledStructure P hform (g.val chordStart) t w) = J t (R w)) ∧
      (∀ {w : E}, (show TangentSpace I (lower.embedding a) from w) ∈ lower.tangent a → R w ∈ F₀) ∧
      MapsTo R (↑((upper.tangent b).map
        (chordFlowTangentTransport P hform (g.val chordStart) 1).symm.toLinearMap : Submodule ℝ E) : Set E) F₁ ∧
      SpectralGapRealization (TauCeti.Floer.asymptoticOperator J (fun _ ↦ 0)) F₀ F₁ gap := by
  obtain ⟨hc, frame, J, F₀, F₁, hf, hJ, h₀, h₁, hGap⟩ := h
  let R : E ≃L[ℝ] E := frame 0
  let T (t : ℝ) := chordFlowTangentTransport P hform (g.val chordStart) t
  have htF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : E) :
      frame t (T t w) = R w := by
    have hh := hf t ht w
    change frame t (mfderiv I I (chordFlow P 0 t) (g.val chordStart) w) = R w at hh
    rw [← chordFlowTangentTransport_apply] at hh
    exact hh
  refine ⟨R,J,F₀,F₁,?_,?_,?_,hGap⟩
  · intro t ht w
    have hh := hJ t ht (T t w)
    change J t (frame t (T t w)) =
      frame t (P.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (T t w)) at hh
    rw [htF t ht w] at hh
    change R ((T t).symm (P.complexStructure.tangentEndomorphism
      (t,chordFlow P 0 t (g.val chordStart)) (T t w))) = J t (R w)
    let y : E := P.complexStructure.tangentEndomorphism
      (t,chordFlow P 0 t (g.val chordStart)) (T t w)
    have hm : y = P.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (T t w) :=
      congrArg (fun q ↦ (P.complexStructure.tangentEndomorphism (t,q) (T t w) : E)) (hc t ht).symm
    calc
      R ((T t).symm y) = frame t y :=
        (htF t ht ((T t).symm y)).symm.trans (congrArg (frame t) ((T t).apply_symm_apply y))
      _ = J t (R w) := (congrArg (frame t) hm).trans hh.symm
  · intro w hw
    apply (h₀ w).2
    have h0 : chordParameter 0 = chordStart := by ext; simp [chordParameter, projIcc]
    exact (tangentAt_iff_mem_tangent lower hl a (ha.trans (congrArg g.val h0).symm) w).2 hw
  · rintro w ⟨u,hu',rfl⟩
    change R ((T 1).symm u) ∈ F₁
    rw [← htF 1 (by simp) ((T 1).symm u), (T 1).apply_symm_apply]
    apply (h₁ u).2
    have h1 : chordParameter 1 = chordFinish := by ext; simp [chordParameter, projIcc]
    exact (tangentAt_iff_mem_tangent upper hu b (hb.trans (congrArg g.val h1).symm) u).2 hu'

end JainFirst.Floer.V4

/-- info: 'JainFirst.Floer.V4.exists_initialFrameChoice_of_endSpectralRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_initialFrameChoice_of_endSpectralRealization
