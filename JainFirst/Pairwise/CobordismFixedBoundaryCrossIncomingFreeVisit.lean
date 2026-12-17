module

public import JainFirst.Pairwise.CobordismFixedBoundaryBetweenEnds
public import JainFirst.Pairwise.CobordismFixedBoundaryPlanarFreeVisitActual

/-! On the literal cross-incoming zero-H problem, the planar open window
can be cut away from the entire lower graph and both complete chord
graphs without losing an actual interior visit. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise

open Floer GraphTrace EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

def cobordismFixedBoundary_planarProjection : C^∞⟮IM, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ x.1.1, contMDiff_fst.comp contMDiff_fst⟩

/-- The window available for a compactly supported interior-time variation.
Its planar component avoids the whole lower test graph, not just the
endpoints or a compact subset of that graph. -/
def cobordismFixedBoundary_crossIncomingFreeWindow (C R : ℝ) (σ : ℝ → ℝ) :
    Set (ℝ × M) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1.1 ∈ cobordismFixedBoundary_transitionRegion C R ∧
     p.2.1.1.im ≠ σ p.2.1.1.re}

omit [ChartedSpace H N] [IsManifold I ∞ N] in
theorem isOpen_cobordismFixedBoundary_crossIncomingFreeWindow
    (C R : ℝ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    IsOpen (cobordismFixedBoundary_crossIncomingFreeWindow (N := N) C R σ) := by
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (((isOpen_cobordismFixedBoundary_transitionRegion C R).preimage continuous_snd.fst.fst).inter
      ((isClosed_eq (Complex.continuous_im.comp continuous_snd.fst.fst)
        (hσ.comp (Complex.continuous_re.comp continuous_snd.fst.fst))).isOpen_compl))

/-- For cross-incoming strips with the literal zero Hamiltonian and with
split planar equation near the full lower graph, one trace-chosen window
has an actual visit and excludes the full original chord graphs. This
does not construct the common perturbation family or cover same-end strips. -/
theorem exists_cobordismFixedBoundary_crossIncomingFreeWindow
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm IM M} (A : StripData form)
      {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
      (_hZero : ∀ t x, A.hamiltonian (t, x) = 0)
      {U : Set ℂ}, IsOpen U → {w : ℂ | w.im = σ w.re} ⊆ U →
      (let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
       ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace IM x,
         mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t, x) v) =
           Complex.I * mvfderiv IM π x v) →
      ((input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      (∀ (out : Bool) (t : ChordInterval),
        ((t : ℝ), (if out then output else input).val t) ∉
          cobordismFixedBoundary_crossIncomingFreeWindow C R σ) ∧
      ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈
        cobordismFixedBoundary_crossIncomingFreeWindow C R σ := by
  obtain ⟨C, hC, hCentral⟩ := exists_cobordismFixedBoundary_crossIncoming_transitionRegion
    (N := N) (I := I) hR hsmall
  refine ⟨C, hC, ?_⟩
  intro σ P' rest form A input output u hZero U hU hGraph hJ hEnds
  let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  have he : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hre : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1 := by
    intro h
    have him := congrArg Complex.im h
    rcases hEnds with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] at him <;> linarith
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hDist : π (u.map (chordStart, chordFinish)) ≠ π (u.map (chordFinish, chordFinish)) := by
    rw [ho chordFinish, hi chordFinish]
    exact Ne.symm hre
  have hX (t : ℝ) (x : M) (_ : π x ∈ U) :
      mvfderiv IM π x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x) = 0 := by
    rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  obtain ⟨z, hz, hzSlab, hzGraph⟩ := cobordismFixedBoundary_nativeStrip_planarVisit_off_heightGraph
    π u σ hU (isOpen_cobordismFixedBoundary_transitionRegion C R) hGraph hJ hX hDist
    (hCentral σ P' rest A u hZero hEnds)
  refine ⟨?_, ⟨z, hz, hz, hzSlab, hzGraph⟩⟩
  intro out t ht
  have hSlab := ht.2.1.2
  cases out
  · simp only [Bool.false_eq_true, ite_false] at hSlab
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t] at hSlab
    rcases hEnds with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rw [ha] at hSlab
    · exact lt_irrefl _ hSlab.1
    · exact lt_irrefl _ hSlab.2
  · simp only [ite_true] at hSlab
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t] at hSlab
    rcases hEnds with ⟨_, ha⟩ | ⟨ha, _⟩ <;> rw [ha] at hSlab
    · exact lt_irrefl _ hSlab.2
    · exact lt_irrefl _ hSlab.1

end JainFirst.Pairwise
