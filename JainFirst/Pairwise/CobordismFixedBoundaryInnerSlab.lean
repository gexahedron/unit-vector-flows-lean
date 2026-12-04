module

public import JainFirst.Pairwise.CobordismFixedBoundaryBetweenEnds
public import JainFirst.Pairwise.CobordismFixedBoundaryPlanarGraphOnlyVisit

/-! A trace-selected central slab with a positive margin from both
literal incoming levels, retaining native regularization visits under splitting
on the graph itself. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

/-- A fixed narrower slab separating the whole closure from the two
incoming planar levels. -/
def cobordismFixedBoundary_innerTransitionRegion (C R : ℝ) : Set ℂ :=
  let H := 8 * R * horizontalTraceRotation.im
  cobordismFixedBoundary_transitionRegion C R ∩
    {z | z.im ∈ Ioo (H / 4) (3 * H / 4)}

theorem isOpen_cobordismFixedBoundary_innerTransitionRegion (C R : ℝ) :
    IsOpen (cobordismFixedBoundary_innerTransitionRegion C R) :=
  (isOpen_cobordismFixedBoundary_transitionRegion C R).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- An original zero-H strip between the two different incoming planar
heights meets the narrower open central slab in the actual strip interior. The
slab is chosen from the trace, before the graph and the strip. -/
theorem exists_cobordismFixedBoundary_crossIncoming_innerTransitionRegion
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)}
      (A : StripData form)
      {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output),
      (∀ t x, A.hamiltonian (t, x) = 0) →
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      ∃ z ∈ openStrip, (stripMap u.map z).1.1 ∈ cobordismFixedBoundary_innerTransitionRegion C R := by
  obtain ⟨C, hC, hCentral⟩ := exists_cobordismFixedBoundary_transitionRegion_of_trace hR hsmall
  refine ⟨C, hC, ?_⟩
  intro σ P' rest form A input output u hZero hEnds
  let H : ℝ := 8 * R * horizontalTraceRotation.im
  have hH : 0 < H := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  let w (a : ChordInterval) := (u.map (a, chordFinish)).1.1.im
  have hw : Continuous w :=
    Complex.continuous_im.comp ((u.map.continuous.comp (continuous_id.prodMk continuous_const)).fst.fst)
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hIn : w chordFinish = (input.val chordStart).1.1.im :=
    congrArg (fun x : CobordismFixedBoundaryAmbient N ↦ x.1.1.im) (hi chordFinish)
  have hOut : w chordStart = (output.val chordStart).1.1.im :=
    congrArg (fun x : CobordismFixedBoundaryAmbient N ↦ x.1.1.im) (ho chordFinish)
  have hmem : (0 : ℝ) ∈ range w ∧ H ∈ range w := by
    rcases hEnds with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨⟨chordFinish, hIn.trans h₀⟩, ⟨chordStart, hOut.trans h₁⟩⟩
    · exact ⟨⟨chordStart, hOut.trans h₀⟩, ⟨chordFinish, hIn.trans h₁⟩⟩
  have hMid : H / 2 ∈ Ioo (0 : ℝ) H := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha⟩ := (isPreconnected_range hw).Icc_subset hmem.1 hmem.2 (Ioo_subset_Icc_self hMid)
  have ha₀ : a ≠ chordStart := by
    intro he
    rw [he, hOut] at ha
    rcases hEnds with ⟨_, hh⟩ | ⟨hh, _⟩ <;> rw [hh] at ha <;> change _ = H / 2 at ha <;> linarith
  have ha₁ : a ≠ chordFinish := by
    intro he
    rw [he, hIn] at ha
    rcases hEnds with ⟨hh, _⟩ | ⟨_, hh⟩ <;> rw [hh] at ha <;> change _ = H / 2 at ha <;> linarith
  have haI : (a : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne a.property.1 (fun h ↦ ha₀ (Subtype.ext h.symm)),
     lt_of_le_of_ne a.property.2 (fun h ↦ ha₁ (Subtype.ext h))⟩
  have hAt : (u.map (a, chordFinish)).1.1 ∈ cobordismFixedBoundary_innerTransitionRegion C R :=
    ⟨hCentral (u.map (a, chordFinish)).1 (u.atUpper a).1 (by
      change w a ∈ Ioo (0 : ℝ) H
      rw [ha]
      exact hMid), by
      change w a ∈ Ioo (H / 4) (3 * H / 4)
      rw [ha]
      exact ⟨by linarith, by linarith⟩⟩
  let f (t : ℝ) := (u.map (a, chordParameter t)).1.1
  have hf : Continuous f :=
    (u.map.continuous.comp (continuous_const.prodMk (continuous_projIcc (h := zero_le_one)))).fst.fst
  have hOne : f 1 ∈ cobordismFixedBoundary_innerTransitionRegion C R := by
    change (u.map (a, chordParameter 1)).1.1 ∈ _
    rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem
      (show (0 : ℝ) ≤ 1 from zero_le_one) (right_mem_Icc.2 zero_le_one)]
    exact hAt
  have hc : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  obtain ⟨t, htRegion, ht⟩ := mem_closure_iff.1 hc _
    ((isOpen_cobordismFixedBoundary_innerTransitionRegion C R).preimage hf) hOne
  refine ⟨(finiteStripParameter a, t), ht, ?_⟩
  change (u.map (stripParameter (finiteStripParameter a), chordParameter t)).1.1 ∈ _
  rw [stripParameter_finiteStripParameter a haI]
  exact htRegion

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

/-- The active free window has bounded planar coordinates with positive
clearance from the full incoming chord graphs. -/
def cobordismFixedBoundary_innerFreeWindow (C R : ℝ) (σ : ℝ → ℝ) : Set (ℝ × M) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1.1 ∈ cobordismFixedBoundary_innerTransitionRegion C R ∧
    p.2.1.1.im ≠ σ p.2.1.1.re}

omit [ChartedSpace H N] [IsManifold I ∞ N] in
theorem isOpen_cobordismFixedBoundary_innerFreeWindow
    (C R : ℝ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    IsOpen (cobordismFixedBoundary_innerFreeWindow (N := N) C R σ) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (((isOpen_cobordismFixedBoundary_innerTransitionRegion C R).preimage continuous_snd.fst.fst).inter
      ((isClosed_eq (Complex.continuous_im.comp continuous_snd.fst.fst)
        (hσ.comp (Complex.continuous_re.comp continuous_snd.fst.fst))).isOpen_compl))

/-- The trace chooses a single narrow planar slab before the strip or graph
data. Cross-incoming strips have an actual off-graph visit there assuming
the exact split planar equation only on the graph. The closure of this
free window is disjoint from both complete actual chord graphs. -/
theorem exists_cobordismFixedBoundary_crossIncoming_innerFreeWindow
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm IM M} (A : StripData form)
      {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output),
      (∀ t x, A.hamiltonian (t, x) = 0) →
      (let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
       ∀ (t : ℝ) (x : M), (π x).im = σ (π x).re → ∀ v : TangentSpace IM x,
         mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t, x) v) =
           Complex.I * mvfderiv IM π x v) →
      ((input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      (∀ (out : Bool) (t : ChordInterval),
        ((t : ℝ), (if out then output else input).val t) ∉
          closure (cobordismFixedBoundary_innerFreeWindow C R σ)) ∧
      ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈
        cobordismFixedBoundary_innerFreeWindow C R σ := by
  obtain ⟨C, hC, hCentral⟩ := exists_cobordismFixedBoundary_crossIncoming_innerTransitionRegion
    (N := N) (I := I) hR hsmall
  refine ⟨C, hC, ?_⟩
  intro σ P' rest form A input output u hZero hJ hEnds
  let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  let Ht := 8 * R * horizontalTraceRotation.im
  have he : 0 < Ht := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hre : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1 := by
    intro h
    have him := congrArg Complex.im h
    change (input.val chordStart).1.1.im = (output.val chordStart).1.1.im at him
    rcases hEnds with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] at him <;> linarith
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hDist : π (u.map (chordStart,chordFinish)) ≠ π (u.map (chordFinish,chordFinish)) := by
    rw [ho chordFinish, hi chordFinish]
    exact Ne.symm hre
  have hX (t : ℝ) (x : M) (_ : (π x).im = σ (π x).re) :
      mvfderiv IM π x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x) = 0 := by
    rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  obtain ⟨z,hz,hzSlab,hzGraph⟩ :=
    cobordismFixedBoundary_nativeStrip_planarVisit_off_heightGraph_of_graphSplit
      π u σ (isOpen_cobordismFixedBoundary_innerTransitionRegion C R) hJ hX hDist
      (hCentral σ P' rest A u hZero hEnds)
  refine ⟨?_, ⟨z,hz,hz,hzSlab,hzGraph⟩⟩
  let Q : Set (ℝ × M) := {p | p.2.1.1.im ∈ Icc (Ht/4) (3*Ht/4)}
  have hQ : IsClosed Q := isClosed_Icc.preimage
    (Complex.continuous_im.comp continuous_snd.fst.fst)
  have hSub : closure (cobordismFixedBoundary_innerFreeWindow C R σ) ⊆ Q :=
    closure_minimal (fun _ hp ↦ Ioo_subset_Icc_self hp.2.1.2) hQ
  intro out t ht
  have ht' := hSub ht
  change ((if out then output else input).val t).1.1.im ∈ Icc (Ht/4) (3*Ht/4) at ht'
  cases out
  · simp only [Bool.false_eq_true, ite_false] at ht'
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t] at ht'
    rcases hEnds with ⟨ha,_⟩ | ⟨_,ha⟩ <;> rw [ha] at ht' <;>
      exact False.elim (by linarith [ht'.1, ht'.2])
  · simp only [ite_true] at ht'
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t] at ht'
    rcases hEnds with ⟨_,ha⟩ | ⟨ha,_⟩ <;> rw [ha] at ht' <;>
      exact False.elim (by linarith [ht'.1, ht'.2])

end JainFirst.Pairwise
