module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback
public import JainFirst.Pairwise.CobordismFixedBoundaryFreeRegion
import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-!
# Every cross-block strip visits the actual perturbation region

The initial test window is chosen with a unit margin around the already
proved trace window.  Its graphs, end fibres and admissible Hilbert family
are then retained together.  The midpoint of the two incoming heights
forces an upper-boundary hit in the smaller trace window.  Continuity
moves that hit to an interior point of the actual free region, and the
native regular-point theorem supplies an open patch of regular visits.

No compact carrier of solutions, preselected list of strips, or supplied
visit hypothesis is used.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- Choose the test-window margin before selecting any test graph,
family member, chord or strip.  The trace and its radius do not change. -/
def bufferedWindow : NativeCylindricalTestWindow hR where
  C := W.C + 1
  B := W.B + 1
  Cpos := by linarith [W.Cpos]
  Bpos := by linarith [W.Bpos]
  left p hp := W.left p (by linarith)
  right p hp := W.right p (by linarith)
  band p hp := (W.band p hp).trans (by linarith)

variable (D : Type) [Fintype D]

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

private theorem intermediate_trace_in_buffered_interior
    {p : ℂ × (UnitSphere × UnitSphere)} (hp : p ∈ cylindricalTrace hR)
    (hy : p.1.im ∈ Ioo (0 : ℝ) (8 * R * horizontalTraceRotation.im)) :
    |p.1.re| < (bufferedWindow W).C ∧ |p.1.im| < (bufferedWindow W).B := by
  have hl : -W.C ≤ p.1.re := by
    by_contra! h
    rcases (W.left p h).mp hp with h | h
    · exact hy.1.ne' h.1
    · exact hy.2.ne h.1
  have hr : p.1.re ≤ W.C := by
    by_contra! h
    have he := ((W.right p h).mp hp).1
    have hneg : -4 * R * horizontalTraceRotation.im < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hR)
        horizontalTraceRotation_im_pos
    apply (not_lt_of_ge hy.1.le)
    rw [he]
    exact hneg
  exact ⟨(abs_le.mpr ⟨hl, hr⟩).trans_lt (by simp [bufferedWindow]),
    (W.band p hp).trans_lt (by simp [bufferedWindow])⟩

/-- For the initially buffered window, every original zero-H strip
between the two incoming fibres meets the full permitted free region. -/
theorem crossIncoming_free_visit (profile : ℝ → ℝ)
    (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (rest : Set (D → UnitSphere))
    (A : StripData (form D))
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hEnds :
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) :
    ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈ freeRegion D (bufferedWindow W) := by
  let H : ℝ := 8 * R * horizontalTraceRotation.im
  have hH : 0 < H := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  let w (a : ChordInterval) := (u.map (a, chordFinish)).1.1.im
  have hw : Continuous w := Complex.continuous_im.comp
    ((u.map.continuous.comp (continuous_id.prodMk continuous_const)).fst.fst)
  obtain ⟨ho, hi⟩ :=
    cobordismFixedBoundary_actual_end_faces hR profile P' rest A hZero u
  have hIn : w chordFinish = (input.val chordStart).1.1.im :=
    congrArg (fun x : Target D ↦ x.1.1.im) (hi chordFinish)
  have hOut : w chordStart = (output.val chordStart).1.1.im :=
    congrArg (fun x : Target D ↦ x.1.1.im) (ho chordFinish)
  have hmem : (0 : ℝ) ∈ range w ∧ H ∈ range w := by
    rcases hEnds with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨⟨chordFinish, hIn.trans h₀⟩, ⟨chordStart, hOut.trans h₁⟩⟩
    · exact ⟨⟨chordStart, hOut.trans h₀⟩, ⟨chordFinish, hIn.trans h₁⟩⟩
  have hMid : H / 2 ∈ Ioo (0 : ℝ) H := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha⟩ := (isPreconnected_range hw).Icc_subset hmem.1 hmem.2
    (Ioo_subset_Icc_self hMid)
  have ha₀ : a ≠ chordStart := by
    intro he
    rw [he, hOut] at ha
    rcases hEnds with ⟨_, hh⟩ | ⟨hh, _⟩ <;> rw [hh] at ha <;>
      change _ = H / 2 at ha <;> linarith
  have ha₁ : a ≠ chordFinish := by
    intro he
    rw [he, hIn] at ha
    rcases hEnds with ⟨hh, _⟩ | ⟨_, hh⟩ <;> rw [hh] at ha <;>
      change _ = H / 2 at ha <;> linarith
  have haI : (a : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne a.property.1 (fun h ↦ ha₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne a.property.2 (fun h ↦ ha₁ (Subtype.ext h))⟩
  let O : Set ℂ := {z | |z.re| < (bufferedWindow W).C ∧
    |z.im| < (bufferedWindow W).B}
  have hO : IsOpen O :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hAt : (u.map (a, chordFinish)).1.1 ∈ O :=
    intermediate_trace_in_buffered_interior W (u.atUpper a).1 (by
      change w a ∈ Ioo (0 : ℝ) H
      rw [ha]
      exact hMid)
  let f (t : ℝ) := (u.map (a, chordParameter t)).1.1
  have hf : Continuous f :=
    (u.map.continuous.comp
      (continuous_const.prodMk (continuous_projIcc (h := zero_le_one)))).fst.fst
  have hOne : f 1 ∈ O := by
    change (u.map (a, chordParameter 1)).1.1 ∈ O
    rw [show chordParameter (1 : ℝ) = chordFinish from
      projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    exact hAt
  have hc : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  obtain ⟨t, htRegion, ht⟩ := mem_closure_iff.1 hc _ (hO.preimage hf) hOne
  refine ⟨(finiteStripParameter a, t), ht, ht, ?_⟩
  change (u.map (stripParameter (finiteStripParameter a), chordParameter t)).1.1 ∈ O
  rw [stripParameter_finiteStripParameter a haI]
  exact htRegion

/-- Every cross-block strip has an open patch of regular injective visits
to the entire supported Hilbert dictionary, uniformly over its members. -/
theorem crossIncoming_regular_free_visit (profile : ℝ → ℝ)
    (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (rest : Set (D → UnitSphere))
    (A : StripData (form D))
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hEnds :
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) :
    ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
      ∀ z ∈ G, z ∈ openStrip ∧
        (z.2, stripMap u.map z) ∈ freeRegion D (bufferedWindow W) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) (Model D) (stripMap u.map) z (0, 1) ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  have hH : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hu := cobordismFixedBoundary_crossFibre_nonstationary hR profile P' rest A hZero u (by
    intro h
    have he := congrArg Complex.im h
    rcases hEnds with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rw [hx, hy] at he <;> linarith)
  exact exists_cobordismFixedBoundary_zeroH_regularVisit u
    (cobordismFixedBoundary_fullAmbientInclusion D) hZero hu
    (freeRegion_isOpen D (bufferedWindow W))
    (crossIncoming_free_visit W D profile P' rest A u hZero hEnds)

namespace Family

variable {D} {base : StripData (form D)}

/-- The retained dictionary is genuinely active on regular visits of
every cross-block strip of every parameter, with the same support and
cutoff selected before any of these strips. -/
theorem crossIncoming_regular_cutoff_visit
    (F : Family D (bufferedWindow W) base)
    (hBase : ∀ t x, base.hamiltonian (t, x) = 0)
    (b : HilbertParameters) (profile : ℝ → ℝ)
    (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (rest : Set (D → UnitSphere))
    {input output : HamiltonianChord (F.data b) (cobordismFixedBoundaryLower profile P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip (F.data b) input output)
    (hEnds :
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) :
    ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
      ∀ z ∈ G, z ∈ openStrip ∧
        F.cutoff (z.2, cobordismFixedBoundary_fullAmbientInclusion D (stripMap u.map z)) ≠ 0 ∧
        (z.2, cobordismFixedBoundary_fullAmbientInclusion D (stripMap u.map z)) ∈
          interior (F.support : Set (ℝ × Ambient D)) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) (Model D) (stripMap u.map) z (0, 1) ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  have hZero (t : ℝ) (x : Target D) : (F.data b).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian b]
    exact hBase t x
  obtain ⟨G, hG, hGne, hReg⟩ :=
    crossIncoming_regular_free_visit W D profile P' rest (F.data b) u hZero hEnds
  refine ⟨G, hG, hGne, fun z hz ↦ ?_⟩
  obtain ⟨hzStrip, hzFree, hzVel, hzLoc⟩ := hReg z hz
  have hχ := (F.cutoff_active (z.2, stripMap u.map z)).2 hzFree
  exact ⟨hzStrip, hχ, F.cutoff_support (subset_tsupport _ hχ), hzVel, hzLoc⟩

end Family

section ActualSelection

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (s : Finset E) (a : Dart E → Vec3)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge

/-- A single initial selection of the buffered test configuration and
the actual compatible Hilbert family, with active regular visits for all
its cross-block strips.  The original full-dart references, height,
stage, edge and trace radius remain the supplied ones. -/
theorem exists_actualFamily_with_regular_visits :
    ∃ F : ActualFamily (bufferedWindow W) edge hRef upper hUpper s a,
      ∀ (b : HilbertParameters)
        (P' : Set ((UnitSphere × UnitSphere) × (RD → UnitSphere)))
        (rest : Set (RD → UnitSphere))
        (input output : HamiltonianChord (F.data b)
          (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest))
        (u : Strip (F.data b) input output),
      (((input.val chordStart).1.1.im = 0 ∧
          (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
        ((output.val chordStart).1.1.im = 0 ∧
          (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) →
      ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
        ∀ z ∈ G, z ∈ openStrip ∧
          F.cutoff (z.2, cobordismFixedBoundary_fullAmbientInclusion RD (stripMap u.map z)) ≠ 0 ∧
          (z.2, cobordismFixedBoundary_fullAmbientInclusion RD (stripMap u.map z)) ∈
            interior (F.support : Set (ℝ × Ambient RD)) ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ) (Model RD) (stripMap u.map) z (0, 1) ≠ 0 ∧
          (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  obtain ⟨F⟩ := exists_actualFamily (bufferedWindow W) edge hRef upper hUpper s a
  refine ⟨F, fun b P' rest input output u hEnds ↦ ?_⟩
  exact Family.crossIncoming_regular_cutoff_visit W F
    (fun _ _ ↦ rfl) b (bufferedWindow W).incomingProfile P' rest u hEnds

end ActualSelection

end JainFirst.Pairwise.NativeCylindricalAdmissible
