module

public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Pairwise.NativeCylindricalTraceEnds
public import JainFirst.Floer.StripParameterInverse

/-!
# Genuine cross-incoming strips meet the central planar slab

A continuous upper boundary joining the distinct true incoming levels
must attain an intermediate height. The actual cylindrical end formulas
force that height into a bounded horizontal region, and continuity then
gives an interior strip point there. No statement about a chosen
perturbation family, lower guard, or genericity is assumed here.
-/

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

/-- A bounded real slab between the two literal incoming heights. The extra
unit of real margin lets an upper boundary hit lift to an interior hit. -/
def cobordismFixedBoundary_transitionRegion (C R : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (-(C + 1)) (C + 1) ∧ z.im ∈ Ioo 0 (8 * R * horizontalTraceRotation.im)}

theorem isOpen_cobordismFixedBoundary_transitionRegion (C R : ℝ) :
    IsOpen (cobordismFixedBoundary_transitionRegion C R) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- At every intermediate incoming height, the literal full cylindrical
trace lies in a fixed bounded real interval. -/
theorem exists_cobordismFixedBoundary_transitionRegion_of_trace
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ p : ℂ × Pair, p ∈ cylindricalTrace hR →
      p.1.im ∈ Ioo 0 (8 * R * horizontalTraceRotation.im) →
      p.1 ∈ cobordismFixedBoundary_transitionRegion C R := by
  obtain ⟨C, hC, hLeft, hRight⟩ := cylindricalTrace_cylindrical_ends hR (by linarith)
  refine ⟨C, hC, fun p hp hy ↦ ⟨?_, hy⟩⟩
  have hL : -C ≤ p.1.re := by
    by_contra! h
    rcases (hLeft p h).mp hp with ⟨h₀, _⟩ | ⟨h₁, _⟩
    · exact hy.1.ne' h₀
    · exact hy.2.ne h₁
  have hR' : p.1.re ≤ C := by
    by_contra! h
    have H := ((hRight p h).mp hp).1
    have hNeg : -4 * R * horizontalTraceRotation.im < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hR) horizontalTraceRotation_im_pos
    exact (not_lt_of_ge hy.1.le) (H ▸ hNeg)
  exact ⟨by linarith, by linarith⟩

/-- An original zero-H strip between the two different incoming planar
heights meets the open central slab in the actual strip interior. The
slab is chosen from the trace, before the graph and the strip. -/
theorem exists_cobordismFixedBoundary_crossIncoming_transitionRegion
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)}
      (A : StripData form)
      {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
      (_hZero : ∀ t x, A.hamiltonian (t, x) = 0),
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      ∃ z ∈ openStrip, (stripMap u.map z).1.1 ∈ cobordismFixedBoundary_transitionRegion C R := by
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
  have hAt : (u.map (a, chordFinish)).1.1 ∈ cobordismFixedBoundary_transitionRegion C R :=
    hCentral (u.map (a, chordFinish)).1 (u.atUpper a).1 (by
      change w a ∈ Ioo (0 : ℝ) H
      rw [ha]
      exact hMid)
  let f (t : ℝ) := (u.map (a, chordParameter t)).1.1
  have hf : Continuous f :=
    (u.map.continuous.comp (continuous_const.prodMk (continuous_projIcc (h := zero_le_one)))).fst.fst
  have hOne : f 1 ∈ cobordismFixedBoundary_transitionRegion C R := by
    change (u.map (a, chordParameter 1)).1.1 ∈ _
    rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem
      (show (0 : ℝ) ≤ 1 from zero_le_one) (right_mem_Icc.2 zero_le_one)]
    exact hAt
  have hc : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  obtain ⟨t, htRegion, ht⟩ := mem_closure_iff.1 hc _
    ((isOpen_cobordismFixedBoundary_transitionRegion C R).preimage hf) hOne
  refine ⟨(finiteStripParameter a, t), ht, ?_⟩
  change (u.map (stripParameter (finiteStripParameter a), chordParameter t)).1.1 ∈ _
  rw [stripParameter_finiteStripParameter a haI]
  exact htRegion

end JainFirst.Pairwise
