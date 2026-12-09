module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFixedTime

/-! A spatial visit with uniformly positive clearance from the entire lower graph.
The time of the visit may depend on the strip. -/

public noncomputable section

open Set Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift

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

/-- The upper boundary crosses a fixed vertical segment. Therefore the
interior visits a fixed open rectangle (with half the available horizontal
and vertical clearance), arbitrarily close to the upper boundary time. -/
theorem cobordismFixedBoundary_crossIncoming_graphCollarVisit
    {R : ℝ} (hR : 0 < R)
    (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM M} (A : StripData form)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    {C B H₀ : ℝ} (hBH : B < H₀)
    (hInput : (input.val chordStart).1.1.re < -C-1)
    (hOutput : (output.val chordStart).1.1.re < -C-1)
    (hLeft : ∀ p : ℂ × Pair, p ∈ cylindricalTrace hR → p.1.re < -C →
      p.1.im = 0 ∨ p.1.im = 8 * R * horizontalTraceRotation.im)
    (hBand : ∀ p : ℂ × Pair, p ∈ cylindricalTrace hR → |p.1.im| ≤ B)
    (hFlat : ∀ x ≥ -C-1, σ x = -H₀)
    {a : ℝ} (ha : a < 1) :
    ∃ z ∈ openStrip, a < z.2 ∧
      |(stripMap u.map z).1.1.re + C| < 1/2 ∧
      |(stripMap u.map z).1.1.im| < (B+H₀)/2 ∧
      ∀ x : ℝ, min (1/2 : ℝ) ((H₀-B)/2) <
        max |(stripMap u.map z).1.1.re - x| |(stripMap u.map z).1.1.im - σ x| := by
  let V (s : ChordInterval) := (u.map (s,chordFinish)).1.1.re
  have hV : Continuous V :=
    Complex.continuous_re.comp ((u.map.continuous.comp (continuous_id.prodMk continuous_const)).fst.fst)
  let Y := 8 * R * horizontalTraceRotation.im
  have hY : 0 < Y := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  obtain ⟨so,hso⟩ := cobordismFixedBoundary_crossIncoming_heightRange_atTime hR σ P' rest
    A u hZero hEnds (t := 1) (y := Y/2) ⟨by linarith, by linarith⟩
  have ht1 : chordParameter 1 = chordFinish := by
    simp [chordParameter, chordFinish]
  have hso' : (u.map (stripParameter so, chordFinish)).1.1.im = Y/2 := by
    simpa only [stripMap, ht1] using hso
  have hRight : -C ≤ V (stripParameter so) := by
    by_contra! h
    rcases hLeft _ (u.atUpper (stripParameter so)).1 h with h | h <;> rw [hso'] at h <;>
      linarith [show (0 : ℝ) < Y from hY]
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hOut : V chordStart < -C := by
    simpa only [V, ho] using (show (output.val chordStart).1.1.re < -C by linarith)
  have hIn : V chordFinish < -C := by
    simpa only [V, hi] using (show (input.val chordStart).1.1.re < -C by linarith)
  obtain ⟨p,hp⟩ := (isPreconnected_range hV).Icc_subset
    (mem_range_self chordStart) (mem_range_self (stripParameter so)) ⟨hOut.le,hRight⟩
  have hp0 : p ≠ chordStart := by
    intro he
    rw [he] at hp
    linarith
  have hp1 : p ≠ chordFinish := by
    intro he
    rw [he] at hp
    linarith
  have hpI : (p : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne p.property.1 (fun h ↦ hp0 (Subtype.ext h.symm)),
     lt_of_le_of_ne p.property.2 (fun h ↦ hp1 (Subtype.ext h))⟩
  let s := finiteStripParameter p
  have hs : stripParameter s = p := stripParameter_finiteStripParameter p hpI
  let v (t : ℝ) := (stripMap u.map (s,t)).1.1
  have hv : Continuous v := by
    change Continuous (fun t : ℝ => (u.map (stripParameter s, chordParameter t)).1.1)
    have hPair : Continuous (fun t : ℝ => (stripParameter s, chordParameter t)) :=
      continuous_const.prodMk (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one))
    exact (u.map.continuous.comp hPair).fst.fst
  have hv1 : v 1 = (u.map (p,chordFinish)).1.1 := by
    simp only [v, stripMap, hs, ht1]
  have hRe : |(v 1).re+C| < (1:ℝ)/2 := by
    rw [hv1]
    change |V p + C| < _
    rw [hp, neg_add_cancel, abs_zero]
    norm_num
  have hIm : |(v 1).im| < (B+H₀)/2 := by
    rw [hv1]
    linarith [hBand _ (u.atUpper p).1]
  let U : Set ℝ := ((fun t ↦ |(v t).re+C|) ⁻¹' Iio (1/2)) ∩
    ((fun t ↦ |(v t).im|) ⁻¹' Iio ((B+H₀)/2))
  have hU : IsOpen U := (isOpen_Iio.preimage ((Complex.continuous_re.comp hv).add continuous_const).abs).inter
    (isOpen_Iio.preimage (Complex.continuous_im.comp hv).abs)
  have ha' : max a 0 < 1 := max_lt ha zero_lt_one
  have hcl : (1 : ℝ) ∈ closure (Ioo (max a 0) 1) := by
    rw [closure_Ioo (ne_of_lt ha')]
    exact ⟨ha'.le,le_rfl⟩
  obtain ⟨t,htU,ht⟩ := mem_closure_iff.1 hcl U hU ⟨hRe,hIm⟩
  refine ⟨(s,t),⟨lt_of_le_of_lt (le_max_right _ _) ht.1,ht.2⟩,
    lt_of_le_of_lt (le_max_left _ _) ht.1,htU.1,htU.2,?_⟩
  have hr' := abs_lt.mp (show |(v t).re + C| < 1/2 from htU.1)
  have hi' := abs_lt.mp (show |(v t).im| < (B+H₀)/2 from htU.2)
  change ∀ x : ℝ, min (1/2 : ℝ) ((H₀-B)/2) < max |(v t).re-x| |(v t).im-σ x|
  intro x
  by_cases hx : -C-1 ≤ x
  · rw [hFlat x hx]
    apply lt_of_le_of_lt (min_le_right _ _)
    apply lt_of_lt_of_le _ (le_max_right _ _)
    exact lt_of_lt_of_le (by linarith [hi'.1]) (le_abs_self _)
  · apply lt_of_le_of_lt (min_le_left _ _)
    apply lt_of_lt_of_le _ (le_max_left _ _)
    exact lt_of_lt_of_le (by linarith [lt_of_not_ge hx, hr'.1]) (le_abs_self _)

end JainFirst.Pairwise
