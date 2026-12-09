module

public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import Mathlib.Topology.Order.IntermediateValue
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.PolygonFilling
import all JainFirst.DiscBoundaryExpansionBoundary

/-!
# Cutting the original disc boundary at the ends

The two edges of each oriented end lift to the angular coordinates of their original
sides. The lifts read the two trimmed arcs in opposite radial orders. Disjointness
of the end charts then makes room for a closed side arc between consecutive caps.
-/

@[expose] public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

abbrev phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem phase_add_turn (θ : ℝ) : phase (θ + 2 * Real.pi) = phase θ :=
  congrArg Subtype.val (Circle.exp_add_two_pi θ)

private theorem phase_sub_turn (θ : ℝ) : phase (θ - 2 * Real.pi) = phase θ := by
  have h := phase_add_turn (θ - 2 * Real.pi)
  rwa [sub_add_cancel, eq_comm] at h

private theorem phase_injOn {a b : ℝ} (hlen : b - a < 2 * Real.pi) :
    InjOn phase (Icc a b) :=
  fun _ hx _ hy he ↦ Circle.exp_injOn_Icc hlen hx hy (Subtype.ext he)

private theorem exists_angularLift {a b : ℝ} (hlen : b - a < 2 * Real.pi)
    (f : C(ChordInterval, ℂ)) (hf : ∀ r, f r ∈ phase '' Icc a b) :
    ∃ ℓ : C(ChordInterval, ℝ), (∀ r, ℓ r ∈ Icc a b) ∧ ∀ r, phase (ℓ r) = f r := by
  let g : C(Icc a b, ℂ) :=
    ⟨fun x ↦ phase x, (by fun_prop : Continuous (fun x : Icc a b ↦ phase x))⟩
  have hg : Injective g := fun x y h ↦ Subtype.ext (phase_injOn hlen x.property y.property h)
  let H := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  have hfg (r : ChordInterval) : f r ∈ range g := by
    obtain ⟨t, ht, he⟩ := hf r
    exact ⟨⟨t, ht⟩, he⟩
  let k : C(ChordInterval, range g) := ⟨fun r ↦ ⟨f r, hfg r⟩, f.continuous.subtype_mk _⟩
  let ℓ : C(ChordInterval, ℝ) :=
    ⟨fun r ↦ (H.symm (k r) : ℝ), continuous_subtype_val.comp (H.symm.continuous.comp k.continuous)⟩
  refine ⟨ℓ, fun r ↦ (H.symm (k r)).property, fun r ↦ ?_⟩
  exact congrArg Subtype.val (H.apply_symm_apply (k r))

variable {n : ℕ} {d : PolygonDomain n}

private theorem previous_ne_self (hn : 0 < n) (i : Fin (n + 1)) :
    (finRotate (n + 1)).symm i ≠ i := by
  intro he
  have hh : finRotate (n + 1) i = i := by
    rw [← he, Equiv.apply_symm_apply]
    exact he.symm
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last] at hh
    have h := congrArg Fin.val hh
    simp only [Fin.val_zero, Fin.val_last] at h
    omega
  · have hl := (lt_finRotate_iff_ne_last i).2 hi
    exact (ne_of_lt hl) hh.symm

private theorem previous_zero : (finRotate (n + 1)).symm 0 = Fin.last n :=
  (finRotate (n + 1)).symm_apply_eq.2 (finRotate_last (n := n)).symm

private theorem previous_mk {i : Fin (n + 1)} (hi : i.val ≠ 0) :
    (finRotate (n + 1)).symm i = ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  apply Fin.ext
  exact coe_finRotate_symm_of_ne_zero (fun he ↦ hi (congrArg Fin.val he))

private theorem sideLower_eq (i : Fin (n + 1)) :
    DiscBoundaryExpansion.sideLowerAngle d i =
      d.angle ((finRotate (n + 1)).symm i) - if i = 0 then 2 * Real.pi else 0 := by
  by_cases hi : i = 0
  · subst i
    rw [previous_zero]
    rfl
  · have hi' : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp only [DiscBoundaryExpansion.sideLowerAngle, hi, hi', ↓reduceIte, sub_zero, previous_mk hi']
    rfl

private theorem side_angle_bounds (hn : 0 < n) (i : Fin (n + 1)) :
    DiscBoundaryExpansion.sideLowerAngle d i < d.angle i ∧
      d.angle i - DiscBoundaryExpansion.sideLowerAngle d i < 2 * Real.pi := by
  rw [sideLower_eq]
  by_cases hi : i = 0
  · subst i
    rw [previous_zero, ite_eq_left rfl]
    have hlt : (0 : Fin (n + 1)) < Fin.last n := hn
    have h := d.ordered hlt
    constructor <;> linarith [d.angle_nonneg 0, d.angle_lt (Fin.last n)]
  · rw [ite_eq_right hi, sub_zero]
    have hlt := (finRotate_symm_lt_iff_ne_zero i).2 hi
    exact ⟨d.ordered hlt, by linarith [d.angle_nonneg ((finRotate (n + 1)).symm i), d.angle_lt i]⟩

/-- One closed oriented boundary edge of the original compactified end. -/
def originalCollarEdge {i : Fin (n + 1)} (e : StripLikeEnd d i) (t : ChordInterval) :
    C(ChordInterval, ℂ) :=
  (ContinuousMap.subtypeVal closedDisc).comp
    ((originalEndCollar e).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t)))

@[simp] theorem originalCollarEdge_apply {i : Fin (n + 1)} (e : StripLikeEnd d i)
    (t r : ChordInterval) : originalCollarEdge e t r = (originalEndCollar e (r, t) : ℂ) := rfl

private theorem originalCollar_point_injective {i : Fin (n + 1)} (e : StripLikeEnd d i)
    {r r' t t' : ChordInterval} (hr : r ≠ 0) (hr' : r' ≠ 0)
    (he : (originalEndCollar e (r, t) : ℂ) = (originalEndCollar e (r', t') : ℂ)) :
    r = r' ∧ t = t' := by
  have hp := e.inj (collarStripPoint_mem i (r,t)) (collarStripPoint_mem i (r',t'))
    ((originalEndCollar_eq_chart e hr).symm.trans (he.trans (originalEndCollar_eq_chart e hr')))
  have hlog : Real.log (r : ℝ) = Real.log (r' : ℝ) := by
    have h := congrArg Prod.fst hp
    by_cases hi : i = 0 <;> simpa [collarStripPoint, hi] using h
  have htime : (t : ℝ) = (t' : ℝ) := by
    have h := congrArg Prod.snd hp
    by_cases hi : i = 0 <;> simpa [collarStripPoint, hi] using h
  have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h ↦ hr (Subtype.ext h.symm))
  have hpos' : 0 < (r' : ℝ) := lt_of_le_of_ne r'.property.1 (fun h ↦ hr' (Subtype.ext h.symm))
  exact ⟨Subtype.ext ((Real.exp_log hpos).symm.trans ((congrArg Real.exp hlog).trans (Real.exp_log hpos'))),
    Subtype.ext htime⟩

private theorem originalCollarEdge_injective {i : Fin (n + 1)} (e : StripLikeEnd d i)
    (t : ChordInterval) : Injective (originalCollarEdge e t) := by
  intro r s he
  rw [originalCollarEdge_apply, originalCollarEdge_apply] at he
  by_cases hr : r = 0
  · by_contra hn
    have hs : s ≠ 0 := fun h ↦ hn (hr.trans h.symm)
    rw [hr, originalEndCollar_zero, originalEndCollar_eq_chart e hs] at he
    exact (e.mapsTo_surface (collarStripPoint_mem i (s,t))).2 ⟨i, he⟩
  · by_cases hs : s = 0
    · rw [hs, originalEndCollar_zero, originalEndCollar_eq_chart e hr] at he
      exact ((e.mapsTo_surface (collarStripPoint_mem i (r,t))).2 ⟨i, he.symm⟩).elim
    · exact (originalCollar_point_injective e hr hs he).1

private theorem exists_originalSideLift {i : Fin (n + 1)} (hn : 0 < n)
    {k : ℝ} (hk : k ∈ Icc (DiscBoundaryExpansion.sideLowerAngle d i) (d.angle i))
    (f : C(ChordInterval, ℂ)) (h0 : f 0 = phase k)
    (hopen : ∀ r ≠ 0, f r ∈ d.side i) :
    ∃ ℓ : C(ChordInterval, ℝ), ℓ 0 = k ∧
      (∀ r ≠ 0, ℓ r ∈ Ioo (DiscBoundaryExpansion.sideLowerAngle d i) (d.angle i)) ∧
      ∀ r, phase (ℓ r) = f r := by
  have hf (r : ChordInterval) :
      f r ∈ phase '' Icc (DiscBoundaryExpansion.sideLowerAngle d i) (d.angle i) := by
    by_cases h : r = 0
    · exact ⟨k, hk, h.symm ▸ h0.symm⟩
    · exact image_mono Ioo_subset_Icc_self (hopen r h)
  let b := side_angle_bounds (d := d) hn i
  obtain ⟨ℓ, hm, he⟩ := exists_angularLift b.2 f hf
  refine ⟨ℓ, phase_injOn b.2 (hm 0) hk ((he 0).trans h0), fun r hr ↦ ?_, he⟩
  obtain ⟨θ, hθ, hE⟩ := hopen r hr
  have h := phase_injOn b.2 (hm r) (Ioo_subset_Icc_self hθ) ((he r).trans hE.symm)
  exact h.symm ▸ hθ

private theorem originalCollarEdge_mem_side {i j : Fin (n + 1)} (e : StripLikeEnd d j)
    (t : ChordInterval) (h : ∀ s : ℝ, 0 ≤ s → e.positivePoint s t ∈ d.side i)
    {r : ChordInterval} (hr : r ≠ 0) : originalCollarEdge e t r ∈ d.side i := by
  rw [originalCollarEdge_apply, originalEndCollar_of_ne e hr]
  exact h _ (neg_nonneg.mpr (Real.log_nonpos r.property.1 r.property.2))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "next" => finRotate (n + 1)
set_option quotPrecheck false in
local notation "prev" => (finRotate (n + 1)).symm
local notation "lower" => DiscBoundaryExpansion.sideLowerAngle d

/-- Angular coordinates of the two end edges incident to each original side. Both
angles are lifted within the original side interval. Radius zero is the puncture. -/
structure CappedBoundaryAngles (D : PolygonData d form) (cut : ChordInterval) where
  before : Fin (n + 1) → C(ChordInterval, ℝ)
  after : Fin (n + 1) → C(ChordInterval, ℝ)
  before_zero : ∀ i, before i 0 = d.angle i
  after_zero : ∀ i, after i 0 = lower i
  before_side : ∀ i r, r ≠ 0 → before i r ∈ Ioo (lower i) (d.angle i)
  after_side : ∀ i r, r ≠ 0 → after i r ∈ Ioo (lower i) (d.angle i)
  before_readback : ∀ i r, phase (before i r) = originalCollarEdge (D.endChart i) 0 r
  after_readback : ∀ i r, phase (after i r) = originalCollarEdge (D.endChart (prev i)) 1 r
  before_antitone : ∀ i, StrictAnti (before i)
  after_monotone : ∀ i, StrictMono (after i)
  gap : ∀ i, after i cut < before i cut
  cut_pos : 0 < cut

/-- The boundary edges of separated oriented collars determine an ordered angular cut
on each side, for every positive finite cutting radius. -/
theorem exists_cappedBoundaryAngles (D : PolygonData d form) (hn : 0 < n) (cut : ChordInterval)
    (hcut : 0 < cut)
    (hBefore : ∀ i (s : ℝ), 0 ≤ s → (D.endChart i).positivePoint s 0 ∈ d.side i)
    (hAfter : ∀ i (s : ℝ), 0 ≤ s → (D.endChart i).positivePoint s 1 ∈ d.side (next i)) :
    Nonempty (CappedBoundaryAngles D cut) := by
  classical
  have hleft (i : Fin (n + 1)) := exists_originalSideLift (d := d) (i := i) hn
    (right_mem_Icc.mpr (side_angle_bounds (d := d) hn i).1.le)
    (originalCollarEdge (D.endChart i) 0) (originalEndCollar_zero _ _)
    (fun r hr ↦ originalCollarEdge_mem_side (D.endChart i) 0 (hBefore i) hr)
  have hright (i : Fin (n + 1)) := exists_originalSideLift (d := d) (i := i) hn
    (left_mem_Icc.mpr (side_angle_bounds (d := d) hn i).1.le)
    (originalCollarEdge (D.endChart (prev i)) 1) (by
      rw [originalCollarEdge_apply, originalEndCollar_zero, sideLower_eq]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, phase_sub_turn]
        rfl
      · rw [ite_eq_right hi, sub_zero]
        rfl)
    (fun r hr ↦ originalCollarEdge_mem_side (D.endChart (prev i)) 1
      (fun s hs ↦ by simpa only [Equiv.apply_symm_apply] using hAfter (prev i) s hs) hr)
  choose before hb0 hbmem hb using hleft
  choose after ha0 hamem ha using hright
  have hOneNe : (1 : ChordInterval) ≠ 0 := by
    intro he
    have h := congrArg Subtype.val he
    norm_num at h
  have hBA (i : Fin (n + 1)) : StrictAnti (before i) := by
    apply (before i).continuous.strictAnti_of_inj_boundedOrder
    · change before i 1 ≤ before i 0
      rw [hb0]
      exact (hbmem i 1 hOneNe).2.le
    · intro r r' he
      apply originalCollarEdge_injective (D.endChart i) 0
      rw [← hb i r, ← hb i r', he]
  have hAM (i : Fin (n + 1)) : StrictMono (after i) := by
    apply (after i).continuous.strictMono_of_inj_boundedOrder
    · change after i 0 ≤ after i 1
      rw [ha0]
      exact (hamem i 1 hOneNe).1.le
    · intro r r' he
      apply originalCollarEdge_injective (D.endChart (prev i)) 1
      rw [← ha i r, ← ha i r', he]
  refine ⟨⟨before, after, hb0, ha0, hbmem, hamem, hb, ha, hBA, hAM, fun i ↦ ?_, hcut⟩⟩
  by_contra! h
  have hUpper : after i cut < before i 0 := by
    rw [hb0]
    exact (hamem i cut (ne_of_gt hcut)).2
  obtain ⟨r, _, he⟩ := intermediate_value_Icc' hcut.le (before i).continuous.continuousOn
    (show after i cut ∈ Icc (before i cut) (before i 0) from ⟨h, hUpper.le⟩)
  have hr : r ≠ 0 := fun h0 ↦ hUpper.ne (he.symm.trans (congrArg (before i) h0))
  have hEq : (originalEndCollar (D.endChart i) (r, 0) : ℂ) =
      (originalEndCollar (D.endChart (prev i)) (cut, 1) : ℂ) := by
    change originalCollarEdge (D.endChart i) 0 r = originalCollarEdge (D.endChart (prev i)) 1 cut
    rw [← hb i r, ← ha i cut, he]
  rw [originalEndCollar_eq_chart _ hr, originalEndCollar_eq_chart _ (ne_of_gt hcut)] at hEq
  exact (disjoint_left.1 (D.separatedEnds (previous_ne_self hn i).symm))
    ⟨_, collarStripPoint_mem i (r, 0), rfl⟩
    ⟨_, collarStripPoint_mem (prev i) (cut, 1), hEq.symm⟩

namespace CappedBoundaryAngles

variable {D : PolygonData d form} {cut : ChordInterval} (C : CappedBoundaryAngles D cut)

/-- The initial angle of an oriented cap, read on the preceding labelled side. -/
def beginAngle (i : Fin (n + 1)) : ℝ := C.before i cut

/-- Read the outgoing collar edge in the angular coordinate of its own cap. -/
def outgoingAngle (i : Fin (n + 1)) (r : ChordInterval) : ℝ :=
  C.after (next i) r + if next i = 0 then 2 * Real.pi else 0

/-- The final angle of the cap is read one turn forward at the wrap. -/
def endAngle (i : Fin (n + 1)) : ℝ := C.outgoingAngle i cut

@[simp] theorem outgoingAngle_zero (i : Fin (n + 1)) : C.outgoingAngle i 0 = d.angle i := by
  rw [outgoingAngle, C.after_zero, sideLower_eq, Equiv.symm_apply_apply, sub_add_cancel]

theorem outgoingAngle_monotone (i : Fin (n + 1)) : StrictMono (C.outgoingAngle i) := by
  intro r s h
  unfold outgoingAngle
  linarith [C.after_monotone (next i) h]

theorem outgoingAngle_continuous (i : Fin (n + 1)) : Continuous (C.outgoingAngle i) :=
  (C.after (next i)).continuous.add continuous_const

theorem outgoingAngle_readback (i : Fin (n + 1)) (r : ChordInterval) :
    phase (C.outgoingAngle i r) = originalCollarEdge (D.endChart i) 1 r := by
  have h := (C.after_readback (next i) r).trans
    (congrArg (fun k : Fin (n + 1) ↦ originalCollarEdge (D.endChart k) 1 r)
      ((finRotate (n + 1)).symm_apply_apply i))
  by_cases hx : next i = 0
  · rw [outgoingAngle, ite_eq_left hx, phase_add_turn, h]
  · rw [outgoingAngle, ite_eq_right hx, add_zero, h]

theorem beginAngle_lt_mark (i : Fin (n + 1)) : C.beginAngle i < d.angle i :=
  (C.before_side i cut (ne_of_gt C.cut_pos)).2

theorem mark_lt_endAngle (i : Fin (n + 1)) : d.angle i < C.endAngle i := by
  rw [← C.outgoingAngle_zero i]
  exact C.outgoingAngle_monotone i C.cut_pos

/-- The previous end reads exactly the lower angular lift of this side. -/
theorem sideInitialAngle_eq (i : Fin (n + 1)) :
    (if i.val = 0 then C.endAngle (Fin.last n) - 2 * Real.pi
      else C.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = C.after i cut := by
  by_cases hi : i = 0
  · subst i
    change (C.after (next (Fin.last n)) cut +
      (if next (Fin.last n) = 0 then 2 * Real.pi else 0)) - 2 * Real.pi = C.after 0 cut
    rw [finRotate_last, ite_eq_left rfl, add_sub_cancel_right]
  · have hi' : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    rw [ite_eq_right hi', ← previous_mk hi', endAngle, outgoingAngle, Equiv.apply_symm_apply,
      ite_eq_right hi, add_zero]

/-- Closed side arc of an actually cut domain. -/
def sideArc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (C.after i cut) (C.beginAngle i))

/-- Closed cap arc of an actually cut domain. -/
def capArc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (C.beginAngle i) (C.endAngle i))

private theorem arcAngle_mem {a b : ℝ} (h : a ≤ b) (t : ChordInterval) :
    a + (b - a) * (t : ℝ) ∈ Icc a b :=
  ⟨by linarith [mul_nonneg (sub_nonneg.mpr h) t.property.1],
    by linarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr h)]⟩

private theorem mem_side_of_between (i : Fin (n + 1)) {r : ChordInterval} (hr : 0 < r)
    {θ : ℝ} (hθ : θ ∈ Icc (C.after i r) (C.before i r)) : phase θ ∈ d.side i :=
  ⟨θ, ⟨(C.after_side i r (ne_of_gt hr)).1.trans_le hθ.1,
    hθ.2.trans_lt (C.before_side i r (ne_of_gt hr)).2⟩, rfl⟩

theorem sideArc_mem_side (i : Fin (n + 1)) (t : ChordInterval) :
    (C.sideArc i t : ℂ) ∈ d.side i := by
  let θ := C.after i cut + (C.beginAngle i - C.after i cut) * (t : ℝ)
  have hθ : θ ∈ Icc (C.after i cut) (C.beginAngle i) := arcAngle_mem (C.gap i).le t
  exact C.mem_side_of_between i C.cut_pos hθ

theorem sideArc_start (i : Fin (n + 1)) :
    C.sideArc i 0 = originalEndCollar (D.endChart (prev i)) (cut, 1) := by
  apply Subtype.ext
  change phase (C.after i cut + (C.beginAngle i - C.after i cut) * 0) = _
  rw [mul_zero, add_zero, C.after_readback]
  rfl

theorem sideArc_finish (i : Fin (n + 1)) :
    C.sideArc i 1 = originalEndCollar (D.endChart i) (cut, 0) := by
  apply Subtype.ext
  change phase (C.after i cut + (C.beginAngle i - C.after i cut) * 1) = _
  rw [mul_one, add_sub_cancel, beginAngle, C.before_readback]
  rfl

private theorem phase_ne_deep_of_between (hn : 0 < n) (i j : Fin (n + 1))
    {r0 : ChordInterval} (hr0 : 0 < r0) {θ : ℝ} (hθ : θ ∈ Icc (C.after i r0) (C.before i r0))
    {r : ChordInterval} (hr : r ≤ r0) (hrlt : (r : ℝ) < 1)
    (hstrict : r = r0 → θ ∈ Ioo (C.after i r0) (C.before i r0)) (q : ChordInterval) :
    phase θ ≠ (originalEndCollar (D.endChart j) (r, q) : ℂ) := by
  intro he
  have hm := C.mem_side_of_between i hr0 hθ
  by_cases hrz : r = 0
  · rw [hrz, originalEndCollar_zero] at he
    exact (d.side_subset_surface i hm).2 ⟨j, he.symm⟩
  have hCircle : (originalEndCollar (D.endChart j) (r, q) : ℂ) ∈ discBoundary := by
    rw [← he]
    exact (Circle.exp θ).property
  have hθ' : θ ∈ Icc (lower i) (d.angle i) :=
    ⟨(C.after_side i r0 (ne_of_gt hr0)).1.le.trans hθ.1,
      hθ.2.trans (C.before_side i r0 (ne_of_gt hr0)).2.le⟩
  rcases collarBoundary_time_end (D.endChart j) (q := (r, q)) hrz hrlt hCircle with hq | hq
  · change q = 0 at hq
    subst q
    have h := C.before_side j r hrz
    have he' : phase θ = phase (C.before j r) := he.trans (C.before_readback j r).symm
    have hm' : phase θ ∈ d.side j := ⟨_, h, he'.symm⟩
    by_cases hij : i = j
    · subst j
      have hEq := phase_injOn (side_angle_bounds (d := d) hn i).2 hθ' (Ioo_subset_Icc_self h) he'
      have hlt : θ < C.before i r := by
        rcases lt_or_eq_of_le hr with hr' | hr'
        · exact hθ.2.trans_lt (C.before_antitone i hr')
        · rw [hr']
          exact (hstrict hr').2
      exact hlt.ne hEq
    · exact (disjoint_left.1 (DiscBoundaryExpansion.originalSides_separated d hij)) hm hm'
  · change q = 1 at hq
    subst q
    have h := C.after_side (next j) r hrz
    have hR : phase (C.after (next j) r) = originalCollarEdge (D.endChart j) 1 r := by
      exact (C.after_readback (next j) r).trans
        (congrArg (fun k : Fin (n + 1) ↦ originalCollarEdge (D.endChart k) 1 r)
          ((finRotate (n + 1)).symm_apply_apply j))
    have he' : phase θ = phase (C.after (next j) r) := he.trans hR.symm
    have hm' : phase θ ∈ d.side (next j) := ⟨_, h, he'.symm⟩
    by_cases hij : i = next j
    · rw [← hij] at h he'
      have hEq := phase_injOn (side_angle_bounds (d := d) hn i).2 hθ' (Ioo_subset_Icc_self h) he'
      have hlt : C.after i r < θ := by
        rcases lt_or_eq_of_le hr with hr' | hr'
        · exact (C.after_monotone i hr').trans_le hθ.1
        · rw [hr']
          exact (hstrict hr').1
      exact hlt.ne hEq.symm
    · exact (disjoint_left.1 (DiscBoundaryExpansion.originalSides_separated d hij)) hm hm'

/-- A closed side arc does not meet the portion strictly inside any cap. -/
theorem sideArc_ne_deep (hn : 0 < n) (i j : Fin (n + 1)) (t : ChordInterval)
    {r : ChordInterval} (hr : r < cut) (q : ChordInterval) :
    (C.sideArc i t : ℂ) ≠ (originalEndCollar (D.endChart j) (r, q) : ℂ) :=
  C.phase_ne_deep_of_between hn i j C.cut_pos (arcAngle_mem (C.gap i).le t) hr.le
    ((show (r : ℝ) < (cut : ℝ) from hr).trans_le cut.property.2) (fun h ↦ (hr.ne h).elim) q

/-- Every interior side point avoids the cap including the seam. -/
theorem sideArc_ne_cap_interior (hn : 0 < n) (hcut : (cut : ℝ) < 1)
    (i j : Fin (n + 1)) (t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1)
    {r : ChordInterval} (hr : r ≤ cut) (q : ChordInterval) :
    (C.sideArc i t : ℂ) ≠ (originalEndCollar (D.endChart j) (r,q) : ℂ) := by
  apply C.phase_ne_deep_of_between hn i j C.cut_pos (arcAngle_mem (C.gap i).le t) hr
    ((show (r : ℝ) ≤ (cut : ℝ) from hr).trans_lt hcut)
  intro _
  have hg : C.after i cut < C.before i cut := C.gap i
  refine ⟨?_, ?_⟩
  · linarith [mul_pos (sub_pos.mpr hg) ht.1]
  · linarith [mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hg)]

/-- The same angular side parametrization, defined for all real parameters. -/
def sideCurve (i : Fin (n + 1)) (t : ℝ) : ℂ :=
  phase (C.after i cut + (C.beginAngle i - C.after i cut) * t)

theorem contDiff_sideCurve (i : Fin (n + 1)) : ContDiff ℝ ∞ (C.sideCurve i) := by
  exact contDiff_phase.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem sideCurve_eq_sideArc (i : Fin (n + 1)) (t : ChordInterval) :
    C.sideCurve i t = (C.sideArc i t : ℂ) := by rfl

/-- A side curve extends smoothly across both seam points into the same old side.
The longer arc avoids the caps at any prescribed strictly smaller radius. -/
theorem exists_sideCurve_extension (hn : 0 < n) (i : Fin (n + 1))
    {r0 : ChordInterval} (hr0 : 0 < r0) (hCut : r0 < cut) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ∀ t ∈ U, C.sideCurve i t ∈ d.side i ∧
      ∀ j (r q : ChordInterval), r < r0 →
        C.sideCurve i t ≠ (originalEndCollar (D.endChart j) (r, q) : ℂ) := by
  let θ (t : ℝ) := C.after i cut + (C.beginAngle i - C.after i cut) * t
  let U := θ ⁻¹' Ioo (C.after i r0) (C.before i r0)
  have hθ : Continuous θ := by unfold θ; fun_prop
  refine ⟨U, isOpen_Ioo.preimage hθ, ?_, ?_⟩
  · intro t ht
    have he := arcAngle_mem (C.gap i).le (⟨t, ht⟩ : ChordInterval)
    exact ⟨(C.after_monotone i hCut).trans_le he.1, he.2.trans_lt (C.before_antitone i hCut)⟩
  · intro t ht
    have h : θ t ∈ Icc (C.after i r0) (C.before i r0) := Ioo_subset_Icc_self ht
    exact ⟨C.mem_side_of_between i hr0 h,
      fun j r q hr ↦ C.phase_ne_deep_of_between hn i j hr0 h hr.le
        ((show (r : ℝ) < (r0 : ℝ) from hr).trans_le r0.property.2) (fun _ ↦ ht) q⟩

/-- The first half of the two-edge cap path travels inward to the puncture. -/
def capBeforeRadius (cut t : ChordInterval) : ChordInterval :=
  ⟨(cut : ℝ) * max (1 - 2 * (t : ℝ)) 0, by
    have hf : 0 ≤ max (1 - 2 * (t : ℝ)) 0 := le_max_right _ _
    have hg : max (1 - 2 * (t : ℝ)) 0 ≤ 1 :=
      max_le (by linarith [t.property.1]) zero_le_one
    exact ⟨mul_nonneg cut.property.1 hf, (mul_le_of_le_one_right cut.property.1 hg).trans cut.property.2⟩⟩

/-- The second half of the two-edge cap path travels out from the puncture. -/
def capAfterRadius (cut t : ChordInterval) : ChordInterval :=
  ⟨(cut : ℝ) * max (2 * (t : ℝ) - 1) 0, by
    have hf : 0 ≤ max (2 * (t : ℝ) - 1) 0 := le_max_right _ _
    have hg : max (2 * (t : ℝ) - 1) 0 ≤ 1 :=
      max_le (by linarith [t.property.2]) zero_le_one
    exact ⟨mul_nonneg cut.property.1 hf, (mul_le_of_le_one_right cut.property.1 hg).trans cut.property.2⟩⟩

theorem capBeforeRadius_le (cut t : ChordInterval) : capBeforeRadius cut t ≤ cut := by
  change (cut : ℝ) * max (1 - 2 * (t : ℝ)) 0 ≤ (cut : ℝ)
  exact mul_le_of_le_one_right cut.property.1 (max_le (by linarith [t.property.1]) zero_le_one)

theorem capAfterRadius_le (cut t : ChordInterval) : capAfterRadius cut t ≤ cut := by
  change (cut : ℝ) * max (2 * (t : ℝ) - 1) 0 ≤ (cut : ℝ)
  exact mul_le_of_le_one_right cut.property.1 (max_le (by linarith [t.property.2]) zero_le_one)

@[simp] theorem capBeforeRadius_zero (cut : ChordInterval) : capBeforeRadius cut 0 = cut := by
  apply Subtype.ext
  change (cut : ℝ) * max (1 - 2 * (0 : ℝ)) 0 = (cut : ℝ)
  norm_num

@[simp] theorem capAfterRadius_one (cut : ChordInterval) : capAfterRadius cut 1 = cut := by
  apply Subtype.ext
  change (cut : ℝ) * max (2 * (1 : ℝ) - 1) 0 = (cut : ℝ)
  norm_num

theorem capBeforeRadius_eq_zero (cut : ChordInterval) {t : ChordInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) : capBeforeRadius cut t = 0 := by
  apply Subtype.ext
  change (cut : ℝ) * max (1 - 2 * (t : ℝ)) 0 = 0
  rw [max_eq_right (by linarith), mul_zero]

theorem capAfterRadius_eq_zero (cut : ChordInterval) {t : ChordInterval}
    (ht : (t : ℝ) ≤ 1 / 2) : capAfterRadius cut t = 0 := by
  apply Subtype.ext
  change (cut : ℝ) * max (2 * (t : ℝ) - 1) 0 = 0
  rw [max_eq_right (by linarith), mul_zero]

private theorem continuous_capBeforeRadius (cut : ChordInterval) :
    Continuous (capBeforeRadius cut) := by
  have h : Continuous (fun t : ChordInterval ↦ (cut : ℝ) * max (1 - 2 * (t : ℝ)) 0) := by
    fun_prop
  exact h.subtype_mk _

private theorem continuous_capAfterRadius (cut : ChordInterval) :
    Continuous (capAfterRadius cut) := by
  have h : Continuous (fun t : ChordInterval ↦ (cut : ℝ) * max (2 * (t : ℝ) - 1) 0) := by
    fun_prop
  exact h.subtype_mk _

private def capLift (i : Fin (n + 1)) (t : ChordInterval) : ℝ :=
  C.before i (capBeforeRadius cut t) + C.outgoingAngle i (capAfterRadius cut t) - d.angle i

private theorem capLift_left (i : Fin (n + 1)) {t : ChordInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    C.capLift i t = C.before i (capBeforeRadius cut t) := by
  rw [capLift, capAfterRadius_eq_zero cut ht, C.outgoingAngle_zero, add_sub_cancel_right]

private theorem capLift_right (i : Fin (n + 1)) {t : ChordInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    C.capLift i t = C.outgoingAngle i (capAfterRadius cut t) := by
  rw [capLift, capBeforeRadius_eq_zero cut ht, C.before_zero, add_comm, add_sub_cancel_right]

private theorem capLift_zero (i : Fin (n + 1)) : C.capLift i 0 = C.beginAngle i := by
  rw [C.capLift_left i (by norm_num : ((0 : ChordInterval) : ℝ) ≤ 1 / 2),
    capBeforeRadius_zero]
  rfl

private theorem capLift_one (i : Fin (n + 1)) : C.capLift i 1 = C.endAngle i := by
  rw [C.capLift_right i (by norm_num : 1 / 2 ≤ ((1 : ChordInterval) : ℝ)),
    capAfterRadius_one]
  rfl

private theorem continuous_capLift (i : Fin (n + 1)) : Continuous (C.capLift i) :=
  (((C.before i).continuous.comp (continuous_capBeforeRadius cut)).add
    ((C.outgoingAngle_continuous i).comp (continuous_capAfterRadius cut))).sub continuous_const

private theorem strictMono_capLift (i : Fin (n + 1)) : StrictMono (C.capLift i) := by
  intro s t hst
  have hslt : (s : ℝ) < (t : ℝ) := hst
  have hc : 0 < (cut : ℝ) := C.cut_pos
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hs : (s : ℝ) ≤ 1 / 2 := hslt.le.trans ht
    rw [C.capLift_left i hs, C.capLift_left i ht]
    apply C.before_antitone i
    change (cut : ℝ) * max (1 - 2 * (t : ℝ)) 0 < (cut : ℝ) * max (1 - 2 * (s : ℝ)) 0
    rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * (t : ℝ)), max_eq_left (by linarith : 0 ≤ 1 - 2 * (s : ℝ))]
    exact mul_lt_mul_of_pos_left (by linarith) hc
  · have ht' : 1 / 2 < (t : ℝ) := lt_of_not_ge ht
    by_cases hs : 1 / 2 ≤ (s : ℝ)
    · rw [C.capLift_right i hs, C.capLift_right i ht'.le]
      apply C.outgoingAngle_monotone i
      change (cut : ℝ) * max (2 * (s : ℝ) - 1) 0 < (cut : ℝ) * max (2 * (t : ℝ) - 1) 0
      rw [max_eq_left (by linarith : 0 ≤ 2 * (s : ℝ) - 1), max_eq_left (by linarith : 0 ≤ 2 * (t : ℝ) - 1)]
      exact mul_lt_mul_of_pos_left (by linarith) hc
    · rw [C.capLift_left i (le_of_not_ge hs), C.capLift_right i ht'.le]
      have hR : 0 < capAfterRadius cut t := by
        change 0 < (cut : ℝ) * max (2 * (t : ℝ) - 1) 0
        exact mul_pos hc ((by linarith : 0 < 2 * (t : ℝ) - 1).trans_le (le_max_left _ _))
      have hleft := (C.before_antitone i).antitone (show 0 ≤ capBeforeRadius cut s from
        (capBeforeRadius cut s).property.1)
      exact hleft.trans_lt (by
        rw [C.before_zero, ← C.outgoingAngle_zero i]
        exact C.outgoingAngle_monotone i hR)

private def capLiftHomeomorph (i : Fin (n + 1)) :
    ChordInterval ≃ₜ Icc (C.beginAngle i) (C.endAngle i) := by
  let g (t : ChordInterval) : Icc (C.beginAngle i) (C.endAngle i) := ⟨C.capLift i t, by
    rw [← C.capLift_zero i, ← C.capLift_one i]
    exact ⟨(C.strictMono_capLift i).monotone t.property.1,
      (C.strictMono_capLift i).monotone t.property.2⟩⟩
  have hg : Bijective g := by
    refine ⟨fun _ _ h ↦ (C.strictMono_capLift i).injective (congrArg Subtype.val h), fun θ ↦ ?_⟩
    have hp : (θ : ℝ) ∈ Icc (C.capLift i 0) (C.capLift i 1) := by
      rw [C.capLift_zero, C.capLift_one]
      exact θ.property
    obtain ⟨t, _, he⟩ := intermediate_value_Icc (show (0 : ChordInterval) ≤ 1 by
      change (0 : ℝ) ≤ 1
      norm_num) (C.continuous_capLift i).continuousOn hp
    exact ⟨t, Subtype.ext he⟩
  let e := Equiv.ofBijective g hg
  exact Continuous.homeoOfEquivCompactToT2 (f := e) ((C.continuous_capLift i).subtype_mk _)

/-- The positive cap arc is the inward-and-outward path in the two original end edges,
up to an endpoint-preserving continuous change of parameter. -/
theorem exists_capArc_parameter (i : Fin (n + 1)) :
    ∃ p : C(ChordInterval, ChordInterval), p 0 = 0 ∧ p 1 = 1 ∧
      ∀ t : ChordInterval,
        ((p t : ℝ) ≤ 1 / 2 → C.capArc i t =
          originalEndCollar (D.endChart i) (capBeforeRadius cut (p t), 0)) ∧
        (1 / 2 ≤ (p t : ℝ) → C.capArc i t =
          originalEndCollar (D.endChart i) (capAfterRadius cut (p t), 1)) := by
  let b := C.beginAngle i
  let e := C.endAngle i
  have hbe : b ≤ e := ((C.beginAngle_lt_mark i).trans (C.mark_lt_endAngle i)).le
  let angle (t : ChordInterval) : Icc b e := ⟨b + (e - b) * (t : ℝ), arcAngle_mem hbe t⟩
  have hangle : Continuous angle := by
    have h : Continuous (fun t : ChordInterval ↦ b + (e - b) * (t : ℝ)) := by fun_prop
    exact h.subtype_mk _
  let H := C.capLiftHomeomorph i
  let p : C(ChordInterval, ChordInterval) := ⟨H.symm ∘ angle, H.symm.continuous.comp hangle⟩
  have hp (t : ChordInterval) : C.capLift i (p t) = b + (e - b) * (t : ℝ) :=
    congrArg Subtype.val (H.apply_symm_apply (angle t))
  refine ⟨p, ?_, ?_, fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
  · apply (C.strictMono_capLift i).injective
    rw [hp, C.capLift_zero]
    change b + (e - b) * (0 : ℝ) = b
    ring
  · apply (C.strictMono_capLift i).injective
    rw [hp, C.capLift_one]
    change b + (e - b) * (1 : ℝ) = e
    ring
  · apply Subtype.ext
    change phase (b + (e - b) * (t : ℝ)) = originalCollarEdge (D.endChart i) 0 (capBeforeRadius cut (p t))
    rw [← hp, C.capLift_left i ht, C.before_readback]
  · apply Subtype.ext
    change phase (b + (e - b) * (t : ℝ)) = originalCollarEdge (D.endChart i) 1 (capAfterRadius cut (p t))
    rw [← hp, C.capLift_right i ht, C.outgoingAngle_readback]

/-- The same angular cap parametrization, defined for all real parameters. -/
def capCurve (i : Fin (n + 1)) (t : ℝ) : ℂ :=
  phase (C.beginAngle i + (C.endAngle i - C.beginAngle i) * t)

theorem contDiff_capCurve (i : Fin (n + 1)) : ContDiff ℝ ∞ (C.capCurve i) := by
  exact contDiff_phase.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem capCurve_eq_capArc (i : Fin (n + 1)) (t : ChordInterval) :
    C.capCurve i t = (C.capArc i t : ℂ) := by rfl

theorem capCurve_mem_closedDisc (i : Fin (n + 1)) (t : ℝ) : C.capCurve i t ∈ closedDisc :=
  sphere_subset_closedBall (Circle.exp _).property

/-- The cap arc meets just its own marked point. -/
theorem capArc_avoid_other_marks (i j : Fin (n + 1)) (hij : i ≠ j) (t : ChordInterval) :
    (C.capArc i t : ℂ) ≠ d.puncture j := by
  obtain ⟨p, _, _, hp⟩ := C.exists_capArc_parameter i
  have hEdge {r q : ChordInterval} :
      (originalEndCollar (D.endChart i) (r, q) : ℂ) ≠ d.puncture j := by
    by_cases hr : r = 0
    · rw [hr, originalEndCollar_zero]
      exact (Floer.V4.polygonDomain_puncture_injective d).ne hij
    · rw [originalEndCollar_eq_chart (D.endChart i) hr]
      exact fun he ↦ ((D.endChart i).mapsTo_surface (collarStripPoint_mem i (r,q))).2 ⟨j, he.symm⟩
  rcases le_total (p t : ℝ) (1 / 2) with ht | ht
  · rw [(hp t).1 ht]
    exact hEdge
  · rw [(hp t).2 ht]
    exact hEdge

end CappedBoundaryAngles

end JainFirst.Unconditional.Extraction.EnergyArea
