module

public import JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! A finite length shift of any actual strip-like end retains its punctured germ. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.StripLikeEnd

set_option backward.isDefEq.respectTransparency false

/-- Move the cutoff toward the puncture without changing the transverse coordinate. -/
def lengthShift (out : Bool) (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  q + (if out then -r else r, 0)

theorem lengthShift_snd (out : Bool) (r : ℝ) (q : ℝ × ℝ) : (lengthShift out r q).2 = q.2 := by
  simp [lengthShift]

theorem lengthShift_mem {out : Bool} {r : ℝ} (hr : 0 ≤ r) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip out) : lengthShift out r q ∈ endHalfStrip out := by
  cases out
  · exact ⟨add_nonneg hq.1 hr, (lengthShift_snd _ _ _).symm ▸ hq.2⟩
  · refine ⟨?_, (lengthShift_snd _ _ _).symm ▸ hq.2⟩
    change q.1 + -r ≤ 0
    linarith [show q.1 ≤ 0 from hq.1]

private theorem lengthShift_interior {out : Bool} {r : ℝ} (hr : 0 ≤ r) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip out)) : lengthShift out r q ∈ interior (endHalfStrip out) := by
  rw [mem_interior_endHalfStrip_iff] at hq ⊢
  cases out
  · exact ⟨add_pos_of_pos_of_nonneg hq.1 hr, (lengthShift_snd _ _ _).symm ▸ hq.2⟩
  · refine ⟨?_, (lengthShift_snd _ _ _).symm ▸ hq.2⟩
    change q.1 + -r < 0
    linarith [show q.1 < 0 from hq.1]

private theorem lengthShift_tendsto (out : Bool) (r : ℝ) :
    Tendsto (fun s : ℝ ↦ s + (if out then -r else r)) (endFilter out) (endFilter out) := by
  cases out
  · change Tendsto (fun s : ℝ ↦ s + r) atTop atTop
    exact tendsto_atTop.2 (fun b ↦ eventually_atTop.2 ⟨b - r, fun s hs ↦ by linarith⟩)
  · change Tendsto (fun s : ℝ ↦ s + -r) atBot atBot
    exact tendsto_atBot.2 (fun b ↦ eventually_atBot.2 ⟨b + r, fun s hs ↦ by linarith⟩)

private def finiteFront (out : Bool) (r : ℝ) : Set (ℝ × ℝ) :=
  (if out then Icc (-r) 0 else Icc 0 r) ×ˢ Icc 0 1

private theorem finiteFront_isCompact (out : Bool) (r : ℝ) : IsCompact (finiteFront out r) := by
  cases out <;> exact isCompact_Icc.prod isCompact_Icc

private theorem finiteFront_subset (out : Bool) (r : ℝ) : finiteFront out r ⊆ endHalfStrip out := by
  cases out
  · exact fun _ h ↦ ⟨h.1.1, h.2⟩
  · exact fun _ h ↦ ⟨h.1.2, h.2⟩

private theorem mem_shift_image_of_not_front {out : Bool} {r : ℝ} {w : ℝ × ℝ}
    (hw : w ∈ endHalfStrip out) (hfront : w ∉ finiteFront out r) :
    w ∈ lengthShift out r '' endHalfStrip out := by
  let t : ℝ × ℝ := (if out then -r else r, 0)
  refine ⟨w - t, ?_, sub_add_cancel w t⟩
  cases out
  · have h : r < w.1 := by
      by_contra! hn
      exact hfront ⟨⟨hw.1, hn⟩, hw.2⟩
    exact ⟨sub_nonneg.mpr h.le, by simpa [t] using hw.2⟩
  · have h : w.1 < -r := by
      by_contra! hn
      exact hfront ⟨⟨hn, hw.1⟩, hw.2⟩
    exact ⟨sub_nonpos.mpr h.le, by simpa [t] using hw.2⟩

/-- Deepen an arbitrary end chart by a finite length translation. -/
def deepen {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)} (A : StripLikeEnd d i)
    (r : ℝ) (hr : 0 ≤ r) : StripLikeEnd d i := by
  let out := decide (i = 0)
  let S := endHalfStrip out
  let g := lengthShift out r
  have hg : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
  have hmap : MapsTo g S S := fun _ ↦ lengthShift_mem hr
  refine
    { toFun := A.toFun ∘ g
      smooth := A.smooth.comp hg.contDiffOn hmap
      inj := A.inj.comp (fun _ _ _ _ h ↦ add_right_cancel h) hmap
      boundary := ?_
      mapsTo_surface := A.mapsTo_surface.comp hmap
      mapsTo_interior := fun _ hp ↦ A.mapsTo_interior _ (lengthShift_interior hr hp)
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro q hq ht
    exact A.boundary _ (hmap hq) (by simpa only [g, lengthShift_snd] using ht)
  · intro q hq
    have hq' := lengthShift_interior hr hq
    have hA := (A.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq')).differentiableAt (by simp)
    have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := (hasFDerivAt_id q).add_const _
    have hc := hA.hasFDerivAt.comp q hderiv
    change fderiv ℝ (A.toFun ∘ g) q (0, 1) = I * fderiv ℝ (A.toFun ∘ g) q (1, 0)
    rw [hc.fderiv, ContinuousLinearMap.comp_id]
    exact A.conformal _ hq'
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := (lengthShift_tendsto out r).eventually (Metric.tendstoUniformlyOn_iff.mp A.tendsTo_puncture ε hε)
    exact h.mono fun s hs t ht ↦ by simpa only [Function.comp_apply, g, lengthShift, Prod.mk_add_mk, add_zero] using hs t ht
  · let K := finiteFront out r
    have hK : IsCompact (A.toFun '' K) := (finiteFront_isCompact out r).image_of_continuousOn
      (A.smooth.continuousOn.mono (finiteFront_subset out r))
    have hp : d.puncture i ∉ A.toFun '' K := by
      rintro ⟨q, hq, he⟩
      exact (A.mapsTo_surface (finiteFront_subset out r hq)).2 ⟨i, he.symm⟩
    have hn : (A.toFun '' K)ᶜ ∈ 𝓝[d.surface] (d.puncture i) :=
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hp)
    filter_upwards [A.neighborhood, hn] with z hz hfront
    obtain ⟨w, hw, rfl⟩ := hz
    have hnot : w ∉ K := fun h ↦ hfront ⟨w, h, rfl⟩
    obtain ⟨q, hq, he⟩ := mem_shift_image_of_not_front hw hnot
    exact ⟨q, hq, congrArg A.toFun he⟩

theorem deepen_apply {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)} (A : StripLikeEnd d i)
    (r : ℝ) (hr : 0 ≤ r) (q : ℝ × ℝ) :
    (A.deepen r hr).toFun q = A.toFun (lengthShift (decide (i = 0)) r q) := by
  unfold deepen
  rfl

theorem deepen_fderivWithin {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)} (A : StripLikeEnd d i)
    (r : ℝ) (hr : 0 ≤ r) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    let S := endHalfStrip (decide (i = 0))
    fderivWithin ℝ (A.deepen r hr).toFun S q =
      fderivWithin ℝ A.toFun S (lengthShift (decide (i = 0)) r q) := by
  let S := endHalfStrip (decide (i = 0))
  let g := lengthShift (decide (i = 0)) r
  have hmap : MapsTo g S S := fun _ ↦ lengthShift_mem hr
  have hg : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := (hasFDerivAt_id q).add_const _
  have hA := ((A.smooth _ (hmap hq)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hc := ((hA.comp q hg.hasFDerivWithinAt hmap).fderivWithin (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq))
  rw [ContinuousLinearMap.comp_id] at hc
  exact hc

/-- Any punctured neighborhood contains an entire finite deepening of the end. -/
theorem exists_deepen_mapsTo {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)} (A : StripLikeEnd d i)
    {V : Set ℂ} (hV : V ∈ 𝓝[d.surface] (d.puncture i)) :
    ∃ (r : ℝ) (hr : 0 ≤ r), MapsTo (A.deepen r hr).toFun (endHalfStrip (decide (i = 0))) V := by
  let out := decide (i = 0)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  have hnear := Metric.tendstoUniformlyOn_iff.mp A.tendsTo_puncture ε hε
  have hcomp (q : ℝ × ℝ) (hq : q ∈ endHalfStrip out) (hd : dist (d.puncture i) (A.toFun q) < ε) :
      A.toFun q ∈ V := hsub ⟨mem_ball.mpr (by simpa only [dist_comm] using hd), A.mapsTo_surface hq⟩
  change (∀ᶠ s in endFilter out, ∀ t ∈ Icc (0 : ℝ) 1, dist (d.puncture i) (A.toFun (s, t)) < ε) at hnear
  cases ho : out
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atTop.mp hnear
    let r := max 0 c
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hb : decide (i = 0) = false := ho
    have hq' : q ∈ endHalfStrip false := hb ▸ hq
    have hcut : c ≤ (lengthShift false r q).1 := by
      change c ≤ q.1 + r
      exact (le_max_right 0 c).trans (le_add_of_nonneg_left hq'.1)
    have hs : lengthShift false r q ∈ endHalfStrip out := by
      simpa only [ho] using lengthShift_mem hr hq'
    have ht : (lengthShift false r q).2 ∈ Icc (0 : ℝ) 1 := by
      simpa only [lengthShift_snd] using hq'.2
    rw [deepen_apply, hb]
    exact hcomp _ hs (hc _ hcut _ ht)
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atBot.mp hnear
    let r := max 0 (-c)
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hb : decide (i = 0) = true := ho
    have hq' : q ∈ endHalfStrip true := hb ▸ hq
    have hcut : (lengthShift true r q).1 ≤ c := by
      change q.1 + -r ≤ c
      linarith [show q.1 ≤ 0 from hq'.1, le_max_right (0 : ℝ) (-c)]
    have hs : lengthShift true r q ∈ endHalfStrip out := by
      simpa only [ho] using lengthShift_mem hr hq'
    have ht : (lengthShift true r q).2 ∈ Icc (0 : ℝ) 1 := by
      simpa only [lengthShift_snd] using hq'.2
    rw [deepen_apply, hb]
    exact hcomp _ hs (hc _ hcut _ ht)

end JainFirst.Floer.StripLikeEnd

