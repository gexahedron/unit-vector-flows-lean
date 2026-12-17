module

public import JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Shortening a closed strip-like chart

A length translation towards its puncture keeps a closed strip-like chart
and preserves the time-coordinate pullback. The omitted finite strip
rectangle has compact image away from the puncture.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.StripLikeEnd

private def lengthTranslation (out : Bool) (δ : ℝ) : ℝ := if out then -δ else δ

/-- Move the strip coordinate forwards towards the corresponding puncture. -/
def shortenParameter (out : Bool) (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + (lengthTranslation out δ, 0)

private theorem shortenParameter_snd (out : Bool) (δ : ℝ) (p : ℝ × ℝ) :
    (shortenParameter out δ p).2 = p.2 := by
  unfold shortenParameter
  exact add_zero _

private theorem shortenParameter_mapsTo (out : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    MapsTo (shortenParameter out δ) (endHalfStrip out) (endHalfStrip out) := by
  intro p hp
  refine ⟨?_, by simpa only [shortenParameter_snd] using hp.2⟩
  cases out
  · change 0 ≤ p.1 + δ
    exact add_nonneg hp.1 hδ
  · change p.1 + -δ ≤ 0
    exact add_nonpos hp.1 (neg_nonpos.mpr hδ)

private theorem shortenParameter_interior (out : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    MapsTo (shortenParameter out δ) (interior (endHalfStrip out)) (interior (endHalfStrip out)) := by
  have ho : IsOpenMap (shortenParameter out δ) :=
    (Homeomorph.addRight (lengthTranslation out δ, (0 : ℝ))).isOpenMap
  intro p hp
  exact interior_mono (shortenParameter_mapsTo out hδ).image_subset
    (ho.image_interior_subset (endHalfStrip out) ⟨p, hp, rfl⟩)

private theorem shortenParameter_hasFDeriv (out : Bool) (δ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (shortenParameter out δ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
  (hasFDerivAt_id (𝕜 := ℝ) p).add_const _

private theorem shortenParameter_tendsto (out : Bool) (δ : ℝ) :
    Tendsto (fun s : ℝ ↦ s + lengthTranslation out δ) (endFilter out) (endFilter out) := by
  cases out
  · exact tendsto_atTop_add_const_right atTop δ tendsto_id
  · exact tendsto_atBot_add_const_right atBot (-δ) tendsto_id

private def discardedRectangle (out : Bool) (δ : ℝ) : Set (ℝ × ℝ) :=
  (if out then Icc (-δ) 0 else Icc 0 δ) ×ˢ Icc 0 1

private theorem discardedRectangle_compact (out : Bool) (δ : ℝ) :
    IsCompact (discardedRectangle out δ) := by
  cases out <;> exact isCompact_Icc.prod isCompact_Icc

private theorem discardedRectangle_subset (out : Bool) (δ : ℝ) :
    discardedRectangle out δ ⊆ endHalfStrip out := by
  intro p hp
  cases out
  · change (p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc 0 1) at hp
    exact ⟨hp.1.1, hp.2⟩
  · change (p.1 ∈ Icc (-δ) 0 ∧ p.2 ∈ Icc 0 1) at hp
    exact ⟨hp.1.2, hp.2⟩

private theorem outsideDiscarded_mem_image (out : Bool) (δ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip out) (hB : p ∉ discardedRectangle out δ) :
    p ∈ shortenParameter out δ '' endHalfStrip out := by
  let q := p - (lengthTranslation out δ, (0 : ℝ))
  refine ⟨q, ?_, sub_add_cancel _ _⟩
  have hq : q.2 = p.2 := by simp [q, Prod.snd_sub]
  refine ⟨?_, hq.symm ▸ hp.2⟩
  cases out
  · change 0 ≤ p.1 ∧ p.2 ∈ Icc 0 1 at hp
    change ¬(p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc 0 1) at hB
    change 0 ≤ p.1 - δ
    exact sub_nonneg.mpr (le_of_not_ge fun h ↦ hB ⟨⟨hp.1, h⟩, hp.2⟩)
  · change p.1 ≤ 0 ∧ p.2 ∈ Icc 0 1 at hp
    change ¬(p.1 ∈ Icc (-δ) 0 ∧ p.2 ∈ Icc 0 1) at hB
    change p.1 - -δ ≤ 0
    exact sub_nonpos.mpr (le_of_not_ge fun h ↦ hB ⟨⟨h, hp.1⟩, hp.2⟩)

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}

/-- Restrict an actual strip-like end by a nonnegative length towards its puncture. -/
def shorten (A : StripLikeEnd d i) (δ : ℝ) (hδ : 0 ≤ δ) : StripLikeEnd d i := by
  let out := decide (i = 0)
  let τ := shortenParameter out δ
  let U := endHalfStrip out
  have hτ : MapsTo τ U U := shortenParameter_mapsTo out hδ
  have hτs : ContDiff ℝ ∞ τ := contDiff_id.add contDiff_const
  have hτi : Injective τ := fun p q h ↦ add_right_cancel h
  refine
    { toFun := A.toFun ∘ τ
      smooth := A.smooth.comp hτs.contDiffOn hτ
      inj := A.inj.comp hτi.injOn hτ
      boundary := ?_
      mapsTo_surface := A.mapsTo_surface.comp hτ
      mapsTo_interior := ?_
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro p hp ht
    exact A.boundary _ (hτ hp) ((shortenParameter_snd out δ p).symm ▸ ht)
  · intro p hp
    exact A.mapsTo_interior _ (shortenParameter_interior out hδ hp)
  · intro p hp
    have hpi : τ p ∈ interior U := shortenParameter_interior out hδ hp
    have hF := ((A.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hpi)).differentiableAt
      (by simp)).hasFDerivAt
    have h := hF.comp p (shortenParameter_hasFDeriv out δ p)
    rw [h.fderiv, ContinuousLinearMap.comp_id]
    exact A.conformal _ hpi
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have h := (shortenParameter_tendsto out δ).eventually
      (Metric.tendstoUniformlyOn_iff.mp A.tendsTo_puncture ε hε)
    filter_upwards [h] with s hs t ht
    simpa [τ, shortenParameter] using hs t ht
  · let B := discardedRectangle out δ
    have hBU : B ⊆ U := discardedRectangle_subset out δ
    have hc : IsClosed (A.toFun '' B) :=
      ((discardedRectangle_compact out δ).image_of_continuousOn (A.smooth.continuousOn.mono hBU)).isClosed
    have hp : d.puncture i ∉ A.toFun '' B := by
      rintro ⟨p, hp, he⟩
      exact (A.mapsTo_surface (hBU hp)).2 ⟨i, he.symm⟩
    have hAvoid : (A.toFun '' B)ᶜ ∈ 𝓝[d.surface] (d.puncture i) :=
      nhdsWithin_le_nhds (hc.isOpen_compl.mem_nhds hp)
    filter_upwards [A.neighborhood, hAvoid] with z hz hne
    obtain ⟨p, hp, he⟩ := hz
    have hB : p ∉ B := fun h ↦ hne ⟨p, h, he⟩
    obtain ⟨q, hq, hqp⟩ := outsideDiscarded_mem_image out δ hp hB
    exact ⟨q, hq, (congrArg A.toFun hqp).trans he⟩

@[simp] theorem shorten_apply (A : StripLikeEnd d i) (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ × ℝ) :
    (A.shorten δ hδ).toFun p = A.toFun (shortenParameter (decide (i = 0)) δ p) := by
  unfold shorten
  rfl

theorem shorten_image_subset (A : StripLikeEnd d i) (δ : ℝ) (hδ : 0 ≤ δ) :
    (A.shorten δ hδ).toFun '' endHalfStrip (decide (i = 0)) ⊆
      A.toFun '' endHalfStrip (decide (i = 0)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, shortenParameter_mapsTo _ hδ hp, (A.shorten_apply δ hδ p).symm⟩

/-- A length change contributes the identity to the real derivative, also at the strip edges. -/
theorem shorten_fderivWithin (A : StripLikeEnd d i) (δ : ℝ) (hδ : 0 ≤ δ)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    fderivWithin ℝ (A.shorten δ hδ).toFun (endHalfStrip (decide (i = 0))) p =
      fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0)))
        (shortenParameter (decide (i = 0)) δ p) := by
  let out := decide (i = 0)
  let τ := shortenParameter out δ
  let U := endHalfStrip out
  have hu := UnaryStrip.uniqueDiffOn_endHalfStrip out p hp
  have hd := (A.smooth _ (shortenParameter_mapsTo out hδ hp)).differentiableWithinAt (by simp)
  have ht := (shortenParameter_hasFDeriv out δ p).hasFDerivWithinAt (s := U)
  have he : EqOn (A.shorten δ hδ).toFun (A.toFun ∘ τ) U :=
    fun p _ ↦ A.shorten_apply δ hδ p
  rw [fderivWithin_congr' he hp,
    fderivWithin_comp p hd ht.differentiableWithinAt (shortenParameter_mapsTo out hδ) hu,
    ht.fderivWithin hu, ContinuousLinearMap.comp_id]

/-- Every prescribed time-dependent coefficient stays the same after shortening. -/
theorem shorten_preserves_timeForm (A : StripLikeEnd d i) (δ : ℝ) (hδ : 0 ≤ δ)
    (F : ℂ → ℂ → ℝ) (H : ℝ → ℝ)
    (hF : ∀ p ∈ endHalfStrip (decide (i = 0)), ∀ v : ℝ × ℝ,
      F (A.toFun p) (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * H p.2)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    F ((A.shorten δ hδ).toFun p)
      (fderivWithin ℝ (A.shorten δ hδ).toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * H p.2 := by
  rw [shorten_apply, shorten_fderivWithin A δ hδ hp, hF _ (shortenParameter_mapsTo _ hδ hp), shortenParameter_snd]

end JainFirst.Floer.StripLikeEnd
