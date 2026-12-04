module

public import JainFirst.Pairwise.NativeHorizontalConfinement

/-!
# One-sided image exclusion for descending cylindrical test graphs

Every off-ray value below a descending lower graph belongs to a concrete
left-unbounded horizontal rectangle. The graph monotonicity keeps that
rectangle below the entire lower graph. The native compact-image barrier
excludes it, and local open mapping excludes the remaining finite ray
heights. Reflection by multiplication by minus one gives the upper-side
version. No geometric image exclusion is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer NativePlanarBarrier NativeHorizontalConfinement

set_option autoImplicit false

private def leftRegion (R a b : ℝ) : Set ℂ :=
  {z | z.re < R ∧ z.im ∈ Ioo a b}

private theorem leftRegion_preconnected (R a b : ℝ) : IsPreconnected (leftRegion R a b) :=
  (((convex_Iio R).linear_preimage Complex.reLm).inter
    ((convex_Ioo a b).linear_preimage Complex.imLm)).isPreconnected

private theorem leftRegion_unbounded (R a b : ℝ) (hab : a < b) :
    ¬ Bornology.IsBounded (leftRegion R a b) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
  let z : ℂ := ⟨-(|C| + |R| + 1), (a + b) / 2⟩
  have hz : z ∈ leftRegion R a b := by
    constructor
    · dsimp [z]; linarith [neg_abs_le R, abs_nonneg C]
    · dsimp [z]; constructor <;> linarith
  have hh := hC z hz
  have hr := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  dsimp [z] at hr
  linarith [le_abs_self C, abs_nonneg R]

/-- Off the finite upper end heights, no value of the original compactified
strip can lie below its descending lower graph. -/
theorem graph_le_im_of_notMem
    (u : C(ChordInterval × ChordInterval, ℂ)) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hanti : Antitone σ) (F : Finset ℝ)
    (hstart : ∀ t, σ (u (chordStart, t)).re ≤ (u (chordStart, t)).im)
    (hfinish : ∀ t, σ (u (chordFinish, t)).re ≤ (u (chordFinish, t)).im)
    (hbottom : ∀ s, (u (s, chordStart)).im = σ (u (s, chordStart)).re)
    (htop : ∀ s, (u (s, chordFinish)).im < σ (u (s, chordFinish)).re →
      (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 →
      (complexStripMap u z).im < σ (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z)
    (p : ChordInterval × ChordInterval) (hp : (u p).im ∉ F) :
    σ (u p).re ≤ (u p).im := by
  by_contra hn
  have hbad : (u p).im < σ (u p).re := lt_of_not_ge hn
  obtain ⟨l, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_lt continuous_const hσ).mem_nhds hbad)
  let R : ℝ := ((u p).re + r) / 2
  have hxR : (u p).re < R := by dsimp [R]; linarith [hr.2]
  have hR : (u p).im < σ R := hsub ⟨by dsimp [R]; linarith [hr.1, hr.2],
    by dsimp [R]; linarith [hr.2]⟩
  have hF : IsClosed (↑F : Set ℝ) := F.finite_toSet.isClosed
  obtain ⟨a, b, hab, hband⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hF.isOpen_compl.mem_nhds hp) (isOpen_Iio.mem_nhds hR))
  have hbelow : ∀ w ∈ leftRegion R a b, w.im < σ w.re := by
    intro w hw
    exact (hband hw.2).2.trans_le (hanti hw.1.le)
  apply unbounded_region_avoided u (leftRegion_preconnected R a b)
    (leftRegion_unbounded R a b (hab.1.trans hab.2))
    (fun t ht ↦ not_lt_of_ge (hstart t) (hbelow _ ht))
    (fun t ht ↦ not_lt_of_ge (hfinish t) (hbelow _ ht))
    (fun s hs ↦ by have hh := hbelow _ hs; rw [hbottom s] at hh; exact lt_irrefl _ hh)
    (fun s hs ↦ (hband hs.2).1 (htop s (hbelow _ hs)))
    (fun z hz0 hz1 hz ↦ hhol z ⟨hz0, hz1⟩ (hbelow _ hz)) p
  exact ⟨hxR, hab⟩

/-- The finite exceptional horizontal rays cannot contain an escaping
interior value: local open mapping produces a nearby off-ray escape. -/
theorem interior_graph_le_im
    (u : C(ChordInterval × ChordInterval, ℂ)) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hanti : Antitone σ) (F : Finset ℝ)
    (hstart : ∀ t, σ (u (chordStart, t)).re ≤ (u (chordStart, t)).im)
    (hfinish : ∀ t, σ (u (chordFinish, t)).re ≤ (u (chordFinish, t)).im)
    (hbottom : ∀ s, (u (s, chordStart)).im = σ (u (s, chordStart)).re)
    (htop : ∀ s, (u (s, chordFinish)).im < σ (u (s, chordFinish)).re →
      (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 →
      (complexStripMap u z).im < σ (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    σ (complexStripMap u z).re ≤ (complexStripMap u z).im := by
  by_contra hn
  have hbad := lt_of_not_ge hn
  let b : ChordInterval := ⟨1 / 2, by norm_num⟩
  have hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [b]
  have hend : u (chordFinish, b) ≠ complexStripMap u z := by
    intro he
    have hh := hfinish b
    rw [he] at hh
    exact not_lt_of_ge hh hbad
  have himage := image_mem_nhds_of_interior_fiber u b hb hend ⟨z, hz, rfl⟩
    (fun w hw he ↦ hhol w hw (he ▸ hbad))
  have hopen : IsOpen {w : ℂ | w.im < σ w.re} :=
    isOpen_lt Complex.continuous_im (hσ.comp Complex.continuous_re)
  obtain ⟨w, hw, _, hf⟩ := exists_same_re_im_notMem F
    (inter_mem himage (hopen.mem_nhds hbad))
  obtain ⟨p, hp⟩ := hw.1
  have hh := graph_le_im_of_notMem u hσ hanti F hstart hfinish hbottom htop hhol p
    (hp ▸ hf)
  rw [hp] at hh
  exact not_lt_of_ge hh hw.2

/-- The actual compactified image lies above the entire descending lower
graph. Only finite end-height geometry and holomorphicity in the forbidden
region are assumed; no one-sided image certificate is supplied. -/
theorem compactified_graph_le_im
    (u : C(ChordInterval × ChordInterval, ℂ)) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hanti : Antitone σ) (F : Finset ℝ)
    (hstart : ∀ t, σ (u (chordStart, t)).re ≤ (u (chordStart, t)).im)
    (hfinish : ∀ t, σ (u (chordFinish, t)).re ≤ (u (chordFinish, t)).im)
    (hbottom : ∀ s, (u (s, chordStart)).im = σ (u (s, chordStart)).re)
    (htop : ∀ s, (u (s, chordFinish)).im < σ (u (s, chordFinish)).re →
      (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 →
      (complexStripMap u z).im < σ (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, σ (u p).re ≤ (u p).im := by
  let defect : C(ChordInterval × ChordInterval, ℂ) :=
    ⟨fun p ↦ ((σ (u p).re - (u p).im : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        ((hσ.comp (Complex.continuous_re.comp u.continuous)).sub
          (Complex.continuous_im.comp u.continuous))⟩
  have h := re_le_on_compactification defect 0 (fun z hz ↦ by
    change σ (complexStripMap u z).re - (complexStripMap u z).im ≤ 0
    exact sub_nonpos.mpr (interior_graph_le_im u hσ hanti F hstart hfinish hbottom htop hhol hz))
  intro p
  exact sub_nonpos.mp (h p)

/-- The same geometric barrier on the upper side of a descending graph,
obtained by the actual holomorphic half-turn of the complex plane. -/
theorem compactified_im_le_graph
    (u : C(ChordInterval × ChordInterval, ℂ)) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hanti : Antitone σ) (F : Finset ℝ)
    (hstart : ∀ t, (u (chordStart, t)).im ≤ σ (u (chordStart, t)).re)
    (hfinish : ∀ t, (u (chordFinish, t)).im ≤ σ (u (chordFinish, t)).re)
    (hbottom : ∀ s, (u (s, chordStart)).im = σ (u (s, chordStart)).re)
    (htop : ∀ s, σ (u (s, chordFinish)).re < (u (s, chordFinish)).im →
      (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 →
      σ (complexStripMap u z).re < (complexStripMap u z).im →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, (u p).im ≤ σ (u p).re := by
  let v : C(ChordInterval × ChordInterval, ℂ) := ⟨fun p ↦ -u p, u.continuous.neg⟩
  let τ : ℝ → ℝ := fun x ↦ -σ (-x)
  have hτ : Continuous τ := (hσ.comp continuous_neg).neg
  have haτ : Antitone τ := fun _ _ h ↦ neg_le_neg (hanti (neg_le_neg h))
  have hstart' : ∀ t, τ (v (chordStart, t)).re ≤ (v (chordStart, t)).im := by
    intro t
    simpa [v, τ] using neg_le_neg (hstart t)
  have hfinish' : ∀ t, τ (v (chordFinish, t)).re ≤ (v (chordFinish, t)).im := by
    intro t
    simpa [v, τ] using neg_le_neg (hfinish t)
  have hbottom' : ∀ s, (v (s, chordStart)).im = τ (v (s, chordStart)).re := by
    intro s
    simpa [v, τ] using congrArg Neg.neg (hbottom s)
  have htop' : ∀ s, (v (s, chordFinish)).im < τ (v (s, chordFinish)).re →
      (v (s, chordFinish)).im ∈ F.image Neg.neg := by
    intro s hs
    have hs' : σ (u (s, chordFinish)).re < (u (s, chordFinish)).im := by
      simpa [v, τ] using hs
    exact Finset.mem_image.mpr ⟨(u (s, chordFinish)).im, htop s hs', rfl⟩
  have hhol' : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 →
      (complexStripMap v z).im < τ (complexStripMap v z).re →
      AnalyticAt ℂ (complexStripMap v) z := by
    intro z hz hs
    have hs' : σ (complexStripMap u z).re < (complexStripMap u z).im := by
      simpa [v, τ, complexStripMap, stripMap] using hs
    exact (hhol z hz hs').neg
  intro p
  simpa [v, τ] using compactified_graph_le_im v hτ haτ (F.image Neg.neg)
    hstart' hfinish' hbottom' htop' hhol' p

end JainFirst.Pairwise.NativeCylindricalDiagonal
