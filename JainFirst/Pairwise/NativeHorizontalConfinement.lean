module

public import JainFirst.Pairwise.NativePlanarBarrier
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.DenselyOrdered
import all JainFirst.Floer.StripDomain

/-!
# A fixed planar window from the actual horizontal ends

Outside a vertical line, the two boundary curves lie at finitely many
horizontal heights. The native compactified strip cannot cross that line
if its asymptotic chords do not cross it and its planar projection is
holomorphic there. The proof constructs the unbounded target regions and
also treats values on the horizontal rays themselves.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise.NativeHorizontalConfinement

open Floer NativePlanarBarrier

/-- The actual unbounded region between two horizontal rays on the right. -/
def rightRegion (R a b : ℝ) : Set ℂ :=
  {z | R < z.re ∧ z.im ∈ Ioo a b}

theorem isOpen_rightRegion (R a b : ℝ) : IsOpen (rightRegion R a b) :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem isPreconnected_rightRegion (R a b : ℝ) :
    IsPreconnected (rightRegion R a b) :=
  (((convex_Ioi R).linear_preimage Complex.reLm).inter
    ((convex_Ioo a b).linear_preimage Complex.imLm)).isPreconnected

theorem rightRegion_unbounded (R a b : ℝ) (hab : a < b) :
    ¬ Bornology.IsBounded (rightRegion R a b) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
  let z : ℂ := ⟨|C| + |R| + 1, (a + b) / 2⟩
  have hz : z ∈ rightRegion R a b := by
    constructor
    · dsimp [z]; linarith [le_abs_self R, abs_nonneg C]
    · dsimp [z]; constructor <;> linarith
  have hh := hC z hz
  have hr := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  dsimp [z] at hr
  linarith [le_abs_self C, abs_nonneg R]

/-- Off the finite boundary heights, the whole actual compactified image
already stays on the allowed side of the vertical line. -/
theorem re_le_of_im_notMem
    (u : C(ChordInterval × ChordInterval, ℂ)) (R : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, (u (chordStart, t)).re ≤ R)
    (hfinish : ∀ t, (u (chordFinish, t)).re ≤ R)
    (hbottom : ∀ s, R < (u (s, chordStart)).re → (u (s, chordStart)).im ∈ F)
    (htop : ∀ s, R < (u (s, chordFinish)).re → (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → R < (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z)
    (p : ChordInterval × ChordInterval) (hp : (u p).im ∉ F) :
    (u p).re ≤ R := by
  by_contra hn
  have hR : R < (u p).re := lt_of_not_ge hn
  have hf : IsClosed (↑F : Set ℝ) := F.finite_toSet.isClosed
  obtain ⟨a, b, hab, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hf.isOpen_compl.mem_nhds hp)
  have ha : a < (u p).im := hab.1
  have hb : (u p).im < b := hab.2
  apply unbounded_region_avoided u (isPreconnected_rightRegion R a b)
    (rightRegion_unbounded R a b (ha.trans hb))
    (fun t ht ↦ (not_lt_of_ge (hstart t)) ht.1)
    (fun t ht ↦ (not_lt_of_ge (hfinish t)) ht.1)
    (fun s hs ↦ hsub hs.2 (hbottom s hs.1))
    (fun s hs ↦ hsub hs.2 (htop s hs.1))
    (fun z hz0 hz1 hz ↦ hhol z ⟨hz0, hz1⟩ hz.1) p
  exact ⟨hR, hab⟩

/-- Every complex neighbourhood contains a point with the same real part
whose imaginary part avoids a given finite set. -/
theorem exists_same_re_im_notMem (F : Finset ℝ) {c : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 c) : ∃ w ∈ U, w.re = c.re ∧ w.im ∉ F := by
  have hc : Continuous (fun t : ℝ ↦ (⟨c.re, t⟩ : ℂ)) :=
    by
      have hh : Continuous (fun t : ℝ ↦ (c.re : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul_const Complex.I)
      have he : (fun t : ℝ ↦ (⟨c.re, t⟩ : ℂ)) =
          (fun t : ℝ ↦ (c.re : ℂ) + (t : ℂ) * Complex.I) := by
        funext t
        apply Complex.ext <;> simp
      rw [he]
      exact hh
  have ht : (fun t : ℝ ↦ (⟨c.re, t⟩ : ℂ)) ⁻¹' U ∈ 𝓝 c.im := by
    simpa using hc.continuousAt.preimage_mem_nhds hU
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨t, ht, htF⟩ := (Ioo_infinite (hab.1.trans hab.2)).exists_notMem_finset F
  exact ⟨⟨c.re, t⟩, hsub ht, rfl, htF⟩

/-- The ray heights cannot hide an escaping interior strip value: the
native end limit and the open mapping theorem expose a nearby off-ray value. -/
theorem interior_re_le
    (u : C(ChordInterval × ChordInterval, ℂ)) (R : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, (u (chordStart, t)).re ≤ R)
    (hfinish : ∀ t, (u (chordFinish, t)).re ≤ R)
    (hbottom : ∀ s, R < (u (s, chordStart)).re → (u (s, chordStart)).im ∈ F)
    (htop : ∀ s, R < (u (s, chordFinish)).re → (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → R < (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z)
    (z : ℂ) (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    (complexStripMap u z).re ≤ R := by
  by_contra hn
  have hR : R < (complexStripMap u z).re := lt_of_not_ge hn
  let b : ChordInterval := ⟨1 / 2, by norm_num⟩
  have hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [b]
  have hend : u (chordFinish, b) ≠ complexStripMap u z := by
    intro he
    have hh := hfinish b
    rw [he] at hh
    exact (not_lt_of_ge hh) hR
  have hnhood := image_mem_nhds_of_interior_fiber u b hb hend ⟨z, hz, rfl⟩
    (fun w hw he ↦ hhol w hw (he ▸ hR))
  obtain ⟨w, hw, hre, him⟩ := exists_same_re_im_notMem F hnhood
  obtain ⟨p, rfl⟩ := hw
  have hh := re_le_of_im_notMem u R F hstart hfinish hbottom htop hhol p him
  rw [hre] at hh
  exact (not_lt_of_ge hh) hR

/-- A closed inequality on the finite open strip extends to the actual
compact square by continuity and the explicit native compactification. -/
theorem re_le_on_compactification
    (u : C(ChordInterval × ChordInterval, ℂ)) (R : ℝ)
    (h : ∀ z : ℂ, z.im ∈ Ioo (0 : ℝ) 1 → (complexStripMap u z).re ≤ R) :
    ∀ p, (u p).re ≤ R := by
  let g : ℝ × ℝ → ℂ := fun z ↦ u (chordParameter z.1, chordParameter z.2)
  have hg : Continuous g := u.continuous.comp
    (((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_fst).prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
  have hs : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ {z | (g z).re ≤ R} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    let c : ChordInterval := ⟨a, ha.1.le, ha.2.le⟩
    have hc : (c : ℝ) ∈ Ioo (0 : ℝ) 1 := ha
    have hh := h (⟨V4.finiteStripParameter a, b⟩ : ℂ) hb
    change (u (stripParameter (V4.finiteStripParameter c), chordParameter b)).re ≤ R at hh
    rw [V4.stripParameter_finiteStripParameter c hc] at hh
    change (u (projIcc 0 1 zero_le_one a, chordParameter b)).re ≤ R
    simpa only [projIcc_of_mem zero_le_one ⟨ha.1.le, ha.2.le⟩] using hh
  have hclosed : IsClosed {z | (g z).re ≤ R} :=
    isClosed_le (Complex.continuous_re.comp hg) continuous_const
  have hsub := closure_minimal hs hclosed
  rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hsub
  rintro ⟨a, b⟩
  have hh := hsub (show ((a : ℝ), (b : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
    ⟨a.property, b.property⟩)
  change (u (projIcc 0 1 zero_le_one a, projIcc 0 1 zero_le_one b)).re ≤ R at hh
  simpa only [projIcc_val] using hh

/-- Concrete horizontal-end confinement for the complete native strip,
including both compactified ends and the Lagrangian boundary. -/
theorem compactified_re_le
    (u : C(ChordInterval × ChordInterval, ℂ)) (R : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, (u (chordStart, t)).re ≤ R)
    (hfinish : ∀ t, (u (chordFinish, t)).re ≤ R)
    (hbottom : ∀ s, R < (u (s, chordStart)).re → (u (s, chordStart)).im ∈ F)
    (htop : ∀ s, R < (u (s, chordFinish)).re → (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → R < (complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, (u p).re ≤ R :=
  re_le_on_compactification u R (interior_re_le u R F hstart hfinish hbottom htop hhol)

/-- The same geometric confinement with ordinary complex differentiability;
existing Mathlib results provide analyticity on the open exterior region. -/
theorem compactified_re_le_of_differentiable
    (u : C(ChordInterval × ChordInterval, ℂ)) (R : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, (u (chordStart, t)).re ≤ R)
    (hfinish : ∀ t, (u (chordFinish, t)).re ≤ R)
    (hbottom : ∀ s, R < (u (s, chordStart)).re → (u (s, chordStart)).im ∈ F)
    (htop : ∀ s, R < (u (s, chordFinish)).re → (u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → R < (complexStripMap u z).re →
      DifferentiableAt ℂ (complexStripMap u) z) :
    ∀ p, (u p).re ≤ R := by
  apply compactified_re_le u R F hstart hfinish hbottom htop
  let U := Complex.im ⁻¹' Ioo (0 : ℝ) 1 ∩
    (fun z ↦ (complexStripMap u z).re) ⁻¹' Ioi R
  have hopen : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_im).inter
    (isOpen_Ioi.preimage (Complex.continuous_re.comp (continuous_complexStripMap u)))
  have hd : DifferentiableOn ℂ (complexStripMap u) U :=
    fun z hz ↦ (hhol z hz.1 hz.2).differentiableWithinAt
  exact fun z hz hR ↦ hd.analyticAt (hopen.mem_nhds ⟨hz, hR⟩)

end JainFirst.Pairwise.NativeHorizontalConfinement
