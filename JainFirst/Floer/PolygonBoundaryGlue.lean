module

public import JainFirst.Floer.Cards.ClassInvariant2Sides
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import all JainFirst.Floer.PolygonFilling
public import JainFirst.Floer.PolygonCapExtension

/-! The closed alternating side and chord arcs cover an expanded boundary. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem real_angles_eq_or_wrap {a x y : ℝ} (hx : x ∈ Icc a (a + 2 * Real.pi))
    (hy : y ∈ Icc a (a + 2 * Real.pi)) (h : Circle.exp x = Circle.exp y) :
    x = y ∨ (x = a ∧ y = a + 2 * Real.pi) ∨ (y = a ∧ x = a + 2 * Real.pi) := by
  by_cases h₁ : x = a
  · by_cases h₂ : y = a + 2 * Real.pi
    · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
    · apply Or.inl
      have ha : x < a + 2 * Real.pi := by rw [h₁]; linarith [Real.pi_pos]
      exact Circle.exp_injOn_Ico (a := a) (b := a + 2 * Real.pi) (by linarith) ⟨hx.1,ha⟩
        ⟨hy.1,lt_of_le_of_ne hy.2 h₂⟩ h
  · by_cases h₂ : y = a
    · by_cases h₃ : x = a + 2 * Real.pi
      · exact Or.inr (Or.inr ⟨h₂,h₃⟩)
      · apply Or.inl
        have ha : y < a + 2 * Real.pi := by rw [h₂]; linarith [Real.pi_pos]
        exact Circle.exp_injOn_Ico (a := a) (b := a + 2 * Real.pi) (by linarith) ⟨hx.1,lt_of_le_of_ne hx.2 h₃⟩ ⟨hy.1,ha⟩ h
    · apply Or.inl
      have hneg : Circle.exp (-x) = Circle.exp (-y) := by
        simp only [Circle.exp_neg, h]
      have h₃ := Circle.exp_injOn_Ico (a := -(a + 2 * Real.pi)) (b := -a) (by linarith)
        ⟨neg_le_neg hx.2, neg_lt_neg (lt_of_le_of_ne hx.1 (fun e ↦ h₁ e.symm))⟩
        ⟨neg_le_neg hy.2, neg_lt_neg (lt_of_le_of_ne hy.1 (fun e ↦ h₂ e.symm))⟩ hneg
      exact neg_injective h₃

/-- Paste a finite partition of the circle with matching values at each
junction. The real angles record the precise parametrization of every arc. -/
theorem exists_windingBoundary_of_angles {ι Y : Type} [Finite ι] [TopologicalSpace Y]
    (a b : ι → ℝ) (start : ℝ) (hpos : ∀ i, a i < b i)
    (hspan : ∀ i, start ≤ a i ∧ b i ≤ start + 2 * Real.pi)
    (hshort : ∀ i, b i - a i < 2 * Real.pi)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (cover : ∀ z : discBoundary, ∃ i t, boundaryArc (a i) (b i) t = z)
    (v : ι → C(ChordInterval, Y))
    (hend : ∀ i j, b i = a j → v i 1 = v j 0)
    (hwrap : ∀ i j, b i = start + 2 * Real.pi → a j = start → v i 1 = v j 0) :
    ∃ B : C(discBoundary,Y), ∀ i, B.comp (boundaryArc (a i) (b i)) = v i := by
  let θ (i : ι) (t : ChordInterval) := a i + (b i - a i) * (t : ℝ)
  have hθ (i : ι) (t : ChordInterval) : θ i t ∈ Icc (a i) (b i) := by
    constructor <;> dsimp [θ] <;> nlinarith [t.property.1,t.property.2,hpos i]
  have hIn (i : ι) (t : ChordInterval) : θ i t ∈ Icc start (start + 2 * Real.pi) :=
    ⟨(hspan i).1.trans (hθ i t).1, (hθ i t).2.trans (hspan i).2⟩
  have ht₀ {i : ι} {t : ChordInterval} (ht : θ i t = a i) : t = 0 := by
    apply Subtype.ext
    have hh : (b i - a i) * (t : ℝ) = 0 := by dsimp [θ] at ht; linarith
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hpos i).ne')
  have ht₁ {i : ι} {t : ChordInterval} (ht : θ i t = b i) : t = 1 := by
    apply Subtype.ext
    have hh : (b i - a i) * ((t : ℝ) - 1) = 0 := by dsimp [θ] at ht; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hpos i).ne'))
  have hmeet {i j : ι} {t u : ChordInterval} (hle : b i ≤ a j)
      (h : θ i t = θ j u) : v i t = v j u := by
    have hi : θ i t = b i := le_antisymm (hθ i t).2 (hle.trans (h.symm ▸ (hθ j u).1))
    have hj : θ j u = a j :=
      le_antisymm (h ▸ ((hθ i t).2.trans hle)) (hθ j u).1
    rw [ht₁ hi, ht₀ hj]
    exact hend i j (hi.symm.trans (h.trans hj))
  have hlast {i j : ι} {t u : ChordInterval} (hi : θ i t = start + 2 * Real.pi)
      (hj : θ j u = start) : v i t = v j u := by
    have hi' : b i = start + 2 * Real.pi := le_antisymm (hspan i).2 (hi ▸ (hθ i t).2)
    have hj' : a j = start := le_antisymm (hj ▸ (hθ j u).1) (hspan j).1
    rw [ht₁ (hi.trans hi'.symm), ht₀ (hj.trans hj'.symm)]
    exact hwrap i j hi' hj'
  apply exists_continuousMap_glue_arcs (fun i ↦ boundaryArc (a i) (b i)) v
    (fun i ↦ boundaryArc_injective (hpos i) (hshort i)) cover
  intro i j t u h
  have hh : Circle.exp (θ i t) = Circle.exp (θ j u) := by
    apply Subtype.ext
    simpa only [Circle.coe_exp, θ, boundaryArc, ContinuousMap.coe_mk] using congrArg Subtype.val h
  rcases real_angles_eq_or_wrap (hIn i t) (hIn j u) hh with hθeq | ⟨ht,hu⟩ | ⟨hu,ht⟩
  · by_cases hij : i = j
    · subst j
      exact congrArg (v i) (boundaryArc_injective (hpos i) (hshort i) h)
    · rcases hsep i j hij with hsep | hsep
      · exact hmeet hsep hθeq
      · exact (hmeet hsep hθeq.symm).symm
  · exact (hlast hu ht).symm
  · exact hlast ht hu

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}
  (Q : PolygonExpansion D)

private def sideStartAngle (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then Q.endAngle (Fin.last n) - 2 * Real.pi
  else Q.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem exists_boundaryArc_of_angle {a b θ : ℝ} (hab : a < b) (hθ : θ ∈ Icc a b) :
    ∃ t : ChordInterval, boundaryArc a b t = Circle.exp θ := by
  let r := (θ - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hθ.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hθ.2 _)⟩
  refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
  change Complex.exp (((a + (b - a) * r : ℝ) : ℂ) * Complex.I) = (Circle.exp θ : ℂ)
  rw [Circle.coe_exp]
  have h : a + (b - a) * r = θ := by
    dsimp [r]
    field_simp [hd.ne']
    ring
  rw [h]

/-- Each point of the expanded boundary lies on a closed labelled side or a closed chord arc. -/
theorem PolygonExpansion.sideOrEndArc_covers (z : discBoundary) :
    (∃ i t, Q.sideArc i t = z) ∨
      ∃ i t, boundaryArc (Q.beginAngle i) (Q.endAngle i) t = z := by
  classical
  let a := Q.endAngle (Fin.last n) - 2 * Real.pi
  let b := Q.endAngle (Fin.last n)
  have hturn : a + 2 * Real.pi = b := by dsimp [a,b]; ring
  have himg : Circle.exp '' Icc a b = (univ : Set Circle) := by
    rw [← hturn, Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
  have hz : z ∈ Circle.exp '' Icc a b := by rw [himg]; trivial
  obtain ⟨θ, hθ, rfl⟩ := hz
  let candidates := Finset.univ.filter (fun i : Fin (n + 1) ↦ θ ≤ Q.endAngle i)
  have hc : candidates.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.2⟩⟩
  let i := candidates.min' hc
  have he : θ ≤ Q.endAngle i := (Finset.mem_filter.mp (candidates.min'_mem hc)).2
  have hs : sideStartAngle Q i ≤ θ := by
    by_cases hi : i.val = 0
    · simpa only [sideStartAngle, ite_eq_left hi] using hθ.1
    · let j : Fin (n + 1) := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      have hji : j < i := by
        change i.val - 1 < i.val
        omega
      have hnot : j ∉ candidates := fun hj ↦ (not_le_of_gt hji) (candidates.min'_le j hj)
      have hlt : Q.endAngle j < θ := lt_of_not_ge fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simpa only [sideStartAngle, ite_eq_right hi] using hlt.le
  by_cases h : θ ≤ Q.beginAngle i
  · left
    obtain ⟨t, ht⟩ := exists_boundaryArc_of_angle (Q.sideArc_angleBounds i).1 ⟨hs,h⟩
    exact ⟨i,t,ht⟩
  · right
    obtain ⟨t, ht⟩ := exists_boundaryArc_of_angle (Q.angleRange i).2.1 ⟨(lt_of_not_ge h).le,he⟩
    exact ⟨i,t,ht⟩

/-- Glue the chosen sections of the labelled sides and the forward/reversed
chord arcs of an expanded polygon with exact corner values. -/
theorem PolygonExpansion.exists_windingBoundary {Y : Type} [TopologicalSpace Y]
    (sides ends : Fin (n + 1) → C(ChordInterval, Y))
    (hside : ∀ i, sides i 1 = ends i 0)
    (hend : ∀ i, ends ((finRotate (n + 1)).symm i) 1 = sides i 0) :
    ∃ B : C(discBoundary,Y), (∀ i, B.comp (Q.sideArc i) = sides i) ∧
      ∀ i, B.comp (boundaryArc (Q.beginAngle i) (Q.endAngle i)) = ends i := by
  let ι := Fin (n + 1) × Bool
  let lo (i : ι) := if i.2 then Q.beginAngle i.1 else sideStartAngle Q i.1
  let hi (i : ι) := if i.2 then Q.endAngle i.1 else Q.beginAngle i.1
  let v (i : ι) := if i.2 then ends i.1 else sides i.1
  let l := Fin.last n
  let a := Q.endAngle l - 2 * Real.pi
  have ha : a < 0 := sub_neg.mpr (Q.angleRange l).2.2
  have hb : a + 2 * Real.pi = Q.endAngle l := by dsimp [a]; ring
  have hbg (i : Fin (n + 1)) := (Q.angleRange i).1
  have hle (i : Fin (n + 1)) := (Q.angleRange i).2.1
  have hbmono : StrictMono Q.beginAngle := fun i j hij ↦ (hle i).trans (Q.ordered _ _ hij)
  have hemono : StrictMono Q.endAngle := fun i j hij ↦ (Q.ordered _ _ hij).trans (hle j)
  have hbn (i j : Fin (n + 1)) : Q.beginAngle i ≠ Q.endAngle j := by
    rcases lt_or_ge j i with hj | hj
    · exact (Q.ordered _ _ hj).ne'
    · exact ((hbmono.monotone hj).trans_lt (hle j)).ne
  have hpred {i : Fin (n + 1)} (hn : i ≠ 0) :
      sideStartAngle Q i = Q.endAngle ((finRotate (n + 1)).symm i) := by
    have hh : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hn
    simp only [sideStartAngle, ite_eq_right hh]
    congr 1
    apply Fin.ext
    exact (coe_finRotate_symm_of_ne_zero hn).symm
  have hbefore {i j : ι} (h : i.1 < j.1) : hi i ≤ lo j := by
    have hj : j.1 ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
    have hji : i.1 ≤ (finRotate (n + 1)).symm j.1 := by
      have hh := coe_finRotate_symm_of_ne_zero hj
      change i.1.val ≤ ((finRotate (n + 1)).symm j.1).val
      rw [hh]
      change i.1.val < j.1.val at h
      omega
    have hl : hi i ≤ Q.endAngle i.1 := by
      cases hi' : i.2 <;> simp [hi, hi', (hle i.1).le]
    have hr : Q.endAngle ((finRotate (n + 1)).symm j.1) ≤ lo j := by
      cases hj' : j.2
      · simpa [lo,hj'] using (hpred hj).ge
      · have hb := (Q.sideArc_angleBounds j.1).1.le
        change sideStartAngle Q j.1 ≤ Q.beginAngle j.1 at hb
        simpa [lo,hj', hpred hj] using hb
    exact hl.trans ((hemono.monotone hji).trans hr)
  have hpos (i : ι) : lo i < hi i := by
    cases hi' : i.2
    · have h := (Q.sideArc_angleBounds i.1).1
      change sideStartAngle Q i.1 < Q.beginAngle i.1 at h
      simpa [lo,hi,hi'] using h
    · simpa [lo,hi,hi'] using hle i.1
  have hshort (i : ι) : hi i - lo i < 2 * Real.pi := by
    cases hi' : i.2
    · have h := (Q.sideArc_angleBounds i.1).2
      change Q.beginAngle i.1 - sideStartAngle Q i.1 < 2 * Real.pi at h
      simpa [lo,hi,hi'] using h
    · simp [lo,hi,hi']
      linarith [(Q.angleRange i.1).2.2, hbg i.1]
  have hspan (i : ι) : a ≤ lo i ∧ hi i ≤ a + 2 * Real.pi := by
    rw [hb]
    have he := hemono.monotone (Fin.le_last i.1)
    cases hi' : i.2
    · simp [lo,hi,hi']
      refine ⟨?_, (hle i.1).le.trans he⟩
      by_cases h : i.1 = 0
      · simp [sideStartAngle, h, a, l]
      · rw [hpred h]
        exact ha.le.trans ((hbg _).trans (hle _).le)
    · simpa only [lo,hi,hi',↓reduceIte] using And.intro (ha.le.trans (hbg i.1)) he
  have hsep (i j : ι) (hne : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact Or.inl (hbefore h)
    · have hbit : i.2 ≠ j.2 := fun h₂ ↦ hne (Prod.ext h h₂)
      cases h₁ : i.2 <;> cases h₂ : j.2
      · exact False.elim (hbit (h₁.trans h₂.symm))
      · exact Or.inl (by simp [hi,lo,h₁,h₂,h])
      · exact Or.inr (by simp [hi,lo,h₁,h₂,h])
      · exact False.elim (hbit (h₁.trans h₂.symm))
    · exact Or.inr (hbefore h)
  have hcover (z : discBoundary) : ∃ i : ι, ∃ t, boundaryArc (lo i) (hi i) t = z := by
    rcases Q.sideOrEndArc_covers z with ⟨i,t,h⟩ | ⟨i,t,h⟩
    · exact ⟨(i,false),t,h⟩
    · exact ⟨(i,true),t,h⟩
  have hmeet (i j : ι) (h : hi i = lo j) : v i 1 = v j 0 := by
    cases h₁ : i.2 <;> cases h₂ : j.2
    · simp [hi,lo,h₁,h₂] at h
      by_cases hz : j.1 = 0
      · have : Q.beginAngle i.1 = a := by simpa [sideStartAngle, hz,a,l] using h
        linarith [hbg i.1]
      · rw [hpred hz] at h
        exact False.elim (hbn _ _ h)
    · simp [hi,lo,h₁,h₂] at h
      simpa [v,h₁,h₂,hbmono.injective h] using hside j.1
    · simp [hi,lo,h₁,h₂] at h
      by_cases hz : j.1 = 0
      · have : Q.endAngle i.1 = a := by simpa [sideStartAngle, hz,a,l] using h
        linarith [hbg i.1, hle i.1]
      · rw [hpred hz] at h
        simpa [v,h₁,h₂,hemono.injective h] using hend j.1
    · exact False.elim (hbn j.1 i.1 (by simpa [hi,lo,h₁,h₂] using h.symm))
  have hwrap (i j : ι) (h₁ : hi i = a + 2 * Real.pi) (h₂ : lo j = a) : v i 1 = v j 0 := by
    rw [hb] at h₁
    have hi₀ : i.2 = true := by
      cases he : i.2
      · exact False.elim (hbn i.1 l (by simpa [hi,he] using h₁))
      · rfl
    have hj₀ : j.2 = false := by
      cases he : j.2
      · rfl
      · have : Q.beginAngle j.1 = a := by simpa [lo,he] using h₂
        linarith [hbg j.1]
    have hn₁ : i.1 = l := hemono.injective (by simpa [hi,hi₀] using h₁)
    have hn₂ : j.1 = 0 := by
      by_contra hn
      have he : Q.endAngle ((finRotate (n + 1)).symm j.1) = a := by
        simpa [lo,hj₀,hpred hn] using h₂
      linarith [hbg ((finRotate (n + 1)).symm j.1), hle ((finRotate (n + 1)).symm j.1)]
    have hrot : (finRotate (n + 1)).symm 0 = l :=
      (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    simpa [v,hi₀,hj₀,hn₁,hn₂,hrot] using hend 0
  obtain ⟨B,hB⟩ := exists_windingBoundary_of_angles lo hi a hpos hspan hshort hsep hcover v hmeet hwrap
  refine ⟨B,fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa [lo,hi,v,PolygonExpansion.sideArc,sideStartAngle] using hB (i,false)
  · simpa [lo,hi,v] using hB (i,true)

end JainFirst.Floer
