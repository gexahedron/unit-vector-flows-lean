module

public import JainFirst.Floer.Cards.ClassInvariantExtension
public import JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.PolygonFilling
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Attaching the limiting interval of a uniformly convergent end

The logarithmic length `-log x` identifies the positive half-strip with a square minus
one edge. Uniform convergence along the strip, together with continuity of the limiting
path, gives continuity on the whole square, including its two new corners.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- Add the limiting edge to a uniformly convergent family using logarithmic length. -/
def attachUniformEnd {Y : Type*} (F : ℝ → ChordInterval → Y)
    (f : ChordInterval → Y) (p : ChordInterval × ChordInterval) : Y :=
  if p.1 = 0 then f p.2 else F (-Real.log (p.1 : ℝ)) p.2

/-- Uniform convergence and joint continuity of a positive end give a continuous map on
the closed square. This includes both endpoints of the added limiting interval. -/
theorem continuous_attachUniformEnd {Y : Type*} [MetricSpace Y]
    {F : ℝ → ChordInterval → Y} {f : C(ChordInterval, Y)}
    (hF : ContinuousOn (fun p : ℝ × ChordInterval ↦ F p.1 p.2) (Ici 0 ×ˢ univ))
    (hlim : TendstoUniformlyOn F f atTop univ) :
    Continuous (attachUniformEnd F f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = 0
  · let l := 𝓝[{q : ChordInterval × ChordInterval | q.1 ≠ 0}] p
    have hx : Tendsto (fun q : ChordInterval × ChordInterval ↦ (q.1 : ℝ)) l
        (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hzero : (p.1 : ℝ) = 0 := congrArg Subtype.val hp
        have hv : Tendsto (fun q : ChordInterval × ChordInterval ↦ (q.1 : ℝ))
            l (𝓝 (p.1 : ℝ)) :=
          ((continuous_subtype_val.comp continuous_fst).tendsto p).mono_left
            nhdsWithin_le_nhds
        rwa [hzero] at hv
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact lt_of_le_of_ne q.1.property.1 (fun he ↦ hq (Subtype.ext he.symm))
    have hs : Tendsto (fun q : ChordInterval × ChordInterval ↦ -Real.log (q.1 : ℝ))
        l atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hx)
    have hu : TendstoUniformlyOn
        (fun q (t : ChordInterval) ↦ F (-Real.log (q.1 : ℝ)) t) f l univ := by
      rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
      intro ε hε
      exact hs.eventually (hlim ε hε)
    have ht : Tendsto (fun q : ChordInterval × ChordInterval ↦ q.2) l
        (𝓝[univ] p.2) := by
      rw [nhdsWithin_univ]
      exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hr := hu.tendsto_comp f.continuous.continuousAt.continuousWithinAt ht
    have hl := (f.continuous.comp continuous_snd).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[{q : ChordInterval × ChordInterval | q.1 = 0}] p ≤ 𝓝 p)
    have hc := Filter.Tendsto.if_nhdsWithin (s := univ)
      (by simpa only [univ_inter, Function.comp_def] using hl)
      (by simpa only [l, univ_inter, Function.comp_def] using hr)
    change Tendsto (fun q : ChordInterval × ChordInterval ↦
      if q.1 = 0 then f q.2 else F (-Real.log (q.1 : ℝ)) q.2) (𝓝 p) (𝓝 _)
    rw [show attachUniformEnd F f p = f p.2 by simp [attachUniformEnd, hp]]
    simpa only [nhdsWithin_univ, Function.comp_def] using hc
  · have hreal : (p.1 : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
    have hc : ContinuousAt
        (fun q : ChordInterval × ChordInterval ↦ (-Real.log (q.1 : ℝ), q.2)) p :=
      ((Real.continuousAt_log hreal).comp (f := fun q : ChordInterval × ChordInterval ↦ (q.1 : ℝ))
        (show ContinuousAt (fun q : ChordInterval × ChordInterval ↦ (q.1 : ℝ)) p from
          (continuous_subtype_val.comp continuous_fst).continuousAt)).neg.prodMk
          continuous_snd.continuousAt
    have hpos (q : ChordInterval × ChordInterval) :
        (-Real.log (q.1 : ℝ), q.2) ∈ Ici (0 : ℝ) ×ˢ univ :=
      ⟨neg_nonneg.mpr (Real.log_nonpos q.1.property.1 q.1.property.2), mem_univ _⟩
    have hcomp : ContinuousAt
        (fun q : ChordInterval × ChordInterval ↦ F (-Real.log (q.1 : ℝ)) q.2) p := by
      rw [← continuousWithinAt_univ]
      exact (hF _ (hpos p)).comp
        (f := fun q : ChordInterval × ChordInterval ↦ (-Real.log (q.1 : ℝ), q.2))
        hc.continuousWithinAt (fun q _ ↦ hpos q)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hp] with q hq
    have hq' : q.1 ≠ 0 := hq
    simp only [attachUniformEnd, hq', ↓reduceIte]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

/-- The limiting interval of an expansion, read in its counterclockwise parameter. -/
def PolygonExpansion.endBoundary (P : PolygonExpansion D) (i : Fin (n + 1)) :
    C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (P.beginAngle i) (P.endAngle i))

/-- Reflection of the time interval used to rectify the output end. -/
def reflectedChordParameter (t : ChordInterval) : ChordInterval :=
  ⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- Reflection of the time interval is continuous. -/
theorem continuous_reflectedChordParameter : Continuous reflectedChordParameter :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Reflecting the time parameter twice gives the original parameter. -/
@[simp] theorem reflectedChordParameter_involutive (t : ChordInterval) :
    reflectedChordParameter (reflectedChordParameter t) = t := by
  apply Subtype.ext
  simp [reflectedChordParameter]

namespace StripLikeEnd

variable {i : Fin (n + 1)}

/-- Read either end chart in positive length and counterclockwise end parameter. -/
def positivePoint (a : StripLikeEnd d i) (s : ℝ) (t : ChordInterval) : ℂ :=
  a.toFun (if i = 0 then -s else s, if i = 0 then 1 - (t : ℝ) else (t : ℝ))

/-- Positive coordinates of an actual end chart belong to the punctured source. -/
theorem positivePoint_mem_surface (a : StripLikeEnd d i) {s : ℝ} (hs : 0 ≤ s)
    (t : ChordInterval) : a.positivePoint s t ∈ d.surface := by
  apply a.mapsTo_surface
  by_cases hi : i = 0
  · simp only [endHalfStrip, hi, decide_true, ↓reduceIte]
    exact ⟨neg_nonpos.mpr hs, by constructor <;> linarith [t.property.1, t.property.2]⟩
  · simpa only [endHalfStrip, hi, decide_false, Bool.false_eq_true, ↓reduceIte] using
      (show (s, (t : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 ∈ Icc (0 : ℝ) 1} from
        ⟨hs, t.property⟩)

/-- The normalized end chart is jointly continuous, including both strip edges. -/
theorem continuousOn_positivePoint (a : StripLikeEnd d i) :
    ContinuousOn (fun p : ℝ × ChordInterval ↦ a.positivePoint p.1 p.2) (Ici 0 ×ˢ univ) := by
  have hc : Continuous (fun p : ℝ × ChordInterval ↦
      (if i = 0 then -p.1 else p.1, if i = 0 then 1 - (p.2 : ℝ) else (p.2 : ℝ))) := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
  exact a.smooth.continuousOn.comp hc.continuousOn (fun p hp ↦ by
    by_cases hi : i = 0
    · simp only [endHalfStrip, hi, decide_true, ↓reduceIte]
      exact ⟨neg_nonpos.mpr hp.1,
        by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩
    · simpa only [endHalfStrip, hi, decide_false, Bool.false_eq_true, ↓reduceIte] using
        (show (p.1, (p.2 : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 ∈ Icc (0 : ℝ) 1} from
          ⟨hp.1, p.2.property⟩))

end StripLikeEnd

namespace PolygonExpansion

/-- The expanded source along a rectified end, with the limiting path as a default value
outside the source. Only nonnegative length is used in the collar. -/
def positiveEndMap (P : PolygonExpansion D) (i : Fin (n + 1))
    (s : ℝ) (t : ChordInterval) : closedDisc := by
  classical
  exact if h : (D.endChart i).positivePoint s t ∈ d.surface then P.embed ⟨_, h⟩
    else P.endBoundary i t

/-- At nonnegative length, the expanded end map is its actual embedded source point. -/
theorem positiveEndMap_eq (P : PolygonExpansion D) (i : Fin (n + 1))
    {s : ℝ} (hs : 0 ≤ s) (t : ChordInterval) :
    P.positiveEndMap i s t =
      P.embed ⟨(D.endChart i).positivePoint s t,
        (D.endChart i).positivePoint_mem_surface hs t⟩ := by
  simp only [positiveEndMap, dite_eq_left ((D.endChart i).positivePoint_mem_surface hs t)]

/-- The expanded end map is jointly continuous on its closed positive half-strip. -/
theorem continuousOn_positiveEndMap (P : PolygonExpansion D) (i : Fin (n + 1)) :
    ContinuousOn (fun p : ℝ × ChordInterval ↦ P.positiveEndMap i p.1 p.2)
      (Ici 0 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let v : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) → d.surface :=
    fun p ↦ ⟨(D.endChart i).positivePoint p.val.1 p.val.2,
      (D.endChart i).positivePoint_mem_surface p.property.1 p.val.2⟩
  have hv : Continuous v :=
    ((D.endChart i).continuousOn_positivePoint.comp_continuous
      continuous_subtype_val (fun p ↦ p.property)).subtype_mk _
  have heq : (fun p : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) ↦
      P.positiveEndMap i p.val.1 p.val.2) = P.embed ∘ v := by
    funext p
    exact P.positiveEndMap_eq i p.property.1 p.val.2
  change Continuous (fun p : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) ↦
    P.positiveEndMap i p.val.1 p.val.2)
  rw [heq]
  exact P.embed.continuous.comp hv

/-- Every expanded end converges uniformly to its counterclockwise limiting interval
after rectifying the output. -/
theorem tendstoUniformlyOn_positiveEndMap (P : PolygonExpansion D) (i : Fin (n + 1)) :
    TendstoUniformlyOn (P.positiveEndMap i) (P.endBoundary i) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := Metric.tendstoUniformlyOn_iff.mp (P.endLimit i) ε hε
  by_cases hi : i = 0
  · rw [show endFilter (decide (i = 0)) = atBot by simp [endFilter, hi]] at hlim
    have hn := tendsto_neg_atTop_atBot.eventually hlim
    filter_upwards [hn, eventually_ge_atTop (0 : ℝ)] with s hs hpos t _
    have hh := hs (reflectedChordParameter t) (mem_univ _)
    have hmem := (D.endChart i).positivePoint_mem_surface hpos t
    have href : chordParameter (1 - (reflectedChordParameter t : ℝ)) = t := by
      apply Subtype.ext
      simp [reflectedChordParameter, projIcc_of_mem zero_le_one t.property]
    rw [P.positiveEndMap_eq i hpos t]
    have hmem' : (D.endChart i).toFun (-s, (reflectedChordParameter t : ℝ)) ∈ d.surface :=
      by simpa only [StripLikeEnd.positivePoint, hi, ↓reduceIte,
        reflectedChordParameter, Subtype.coe_mk] using hmem
    rw [dite_eq_left hmem'] at hh
    simp only [hi, ↓reduceIte] at hh
    rw [href] at hh
    simpa only [hi, ↓reduceIte, StripLikeEnd.positivePoint, reflectedChordParameter,
      Subtype.coe_mk, endBoundary, ContinuousMap.comp_apply, boundaryInclusion,
      ContinuousMap.coe_mk, Subtype.dist_eq] using hh
  · rw [show endFilter (decide (i = 0)) = atTop by simp [endFilter, hi]] at hlim
    filter_upwards [hlim, eventually_ge_atTop (0 : ℝ)] with s hs hpos t _
    have hh := hs t (mem_univ _)
    have hmem := (D.endChart i).positivePoint_mem_surface hpos t
    rw [P.positiveEndMap_eq i hpos t]
    have hmem' : (D.endChart i).toFun (s, (t : ℝ)) ∈ d.surface :=
      by simpa only [StripLikeEnd.positivePoint, hi, ↓reduceIte] using hmem
    rw [dite_eq_left hmem'] at hh
    simpa only [hi, ↓reduceIte, StripLikeEnd.positivePoint, endBoundary,
      ContinuousMap.comp_apply, boundaryInclusion, ContinuousMap.coe_mk, Subtype.dist_eq] using hh

/-- The closed square collar of an actual expanded end. Its zero edge is the end interval. -/
def endCollar (P : PolygonExpansion D) (i : Fin (n + 1)) :
    C(ChordInterval × ChordInterval, closedDisc) :=
  ⟨attachUniformEnd (P.positiveEndMap i) (P.endBoundary i),
    continuous_attachUniformEnd (P.continuousOn_positiveEndMap i)
      (P.tendstoUniformlyOn_positiveEndMap i)⟩

/-- The added edge of an expanded end collar has exactly the normalized end parameter. -/
@[simp] theorem endCollar_zero (P : PolygonExpansion D) (i : Fin (n + 1))
    (t : ChordInterval) : P.endCollar i (0, t) = P.endBoundary i t := by
  simp [endCollar, attachUniformEnd]

/-- Every point off the added edge of an end collar is the actual embedded chart point. -/
theorem endCollar_of_ne (P : PolygonExpansion D) (i : Fin (n + 1))
    {x : ChordInterval} (hx : x ≠ 0) (t : ChordInterval) :
    P.endCollar i (x, t) = P.embed ⟨(D.endChart i).positivePoint (-Real.log (x : ℝ)) t,
      (D.endChart i).positivePoint_mem_surface
        (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) t⟩ := by
  simp only [endCollar, ContinuousMap.coe_mk, attachUniformEnd, hx, ↓reduceIte]
  exact P.positiveEndMap_eq i
    (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) t

end PolygonExpansion

end JainFirst.Floer
