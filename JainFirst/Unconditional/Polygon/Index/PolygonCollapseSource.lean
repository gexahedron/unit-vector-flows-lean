module

public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSourceBase
import Mathlib.Topology.Piecewise
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.PolygonFilling

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps

section OriginalCollar

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

local notation "Square" => (ChordInterval × ChordInterval)

private theorem positivePoint_tendsto_puncture {i : Fin (n + 1)} (a : StripLikeEnd d i) :
    TendstoUniformlyOn a.positivePoint (fun _ ↦ d.puncture i) atTop univ := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have he := Metric.tendstoUniformlyOn_iff.mp a.tendsTo_puncture ε hε
  by_cases hi : i = 0
  · simp only [hi, decide_true, endFilter, ite_true] at he
    filter_upwards [tendsto_neg_atTop_atBot.eventually he] with s hs t _
    have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
    simpa only [StripLikeEnd.positivePoint, hi, ↓reduceIte] using hs _ ht
  · simp only [hi, decide_false, endFilter, Bool.false_eq_true, ite_false] at he
    filter_upwards [he] with s hs t _
    simpa only [StripLikeEnd.positivePoint, hi, ↓reduceIte] using hs _ t.property

/-- The actual closed finite-end chart on the original disc collapses the
limiting interval back to its puncture. -/
def originalEndCollar {i : Fin (n + 1)} (a : StripLikeEnd d i) : C(Square, closedDisc) := by
  let f := attachUniformEnd a.positivePoint (ContinuousMap.const ChordInterval (d.puncture i))
  have hc : Continuous f := continuous_attachUniformEnd a.continuousOn_positivePoint
    (positivePoint_tendsto_puncture a)
  have hc' (q : Square) : f q ∈ closedDisc := by
    by_cases h : q.1 = 0
    · simpa only [f, attachUniformEnd, h, ↓reduceIte, ContinuousMap.const_apply] using
        (sphere_subset_closedBall (d.puncture_mem_discBoundary i))
    · simpa only [f, attachUniformEnd, h, ↓reduceIte] using
        (a.positivePoint_mem_surface (neg_nonneg.mpr (Real.log_nonpos q.1.property.1 q.1.property.2)) q.2).1
  exact ⟨fun q ↦ ⟨f q, hc' q⟩, hc.subtype_mk _⟩

@[simp] theorem originalEndCollar_zero {i : Fin (n + 1)} (a : StripLikeEnd d i) (t : ChordInterval) :
    (originalEndCollar a (0,t) : ℂ) = d.puncture i := by
  simp [originalEndCollar, attachUniformEnd]

theorem originalEndCollar_of_ne {i : Fin (n + 1)} (a : StripLikeEnd d i) {r : ChordInterval}
    (hr : r ≠ 0) (t : ChordInterval) :
    (originalEndCollar a (r,t) : ℂ) = a.positivePoint (-Real.log (r : ℝ)) t := by
  simp [originalEndCollar, attachUniformEnd, hr]

/-- Coordinates of a normalized collar point in the original end chart. -/
@[expose] def collarStripPoint (i : Fin (n + 1)) (q : Square) : ℝ × ℝ :=
  (if i = 0 then Real.log (q.1 : ℝ) else -Real.log (q.1 : ℝ),
    if i = 0 then 1 - (q.2 : ℝ) else (q.2 : ℝ))

theorem collarStripPoint_mem (i : Fin (n + 1)) (q : Square) :
    collarStripPoint i q ∈ endHalfStrip (decide (i = 0)) := by
  have hlog := Real.log_nonpos q.1.property.1 q.1.property.2
  by_cases hi : i = 0
  · simpa [collarStripPoint, hi, endHalfStrip] using
      And.intro hlog (show 1 - (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [q.2.property.2], by linarith [q.2.property.1]⟩)
  · simpa [collarStripPoint, hi, endHalfStrip] using
      (show 0 ≤ -Real.log (q.1 : ℝ) ∧ 0 ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 from
        ⟨neg_nonneg.mpr hlog, q.2.property.1, q.2.property.2⟩)

private theorem collarStripPoint_injOn (i : Fin (n + 1)) :
    InjOn (collarStripPoint i) {q : Square | q.1 ≠ 0} := by
  intro q hq p hp h
  have hq' : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.property.1 (fun h ↦ hq (Subtype.ext h.symm))
  have hp' : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.property.1 (fun h ↦ hp (Subtype.ext h.symm))
  apply Prod.ext
  · apply Subtype.ext
    have hl := congrArg Prod.fst h
    have he : Real.log (q.1 : ℝ) = Real.log (p.1 : ℝ) := by
      by_cases hi : i = 0 <;> simpa [collarStripPoint, hi] using hl
    exact (Real.exp_log hq').symm.trans ((congrArg Real.exp he).trans (Real.exp_log hp'))
  · apply Subtype.ext
    have ht := congrArg Prod.snd h
    by_cases hi : i = 0 <;> simpa [collarStripPoint, hi] using ht

theorem originalEndCollar_eq_chart {i : Fin (n + 1)} (a : StripLikeEnd d i)
    {q : Square} (hq : q.1 ≠ 0) :
    (originalEndCollar a q : ℂ) = a.toFun (collarStripPoint i q) := by
  rcases q with ⟨r,t⟩
  rw [originalEndCollar_of_ne a hq]
  simp [StripLikeEnd.positivePoint, collarStripPoint]

private theorem originalEndCollar_injOn {i : Fin (n + 1)} (a : StripLikeEnd d i) :
    InjOn (originalEndCollar a) {q : Square | q.1 ≠ 0} := by
  intro p hp q hq h
  apply collarStripPoint_injOn i hp hq
  apply a.inj (collarStripPoint_mem i p) (collarStripPoint_mem i q)
  rw [← originalEndCollar_eq_chart a hp, ← originalEndCollar_eq_chart a hq, h]

theorem exists_originalEndCollar_eq {i : Fin (n + 1)} (a : StripLikeEnd d i)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    ∃ p : Square, p.1 ≠ 0 ∧ (originalEndCollar a p : ℂ) = a.toFun q := by
  let s := if i = 0 then -q.1 else q.1
  have hs : 0 ≤ s := by
    by_cases hi : i = 0 <;> simpa [s, hi, endHalfStrip] using hq.1
  let t : ChordInterval := if i = 0 then reflectedChordParameter ⟨q.2, hq.2⟩ else ⟨q.2, hq.2⟩
  let r : ChordInterval := ⟨Real.exp (-s), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  have hr : r ≠ 0 := fun h ↦ Real.exp_ne_zero _ (congrArg Subtype.val h)
  refine ⟨(r,t), hr, ?_⟩
  rw [originalEndCollar_of_ne a hr]
  apply congrArg a.toFun
  by_cases hi : i = 0 <;>
    simp [hi, r, Real.log_exp, s, t, reflectedChordParameter]

/-- A map on the original closed disc is obtained by compatible maps on
its compact core and finite collars. Each original puncture has a single value. -/
theorem exists_originalDiscMap_of_collars (D : PolygonData d form)
    {Y : Type} [TopologicalSpace Y] {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ d.surface)
    (hcover : ∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i q,
      q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ))
    (f : C(K, Y)) (g : Fin (n + 1) → C(Square, Y))
    (hzero : ∀ i t, g i (0,t) = g i (0,0))
    (hglue : ∀ (z : K) i (q : Square), (originalEndCollar (D.endChart i) q : ℂ) = (z : ℂ) →
      g i q = f z) :
    ∃ F : C(closedDisc, Y),
      (∀ z : K, F ⟨z, (hKs z.property).1⟩ = f z) ∧
      ∀ i q, F (originalEndCollar (D.endChart i) q) = g i q := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Pieces := K ⊕ Σ i : Fin (n + 1), Square
  let core : C(K, closedDisc) :=
    ⟨fun z ↦ ⟨z, (hKs z.property).1⟩, continuous_subtype_val.subtype_mk _⟩
  let source : C(Pieces, closedDisc) := ⟨Sum.elim core (fun p ↦ originalEndCollar (D.endChart p.1) p.2),
    continuous_sum_dom.mpr ⟨core.continuous, (ContinuousMap.sigma (fun i ↦ originalEndCollar (D.endChart i))).continuous⟩⟩
  let target : C(Pieces, Y) := ⟨Sum.elim f (fun p ↦ g p.1 p.2),
    continuous_sum_dom.mpr ⟨f.continuous, (ContinuousMap.sigma g).continuous⟩⟩
  have hsource : Surjective source := by
    intro z
    by_cases hz : (z : ℂ) ∈ d.surface
    · rcases hcover ⟨z, hz⟩ with h | ⟨i,q,hq,heq⟩
      · exact ⟨Sum.inl ⟨z,h⟩, Subtype.ext rfl⟩
      · obtain ⟨p,hp,h⟩ := exists_originalEndCollar_eq (D.endChart i) hq
        exact ⟨Sum.inr ⟨i,p⟩, Subtype.ext (h.trans heq)⟩
    · have hp : (z : ℂ) ∈ range d.puncture := not_not.mp (fun h ↦ hz ⟨z.property, h⟩)
      obtain ⟨i,hi⟩ := hp
      exact ⟨Sum.inr ⟨i,(0,0)⟩, Subtype.ext ((originalEndCollar_zero (D.endChart i) 0).trans hi)⟩
  have hquot : IsQuotientMap source := source.continuous.isClosedMap.isQuotientMap source.continuous hsource
  have hfactor : FactorsThrough target source := by
    rintro (z | ⟨i,p⟩) (w | ⟨j,q⟩) h
    · have hev : (z : ℂ) = (w : ℂ) := congrArg (fun q : closedDisc ↦ (q : ℂ)) h
      exact congrArg f (Subtype.ext hev)
    · exact (hglue z j q (congrArg Subtype.val h.symm)).symm
    · exact hglue w i p (congrArg Subtype.val h)
    change originalEndCollar (D.endChart i) p = originalEndCollar (D.endChart j) q at h
    by_cases hp : p.1 = 0
    · have hp' : (originalEndCollar (D.endChart i) p : ℂ) = d.puncture i := by
        change (originalEndCollar (D.endChart i) (p.1,p.2) : ℂ) = _
        rw [hp, originalEndCollar_zero]
      by_cases hq : q.1 = 0
      · have hq' : (originalEndCollar (D.endChart j) q : ℂ) = d.puncture j := by
          change (originalEndCollar (D.endChart j) (q.1,q.2) : ℂ) = _
          rw [hq, originalEndCollar_zero]
        have hij := Floer.V4.polygonDomain_puncture_injective d
          (hp'.symm.trans ((congrArg Subtype.val h).trans hq'))
        subst j
        change g i (p.1,p.2) = g i (q.1,q.2)
        rw [hp, hq]
        exact (hzero i p.2).trans (hzero i q.2).symm
      · have hmem := (D.endChart j).mapsTo_surface (collarStripPoint_mem j q)
        rw [← originalEndCollar_eq_chart (D.endChart j) hq, ← h, hp'] at hmem
        exact (hmem.2 (mem_range_self i)).elim
    · by_cases hq : q.1 = 0
      · have hq' : (originalEndCollar (D.endChart j) q : ℂ) = d.puncture j := by
          change (originalEndCollar (D.endChart j) (q.1,q.2) : ℂ) = _
          rw [hq, originalEndCollar_zero]
        have hmem := (D.endChart i).mapsTo_surface (collarStripPoint_mem i p)
        rw [← originalEndCollar_eq_chart (D.endChart i) hp, h, hq'] at hmem
        exact (hmem.2 (mem_range_self j)).elim
      · by_cases hij : i = j
        · subst j
          exact congrArg (g i) (originalEndCollar_injOn _ hp hq h)
        · have hf := (Set.disjoint_left.mp (D.separatedEnds hij))
          exact (hf (a := (originalEndCollar (D.endChart i) p : ℂ))
            ⟨_, collarStripPoint_mem i p, (originalEndCollar_eq_chart (D.endChart i) hp).symm⟩
            ⟨_, collarStripPoint_mem j q, (originalEndCollar_eq_chart (D.endChart j) hq).symm.trans
              (congrArg Subtype.val h.symm)⟩).elim
  let F := hquot.lift target hfactor
  have h (x : Pieces) : F (source x) = target x := congrArg (fun q : C(Pieces, Y) ↦ q x)
    (hquot.lift_comp target hfactor)
  exact ⟨F, fun z ↦ h (Sum.inl z), fun i q ↦ h (Sum.inr ⟨i,q⟩)⟩

end OriginalCollar


section CappedSource

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form)

local notation "Square" => (ChordInterval × ChordInterval)

theorem collapsedCollarRadius_le (b l : ℝ) (r : ChordInterval) :
    (collapsedCollarRadius b l r : ℝ) ≤ (r : ℝ) := by
  change (chordParameter (min (r : ℝ) (b * ((r : ℝ) - l) / (b - l))) : ℝ) ≤ _
  simp only [Set.coe_projIcc]
  exact (max_le_iff).2 ⟨r.property.1, (min_le_right _ _).trans (min_le_left _ _)⟩

theorem collarBoundary_time_end {i : Fin (n + 1)} (a : StripLikeEnd d i)
    {q : Square} (hr : q.1 ≠ 0) (hr' : (q.1 : ℝ) < 1)
    (hb : (originalEndCollar a q : ℂ) ∈ discBoundary) : q.2 = 0 ∨ q.2 = 1 := by
  by_contra ht
  rw [not_or] at ht
  have h0 : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.property.1 (fun h ↦ hr (Subtype.ext h.symm))
  have hs : Real.log (q.1 : ℝ) < 0 := Real.log_neg h0 hr'
  have h0' : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 (fun h ↦ ht.1 (Subtype.ext h.symm))
  have h1' : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.property.2 (fun h ↦ ht.2 (Subtype.ext h))
  have hI : collarStripPoint i q ∈ interior (endHalfStrip (decide (i = 0))) := by
    by_cases hi : i = 0
    · have he : endHalfStrip (decide (i = 0)) = Iic (0 : ℝ) ×ˢ Icc 0 1 := by
        ext p; simp [hi, endHalfStrip]
      rw [he, interior_prod_eq, interior_Iic, interior_Icc]
      simpa [collarStripPoint, hi] using
        (show (Real.log (q.1 : ℝ), 1 - (q.2 : ℝ)) ∈ Iio (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 from
          ⟨hs, sub_pos.mpr h1', sub_lt_self _ h0'⟩)
    · have he : endHalfStrip (decide (i = 0)) = Ici (0 : ℝ) ×ˢ Icc 0 1 := by
        ext p; simp [hi, endHalfStrip]
      rw [he, interior_prod_eq, interior_Ici, interior_Icc]
      simpa [collarStripPoint, hi] using
        (show (-Real.log (q.1 : ℝ), (q.2 : ℝ)) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 from
          ⟨neg_pos.mpr hs, h0', h1'⟩)
  have hInside := a.mapsTo_interior _ hI
  rw [← originalEndCollar_eq_chart a hr] at hInside
  exact ((mem_ball_zero_iff.mp hInside).ne (mem_sphere_zero_iff_norm.mp hb)).elim

theorem originalEndCollar_at_side {i : Fin (n + 1)} (a : StripLikeEnd d i)
    {q : Square} (hr : q.1 ≠ 0) (ht : q.2 = 0 ∨ q.2 = 1) :
    (originalEndCollar a q : ℂ) ∈ discBoundary := by
  rw [originalEndCollar_eq_chart a hr]
  refine a.boundary _ (collarStripPoint_mem i q) ?_
  by_cases hi : i = 0 <;> rcases ht with h | h <;> simp [collarStripPoint, hi, h]

/-- The finite analytic cap disc collapses onto the actual expanded disc.
The map is fixed on a compact core and has positive boundary degree. -/
theorem exists_expandedCapCollapse_of_polar (Q : PolygonExpansion D)
    (hPolar : ∀ z : d.surface, (Q.embed z : ℂ) = DiscBoundaryExpansion.expandPoint d z)
    (start : Fin (n + 1) → ℝ) :
    ∃ (K : Set ℂ) (hKs : K ⊆ d.surface) (b : Fin (n + 1) → ℝ),
      (∀ i, 0 < b i ∧ b i ≤ 1 / 2 ∧ b i ≤ Real.exp (-start i)) ∧
      (∀ i q, (originalEndCollar (D.endChart i) q : ℂ) ∈ K → b i ≤ (q.1 : ℝ)) ∧
      (∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i q,
        q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ)) ∧
      ∀ L : ℝ, (∀ i, Real.exp (-L) < b i) →
        ∃ (f : C(closedDisc, closedDisc)) (F : C(Circle, Circle)),
          (∀ z : K, f ⟨z, (hKs z.property).1⟩ = Q.embed ⟨z, hKs z.property⟩) ∧
          (∀ i (r t : ChordInterval), f (originalEndCollar (D.endChart i) (r,t)) =
            Q.endCollar i (collapsedCollarRadius (b i) (Real.exp (-L)) r,
              collapsedCollarTime (Real.exp (-L)) r t)) ∧
          (∀ w : Circle, (F w : ℂ) = (f (boundaryInclusion w) : ℂ)) ∧ Circle.degree F.toBasedLoop = 1 := by
  classical
  obtain ⟨K₀,hK₀,hK₀S,hK₀Cover⟩ := D.exists_compact_core
  let K := K₀ ∪ closedBall (0 : ℂ) (1 / 2)
  have hK : IsCompact K := hK₀.union (isCompact_closedBall _ _)
  have hKs : K ⊆ d.surface := by
    apply union_subset hK₀S
    intro z hz
    exact DiscBoundaryExpansion.openDisc_subset_surface d
      (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by norm_num)))
  have hCover (z : d.surface) : (z : ℂ) ∈ K ∨ ∃ i q,
      q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ) :=
    (hK₀Cover z).imp Or.inl id
  have hNear (i : Fin (n+1)) : ∃ a > (0 : ℝ), ∀ q : Square, (q.1 : ℝ) ≤ a →
      (originalEndCollar (D.endChart i) q : ℂ) ∉ K := by
    have hp : d.puncture i ∉ K := fun h ↦ (hKs h).2 (mem_range_self i)
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl) (d.puncture i) hp
    let g : C(Square, ℂ) := ⟨fun q ↦ (originalEndCollar (D.endChart i) q : ℂ),
      continuous_subtype_val.comp (originalEndCollar (D.endChart i)).continuous⟩
    have he := CompactSpace.uniformContinuous_of_continuous g.continuous
    obtain ⟨m,hm,hl⟩ := Metric.uniformContinuous_iff.mp he ε hε
    refine ⟨m / 2, by positivity, fun q hq ↦ hball ?_⟩
    have hd : dist q (0, q.2) < m := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change dist (q.1 : ℝ) 0 < m
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg q.1.property.1] using hq.trans_lt (by linarith)
    have h := hl hd
    change dist (g q) (g (0,q.2)) < ε at h
    rw [show g (0,q.2) = d.puncture i from originalEndCollar_zero (D.endChart i) _] at h
    exact h
  choose a ha hOutside using hNear
  let b (i : Fin (n+1)) := min (a i) (min (1 / 2 : ℝ) (Real.exp (-start i)))
  have hb (i : Fin (n+1)) : 0 < b i ∧ b i ≤ 1 / 2 ∧ b i ≤ Real.exp (-start i) :=
    ⟨lt_min (ha i) (lt_min (by norm_num) (Real.exp_pos _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hm (i : Fin (n+1)) (q : Square) (h : (originalEndCollar (D.endChart i) q : ℂ) ∈ K) :
      b i ≤ (q.1 : ℝ) := by
    by_contra! h'
    exact hOutside i q (h'.le.trans (min_le_left _ _)) h
  refine ⟨K,hKs,b,hb,hm,hCover,fun L hL ↦ ?_⟩
  let l := Real.exp (-L)
  have hl : 0 < l := Real.exp_pos _
  let core : C(K, closedDisc) := Q.embed.comp ⟨fun z ↦ ⟨z,hKs z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let g (i : Fin (n+1)) : C(Square, closedDisc) := (Q.endCollar i).comp
    ⟨fun p ↦ (collapsedCollarRadius (b i) l p.1, collapsedCollarTime l p.1 p.2),
      ((continuous_collapsedCollarRadius _ _).comp continuous_fst).prodMk (continuous_collapsedCollarTime _)⟩
  have hgzero (i : Fin (n+1)) (t : ChordInterval) : g i (0,t) = g i (0,0) := by
    change Q.endCollar i (collapsedCollarRadius (b i) l 0, collapsedCollarTime l 0 t) =
      Q.endCollar i (collapsedCollarRadius (b i) l 0, collapsedCollarTime l 0 0)
    simp
  have hglue (z : K) (i : Fin (n+1)) (q : Square)
      (h : (originalEndCollar (D.endChart i) q : ℂ) = (z : ℂ)) : g i q = core z := by
    have hq := hm i q (h.symm ▸ z.property)
    have hr : q.1 ≠ 0 := fun h' ↦ (hb i).1.ne' (le_antisymm (by simpa [h'] using hq) (hb i).1.le)
    rcases q with ⟨r,t⟩
    change Q.endCollar i (collapsedCollarRadius (b i) l r, collapsedCollarTime l r t) =
      Q.embed ⟨z, hKs z.property⟩
    rw [collapsedCollarRadius_eq_self hl.le (hL i) hq,
      collapsedCollarTime_of_le hl ((hL i).le.trans hq), Q.endCollar_of_ne i hr]
    exact congrArg Q.embed (Subtype.ext ((originalEndCollar_of_ne (D.endChart i) hr t).symm.trans h))
  obtain ⟨f,hcore,hcol⟩ := exists_originalDiscMap_of_collars D hK hKs hCover core g hgzero hglue
  have hV (z : closedDisc) (hz : (z : ℂ) ≠ 0) : (f z : ℂ) ≠ 0 := by
    by_cases hk : (z : ℂ) ∈ K
    · have hh := hcore ⟨z,hk⟩
      change f z = Q.embed ⟨z,hKs hk⟩ at hh
      rw [hh, hPolar, ← norm_ne_zero_iff, DiscBoundaryExpansion.norm_expandPoint]
      exact norm_ne_zero_iff.mpr hz
    have he : ∃ i q, originalEndCollar (D.endChart i) q = z := by
      by_cases hs : (z : ℂ) ∈ d.surface
      · rcases hCover ⟨z,hs⟩ with h | ⟨i,p,hp,h⟩
        · exact (hk h).elim
        obtain ⟨q,_,hq⟩ := exists_originalEndCollar_eq (D.endChart i) hp
        exact ⟨i,q,Subtype.ext (hq.trans h)⟩
      · obtain ⟨i,hi⟩ := not_not.mp (fun h ↦ hs ⟨z.property,h⟩)
        exact ⟨i,(0,0),Subtype.ext ((originalEndCollar_zero (D.endChart i) 0).trans hi)⟩
    obtain ⟨i,⟨r,t⟩,rfl⟩ := he
    rw [hcol]
    change (Q.endCollar i (collapsedCollarRadius (b i) l r, collapsedCollarTime l r t) : ℂ) ≠ 0
    by_cases hr : l < (r : ℝ)
    · have hr' := collapsedCollarRadius_ne_zero hl.le (hL i) hr
      rw [Q.endCollar_of_ne i hr', hPolar, ← norm_ne_zero_iff,
        DiscBoundaryExpansion.norm_expandPoint, norm_ne_zero_iff]
      by_cases hbr : b i ≤ (r : ℝ)
      · simp only [collapsedCollarRadius_eq_self hl.le (hL i) hbr,
          collapsedCollarTime_of_le hl hr.le]
        exact fun h0 ↦ hz ((originalEndCollar_of_ne _ (fun h ↦ by simp [h,hl.not_gt] at hr) _).trans h0)
      · intro h0
        have hh : (originalEndCollar (D.endChart i)
            (collapsedCollarRadius (b i) l r, collapsedCollarTime l r t) : ℂ) ∉ K :=
          hOutside i _ ((collapsedCollarRadius_le _ _ _).trans ((le_of_not_ge hbr).trans (min_le_left _ _)))
        change (D.endChart i).positivePoint (-Real.log (collapsedCollarRadius (b i) l r : ℝ))
          (collapsedCollarTime l r t) = 0 at h0
        rw [originalEndCollar_of_ne _ hr', h0] at hh
        exact hh (Or.inr (mem_closedBall_self (by norm_num)))
    · rw [collapsedCollarRadius_eq_zero hl.le (hL i) (le_of_not_gt hr), Q.endCollar_zero]
      exact Circle.coe_ne_zero (boundaryArc (Q.beginAngle i) (Q.endAngle i) (collapsedCollarTime l r t))
  have hBoundary (w : Circle) : (f (boundaryInclusion w) : ℂ) ∈ discBoundary := by
    let z := boundaryInclusion w
    have hz : (z : ℂ) ∈ discBoundary := w.property
    by_cases hk : (z : ℂ) ∈ K
    · have h := hcore ⟨z,hk⟩
      change f z = Q.embed ⟨z,hKs hk⟩ at h
      change (f z : ℂ) ∈ discBoundary
      rwa [h, hPolar, mem_sphere_zero_iff_norm, DiscBoundaryExpansion.norm_expandPoint,
        ← mem_sphere_zero_iff_norm]
    have he : ∃ i q, originalEndCollar (D.endChart i) q = z := by
      by_cases hs : (z : ℂ) ∈ d.surface
      · rcases hCover ⟨z,hs⟩ with h | ⟨i,p,hp,h⟩
        · exact (hk h).elim
        obtain ⟨q,_,hq⟩ := exists_originalEndCollar_eq (D.endChart i) hp
        exact ⟨i,q,Subtype.ext (hq.trans h)⟩
      · obtain ⟨i,hi⟩ := not_not.mp (fun h ↦ hs ⟨z.property,h⟩)
        exact ⟨i,(0,0),Subtype.ext ((originalEndCollar_zero (D.endChart i) 0).trans hi)⟩
    obtain ⟨i,⟨r,t⟩,h⟩ := he
    rw [← h] at hz
    change (f z : ℂ) ∈ discBoundary
    rw [← h, hcol]
    change (Q.endCollar i (collapsedCollarRadius (b i) l r, collapsedCollarTime l r t) : ℂ) ∈ discBoundary
    by_cases hr : l < (r : ℝ)
    · have hr' := collapsedCollarRadius_ne_zero hl.le (hL i) hr
      rw [collapsedCollarTime_of_le hl hr.le]
      have hr0 : r ≠ 0 := fun h ↦ (hl.trans hr).ne' (congrArg Subtype.val h)
      by_cases hbr : b i ≤ (r : ℝ)
      · rw [collapsedCollarRadius_eq_self hl.le (hL i) hbr, Q.endCollar_of_ne i hr0,
          hPolar, mem_sphere_zero_iff_norm, DiscBoundaryExpansion.norm_expandPoint,
          ← mem_sphere_zero_iff_norm]
        change (D.endChart i).positivePoint (-Real.log (r : ℝ)) t ∈ discBoundary
        rwa [← originalEndCollar_of_ne _ hr0]
      · have ht := collarBoundary_time_end (D.endChart i) (q := (r,t)) hr0
          ((lt_of_not_ge hbr).trans_le ((hb i).2.1.trans (by norm_num))) hz
        rw [Q.endCollar_of_ne i hr', hPolar, mem_sphere_zero_iff_norm,
          DiscBoundaryExpansion.norm_expandPoint, ← mem_sphere_zero_iff_norm]
        change (D.endChart i).positivePoint
          (-Real.log (collapsedCollarRadius (b i) l r : ℝ)) t ∈ discBoundary
        rw [← originalEndCollar_of_ne _ hr']
        exact originalEndCollar_at_side (D.endChart i) hr' ht
    · rw [collapsedCollarRadius_eq_zero hl.le (hL i) (le_of_not_gt hr), Q.endCollar_zero]
      exact (boundaryArc (Q.beginAngle i) (Q.endAngle i) (collapsedCollarTime l r t)).property
  let F : C(Circle, Circle) := ⟨fun w ↦ ⟨f (boundaryInclusion w), hBoundary w⟩,
    (continuous_subtype_val.comp (f.continuous.comp boundaryInclusion.continuous)).subtype_mk _⟩
  refine ⟨f,F,hcore,fun i r t ↦ hcol i (r,t),fun _ ↦ rfl,?_⟩
  let r : ChordInterval := ⟨1 / 2, by norm_num⟩
  refine circleDegree_sourceCollapse_eq_one d f F (fun _ ↦ rfl) hV r (by norm_num [r]) (by norm_num [r])
    fun w ↦ ?_
  have hrw : (radialPoint r w : ℂ) ∈ K := by
    apply Or.inr
    rw [mem_closedBall_zero_iff]
    simp [radialPoint, r]
  have h := hcore ⟨(radialPoint r w : ℂ),hrw⟩
  change f (radialPoint r w) = Q.embed ⟨radialPoint r w,hKs hrw⟩ at h
  rw [h, hPolar]

/-- Collapse the finite cap disc onto the explicit polar expansion. -/
theorem exists_expandedCapCollapse (start : Fin (n + 1) → ℝ) :
    ∃ (K : Set ℂ) (hKs : K ⊆ d.surface) (b : Fin (n + 1) → ℝ),
      (∀ i, 0 < b i ∧ b i ≤ 1 / 2 ∧ b i ≤ Real.exp (-start i)) ∧
      (∀ i q, (originalEndCollar (D.endChart i) q : ℂ) ∈ K → b i ≤ (q.1 : ℝ)) ∧
      (∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i q,
        q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ)) ∧
      ∀ L : ℝ, (∀ i, Real.exp (-L) < b i) →
        ∃ (f : C(closedDisc, closedDisc)) (F : C(Circle, Circle)),
          (∀ z : K, f ⟨z, (hKs z.property).1⟩ = (explicitPolygonExpansion D).embed ⟨z, hKs z.property⟩) ∧
          (∀ i (r t : ChordInterval), f (originalEndCollar (D.endChart i) (r,t)) =
            (explicitPolygonExpansion D).endCollar i (collapsedCollarRadius (b i) (Real.exp (-L)) r,
              collapsedCollarTime (Real.exp (-L)) r t)) ∧
          (∀ w : Circle, (F w : ℂ) = (f (boundaryInclusion w) : ℂ)) ∧ Circle.degree F.toBasedLoop = 1 :=
  exists_expandedCapCollapse_of_polar D (explicitPolygonExpansion D)
    (explicitPolygonExpansion_embed D) start

end CappedSource


section ExtendLocalCollars

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}
  (P : PolygonExpansion D)

@[expose] def localCollarPoint (i : Fin (n + 1)) (r t : ChordInterval) : d.surface :=
  ⟨(D.endChart i).positivePoint (-Real.log (r : ℝ)) t,
    (D.endChart i).positivePoint_mem_surface (neg_nonneg.mpr (Real.log_nonpos r.property.1 r.property.2)) t⟩

/-- The extension lemma for expanded polygons only needs a model on a
short neighbourhood of each added end interval. -/
theorem exists_parameterExtension_of_deepCollars {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    (f : C(A × d.surface, Y)) (b : Fin (n + 1) → ℝ) (hb : ∀ i, 0 < b i)
    (g : Fin (n + 1) → A × (ChordInterval × ChordInterval) → Y)
    (hg : ∀ i, ContinuousOn (g i) {q | (q.2.1 : ℝ) ≤ b i})
    (he : ∀ i a (r t : ChordInterval), r ≠ 0 → (r : ℝ) ≤ b i →
      g i (a,(r,t)) = f (a,localCollarPoint (D := D) i r t)) :
    ∃ F : C(A × closedDisc, Y), (∀ a z, F (a,P.embed z) = f (a,z)) ∧
      ∀ a i t, F (a,P.endBoundary i t) = g i (a,(0,t)) := by
  let Z := A × (ChordInterval × ChordInterval)
  let g' (i : Fin (n + 1)) (q : Z) := f (q.1,localCollarPoint (D := D) i q.2.1 q.2.2)
  let s (i : Fin (n + 1)) : Set Z := {q | (q.2.1 : ℝ) ≤ b i}
  let s' (i : Fin (n + 1)) : Set Z := {q | b i ≤ (q.2.1 : ℝ)}
  have hC : Continuous (fun q : Z ↦ (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hs (i : Fin (n + 1)) : IsClosed (s i) := isClosed_le hC continuous_const
  have hs' (i : Fin (n + 1)) : IsClosed (s' i) := isClosed_le continuous_const hC
  have hsub (i : Fin (n + 1)) : closure (s i)ᶜ ⊆ s' i :=
    closure_minimal (fun q hq ↦ by
      change ¬ (q.2.1 : ℝ) ≤ b i at hq
      change b i ≤ (q.2.1 : ℝ)
      exact le_of_not_ge hq) (hs' i)
  have hg' (i : Fin (n + 1)) : ContinuousOn (g' i) (s' i) := by
    have hlog : ContinuousOn (fun q : Z ↦ -Real.log (q.2.1 : ℝ)) (s' i) := by
      intro q hq
      have hz : (q.2.1 : ℝ) ≠ 0 := ((hb i).trans_le hq).ne'
      have hp : ContinuousAt (fun z : Z ↦ (z.2.1 : ℝ)) q := hC.continuousAt
      have hLogAt : ContinuousAt (fun z : Z ↦ Real.log (z.2.1 : ℝ)) q :=
        ContinuousAt.comp' (f := fun z : Z ↦ (z.2.1 : ℝ)) (x := q) (Real.continuousAt_log hz) hp
      exact hLogAt.neg.continuousWithinAt
    have hc : ContinuousOn (fun q : Z ↦ (localCollarPoint (D := D) i q.2.1 q.2.2 : ℂ)) (s' i) :=
      (D.endChart i).continuousOn_positivePoint.comp
        (hlog.prodMk (continuous_snd.comp continuous_snd).continuousOn) (fun q _ ↦
          ⟨neg_nonneg.mpr (Real.log_nonpos q.2.1.property.1 q.2.1.property.2), mem_univ _⟩)
    have hPoint : ContinuousOn (fun q : Z ↦ localCollarPoint (D := D) i q.2.1 q.2.2) (s' i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.domRestrict.subtype_mk _
    exact f.continuous.continuousOn.comp' (continuous_fst.continuousOn.prodMk hPoint) (mapsTo_univ _ _)
  let c (i : Fin (n + 1)) (q : Z) := if (q.2.1 : ℝ) ≤ b i then g i q else g' i q
  have hc (i : Fin (n + 1)) : Continuous (c i) := by
    apply continuous_if
    · intro q hq
      rw [frontier_eq_closure_inter_closure, (hs i).closure_eq] at hq
      exact he i q.1 q.2.1 q.2.2
        (fun h ↦ ((hb i).trans_le (hsub i hq.2)).ne' (congrArg Subtype.val h)) hq.1
    · exact (hs i).closure_eq.symm ▸ hg i
    · exact (hg' i).mono (hsub i)
  apply P.exists_parameterExtension f f.continuous (fun i p ↦ g i (p.1,(0,p.2))) c hc
  · intro a i t
    simp [c, (hb i).le]
  · intro a i r hr t
    by_cases h : (r : ℝ) ≤ b i
    · simpa only [c, h, ↓reduceIte, localCollarPoint] using he i a r t hr h
    · simp [c, h, g', localCollarPoint]

end ExtendLocalCollars


end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_originalDiscMap_of_collars
#print axioms JainFirst.Unconditional.Polygon.Index.exists_expandedCapCollapse_of_polar
#print axioms JainFirst.Unconditional.Polygon.Index.exists_expandedCapCollapse
#print axioms JainFirst.Unconditional.Polygon.Index.exists_parameterExtension_of_deepCollars
#print axioms JainFirst.Unconditional.Polygon.Index.originalEndCollar_eq_chart
#print axioms JainFirst.Unconditional.Polygon.Index.exists_originalEndCollar_eq
#print axioms JainFirst.Unconditional.Polygon.Index.collarBoundary_time_end
#print axioms JainFirst.Unconditional.Polygon.Index.originalEndCollar_at_side
#print axioms JainFirst.Unconditional.Polygon.Index.collapsedCollarRadius_le
