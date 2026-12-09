module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceRecap
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-!
# Collapse of the original source with smooth cap time

The longitudinal collapse uses the existing finite-collar radius. On the part
sent to the expanded end interval the angular coordinate is the smooth recap
time. This makes the smooth filled map factor through the original expansion.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Square" => (ChordInterval × ChordInterval)

/-- The smooth time formula in the original compact collar coordinates. -/
@[expose] def sourceRecapCollarTime (L : ℝ) (r t : ChordInterval) : ChordInterval := by
  classical
  exact if r = 0 then ⟨1 / 2, by norm_num⟩ else
    ⟨sourceRecapTime L (-Real.log (r : ℝ)) t, sourceRecapTime_mem _ _ t.property⟩

@[simp] theorem sourceRecapCollarTime_zero (L : ℝ) (t : ChordInterval) :
    (sourceRecapCollarTime L 0 t : ℝ) = 1 / 2 := by
  simp [sourceRecapCollarTime]

theorem sourceRecapCollarTime_of_ne (L : ℝ) {r : ChordInterval} (hr : r ≠ 0)
    (t : ChordInterval) :
    (sourceRecapCollarTime L r t : ℝ) = sourceRecapTime L (-Real.log (r : ℝ)) t := by
  simp [sourceRecapCollarTime, hr]

theorem sourceRecapCollarTime_eq_time {L : ℝ} {r : ChordInterval}
    (hr : Real.exp (-L) ≤ (r : ℝ)) (t : ChordInterval) :
    sourceRecapCollarTime L r t = t := by
  have hr₀ : 0 < (r : ℝ) := (Real.exp_pos _).trans_le hr
  have hr' : r ≠ 0 := fun h ↦ hr₀.ne' (congrArg Subtype.val h)
  have hl := Real.log_le_log (Real.exp_pos _) hr
  rw [Real.log_exp] at hl
  exact Subtype.ext ((sourceRecapCollarTime_of_ne L hr' t).trans
    (sourceRecapTime_eq_time (by linarith) t))

private theorem sourceRecapCollarTime_eq_midpoint {L : ℝ} {r : ChordInterval}
    (hr : (r : ℝ) ≤ Real.exp (-(L + 2))) (t : ChordInterval) :
    (sourceRecapCollarTime L r t : ℝ) = 1 / 2 := by
  by_cases hr₀ : r = 0
  · rw [hr₀, sourceRecapCollarTime_zero]
  · have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1
      (fun h ↦ hr₀ (Subtype.ext h.symm))
    have hl := Real.log_le_log hpos hr
    rw [Real.log_exp] at hl
    rw [sourceRecapCollarTime_of_ne L hr₀, sourceRecapTime_eq_midpoint (by linarith)]

theorem continuous_sourceRecapCollarTime (L : ℝ) :
    Continuous (fun q : Square ↦ sourceRecapCollarTime L q.1 q.2) := by
  apply continuous_induced_rng.2
  rw [continuous_iff_continuousAt]
  intro q
  let r (p : Square) : ℝ := p.1
  let t (p : Square) : ℝ := p.2
  have hr : Continuous r := continuous_subtype_val.comp continuous_fst
  have ht : Continuous t := continuous_subtype_val.comp continuous_snd
  by_cases hq : q.1 = 0
  · have hqr : r q < Real.exp (-(L + 2)) := by
      change (q.1 : ℝ) < Real.exp (-(L + 2))
      rw [hq]
      exact Real.exp_pos _
    have hnear := hr.continuousAt.eventually (gt_mem_nhds hqr)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hnear] with p hp
    exact sourceRecapCollarTime_eq_midpoint hp.le p.2
  · have hqr : r q ≠ 0 := fun h ↦ hq (Subtype.ext h)
    have hlog : ContinuousAt (fun p ↦ Real.log (r p)) q :=
      (Real.continuousAt_log hqr).comp hr.continuousAt
    have hc := (contDiff_sourceRecapTime L).continuous.continuousAt.comp
      (hlog.neg.prodMk ht.continuousAt)
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hq] with p hp
    exact sourceRecapCollarTime_of_ne L hp p.2

section Collapse

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form)

/-- The expanded disc is reached by the original collar collapse with the smooth recap time
and positive boundary degree. The radial interpolation stays inside the exact chord region. -/
theorem exists_recapSourceCollapse (Q : PolygonExpansion D)
    (hPolar : ∀ z : d.surface, (Q.embed z : ℂ) = DiscBoundaryExpansion.expandPoint d z)
    (A : ℝ) :
    ∃ (K : Set ℂ) (hKs : K ⊆ d.surface) (b : Fin (n + 1) → ℝ),
      (∀ i, 0 < b i ∧ b i ≤ 1 / 2 ∧ b i ≤ Real.exp (-A)) ∧
      (∀ i q, (originalEndCollar (D.endChart i) q : ℂ) ∈ K → b i ≤ (q.1 : ℝ)) ∧
      (∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i q,
        q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ)) ∧
      ∀ L : ℝ, (∀ i, Real.exp (-L) < b i) →
        ∃ (f : C(closedDisc, closedDisc)) (F : C(Circle, Circle)),
          (∀ z : K, f ⟨z, (hKs z.property).1⟩ = Q.embed ⟨z, hKs z.property⟩) ∧
          (∀ i (r t : ChordInterval), f (originalEndCollar (D.endChart i) (r,t)) =
            Q.endCollar i (collapsedCollarRadius (b i) (Real.exp (-L)) r,
              sourceRecapCollarTime L r t)) ∧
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
  let b (i : Fin (n+1)) := min (a i) (min (1 / 2 : ℝ) (Real.exp (-A)))
  have hb (i : Fin (n+1)) : 0 < b i ∧ b i ≤ 1 / 2 ∧ b i ≤ Real.exp (-A) :=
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
    ⟨fun p ↦ (collapsedCollarRadius (b i) l p.1, sourceRecapCollarTime L p.1 p.2),
      ((continuous_collapsedCollarRadius _ _).comp continuous_fst).prodMk (continuous_sourceRecapCollarTime _)⟩
  have hgzero (i : Fin (n+1)) (t : ChordInterval) : g i (0,t) = g i (0,0) := by
    change Q.endCollar i (collapsedCollarRadius (b i) l 0, sourceRecapCollarTime L 0 t) =
      Q.endCollar i (collapsedCollarRadius (b i) l 0, sourceRecapCollarTime L 0 0)
    have he : sourceRecapCollarTime L 0 t = sourceRecapCollarTime L 0 0 :=
      Subtype.ext (by simp)
    rw [he]
  have hglue (z : K) (i : Fin (n+1)) (q : Square)
      (h : (originalEndCollar (D.endChart i) q : ℂ) = (z : ℂ)) : g i q = core z := by
    have hq := hm i q (h.symm ▸ z.property)
    have hr : q.1 ≠ 0 := fun h' ↦ (hb i).1.ne' (le_antisymm (by simpa [h'] using hq) (hb i).1.le)
    rcases q with ⟨r,t⟩
    change Q.endCollar i (collapsedCollarRadius (b i) l r, sourceRecapCollarTime L r t) =
      Q.embed ⟨z, hKs z.property⟩
    rw [collapsedCollarRadius_eq_self hl.le (hL i) hq,
      sourceRecapCollarTime_eq_time ((hL i).le.trans hq), Q.endCollar_of_ne i hr]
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
    change (Q.endCollar i (collapsedCollarRadius (b i) l r, sourceRecapCollarTime L r t) : ℂ) ≠ 0
    by_cases hr : l < (r : ℝ)
    · have hr' := collapsedCollarRadius_ne_zero hl.le (hL i) hr
      rw [Q.endCollar_of_ne i hr', hPolar, ← norm_ne_zero_iff,
        DiscBoundaryExpansion.norm_expandPoint, norm_ne_zero_iff]
      by_cases hbr : b i ≤ (r : ℝ)
      · simp only [collapsedCollarRadius_eq_self hl.le (hL i) hbr,
          sourceRecapCollarTime_eq_time hr.le]
        exact fun h0 ↦ hz ((originalEndCollar_of_ne _ (fun h ↦ by simp [h,hl.not_gt] at hr) _).trans h0)
      · intro h0
        have hh : (originalEndCollar (D.endChart i)
            (collapsedCollarRadius (b i) l r, sourceRecapCollarTime L r t) : ℂ) ∉ K :=
          hOutside i _ ((collapsedCollarRadius_le _ _ _).trans ((le_of_not_ge hbr).trans (min_le_left _ _)))
        change (D.endChart i).positivePoint (-Real.log (collapsedCollarRadius (b i) l r : ℝ))
          (sourceRecapCollarTime L r t) = 0 at h0
        rw [originalEndCollar_of_ne _ hr', h0] at hh
        exact hh (Or.inr (mem_closedBall_self (by norm_num)))
    · rw [collapsedCollarRadius_eq_zero hl.le (hL i) (le_of_not_gt hr), Q.endCollar_zero]
      exact Circle.coe_ne_zero (boundaryArc (Q.beginAngle i) (Q.endAngle i) (sourceRecapCollarTime L r t))
  have hBoundary (w : Circle) : (f (boundaryInclusion w) : ℂ) ∈ discBoundary := by
    let z := boundaryInclusion w
    have hz : (z : ℂ) ∈ discBoundary := by
      rw [mem_sphere_zero_iff_norm]
      exact Circle.norm_coe w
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
    change (Q.endCollar i (collapsedCollarRadius (b i) l r, sourceRecapCollarTime L r t) : ℂ) ∈ discBoundary
    by_cases hr : l < (r : ℝ)
    · have hr' := collapsedCollarRadius_ne_zero hl.le (hL i) hr
      rw [sourceRecapCollarTime_eq_time hr.le]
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
      exact (boundaryArc (Q.beginAngle i) (Q.endAngle i) (sourceRecapCollarTime L r t)).property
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


open NativeInterface.PolygonEndLocalization (signedEndLength)

theorem signedEndLength_collarStripPoint (i : Fin (n + 1)) (q : Square) :
    signedEndLength i (collarStripPoint i q) = -Real.log (q.1 : ℝ) := by
  by_cases hi : i = 0 <;> simp [signedEndLength, collarStripPoint, hi]

theorem sourceEndTime_collarStripPoint (i : Fin (n + 1)) (q : Square) :
    sourceEndTime i (collarStripPoint i q) = (q.2 : ℝ) := by
  by_cases hi : i = 0 <;> simp [sourceEndTime, collarStripPoint, hi]

/-- On a deep collar the smooth filled map literally has the compact collar time formula. -/
theorem recapSourceMap_originalEndCollar_of_lt
    (coord : ∀ i, ClosedEndCoordinates (D.endChart i)) {A L : ℝ} (hA : 0 ≤ A)
    (γ : Fin (n + 1) → ℝ → M) (u : ℂ → M) (i : Fin (n + 1)) {r : ChordInterval}
    (hr : (r : ℝ) < Real.exp (-A)) (t : ChordInterval) :
    recapSourceMap D coord A L γ u (originalEndCollar (D.endChart i) (r, t) : ℂ) =
      γ i (sourceRecapCollarTime L r t) := by
  by_cases hr₀ : r = 0
  · rw [hr₀, originalEndCollar_zero, recapSourceMap_puncture, sourceRecapCollarTime_zero]
  · have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h ↦ hr₀ (Subtype.ext h.symm))
    have hlog := Real.log_lt_log hpos hr
    rw [Real.log_exp] at hlog
    have hdepth : A < signedEndLength i (collarStripPoint i (r, t)) := by
      rw [signedEndLength_collarStripPoint]
      linarith
    have hq : (r, t).1 ≠ (0 : ChordInterval) := hr₀
    rw [originalEndCollar_eq_chart (D.endChart i) hq,
      recapSourceMap_chart D coord A L γ u hA i (collarStripPoint_mem i (r, t)) hdepth,
      signedEndLength_collarStripPoint, sourceEndTime_collarStripPoint,
      sourceRecapCollarTime_of_ne L hr₀ t]

/-- The collapse matches the smooth source recap exactly when the expanded map already
equals its oriented chord on the deeper strips. All radial stretching takes place there. -/
theorem recapSourceMap_eq_expanded_comp
    (coord : ∀ i, ClosedEndCoordinates (D.endChart i)) {A L : ℝ} (hA : 0 ≤ A)
    (γ : Fin (n + 1) → ℝ → M) (u : ℂ → M) (Q : PolygonExpansion D)
    (V : C(closedDisc, M)) (hVembed : ∀ z : d.surface, V (Q.embed z) = u z)
    (hVchord : ∀ i (t : ChordInterval), V (Q.endBoundary i t) = γ i t)
    (hexact : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) → A < signedEndLength i q →
      u ((D.endChart i).toFun q) = γ i (sourceEndTime i q))
    {K : Set ℂ} (hKs : K ⊆ d.surface)
    (hCover : ∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i q,
      q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ))
    (b : Fin (n + 1) → ℝ) (hb : ∀ i, b i ≤ Real.exp (-A))
    (hL : ∀ i, Real.exp (-L) < b i) (f : C(closedDisc, closedDisc))
    (hCore : ∀ z : K, f ⟨z, (hKs z.property).1⟩ = Q.embed ⟨z, hKs z.property⟩)
    (hCollar : ∀ i r t, f (originalEndCollar (D.endChart i) (r, t)) =
      Q.endCollar i (collapsedCollarRadius (b i) (Real.exp (-L)) r, sourceRecapCollarTime L r t)) :
    ∀ z : closedDisc, recapSourceMap D coord A L γ u (z : ℂ) = V (f z) := by
  have hLpos : 0 < L := by
    have h := Real.exp_lt_exp.mp ((hL (0 : Fin (n + 1))).trans_le (hb 0))
    linarith
  have hChart (i : Fin (n + 1)) (r t : ChordInterval) :
      recapSourceMap D coord A L γ u (originalEndCollar (D.endChart i) (r, t) : ℂ) =
        V (f (originalEndCollar (D.endChart i) (r, t))) := by
    rw [hCollar]
    by_cases hrb : b i ≤ (r : ℝ)
    · have hrl : Real.exp (-L) ≤ (r : ℝ) := (hL i).le.trans hrb
      have hr : r ≠ 0 := fun h ↦ ((Real.exp_pos _).trans_le hrl).ne' (congrArg Subtype.val h)
      have hq : (r, t).1 ≠ (0 : ChordInterval) := hr
      have hz := (D.endChart i).positivePoint_mem_surface
        (neg_nonneg.mpr (Real.log_nonpos r.property.1 r.property.2)) t
      have hz' : (originalEndCollar (D.endChart i) (r,t) : ℂ) ∈ d.surface := by
        rwa [originalEndCollar_of_ne (D.endChart i) hr t]
      have hbelow (j : Fin (n+1)) :
          signedEndLength j ((coord j).toFun (originalEndCollar (D.endChart i) (r,t) : ℂ)) ≤ L + 1 := by
        by_cases hij : i = j
        · subst j
          rw [originalEndCollar_eq_chart _ hq, (coord i).toFun_chart _ (collarStripPoint_mem i (r,t)),
            signedEndLength_collarStripPoint]
          have h := Real.log_le_log (Real.exp_pos _) hrl
          rw [Real.log_exp] at h
          linarith
        · by_contra! h
          let z : ℂ := originalEndCollar (D.endChart i) (r, t)
          have hc : z ∈ sourceDeepCollar D coord (L + 1) j := ⟨hz', h⟩
          have hd := sourceDeepCollar_mem_chart D coord (by linarith : 0 ≤ L + 1) hc
          apply (Set.disjoint_left.mp (D.separatedEnds hij)) (a := z)
          · exact ⟨collarStripPoint i (r,t), collarStripPoint_mem i (r,t),
              (originalEndCollar_eq_chart _ hq).symm⟩
          · exact ⟨(coord j).toFun z, hd, (coord j).chart_toFun z hz' hd⟩
      rw [recapSourceMap_eq_original_of_depth_le D coord hA hexact hz' hbelow,
        collapsedCollarRadius_eq_self (Real.exp_pos _).le (hL i) hrb,
        sourceRecapCollarTime_eq_time hrl, Q.endCollar_of_ne i hr, hVembed,
        originalEndCollar_of_ne (D.endChart i) hr t]
    · have hrA := (lt_of_not_ge hrb).trans_le (hb i)
      rw [recapSourceMap_originalEndCollar_of_lt D coord hA γ u i hrA t]
      let r' := collapsedCollarRadius (b i) (Real.exp (-L)) r
      let t' := sourceRecapCollarTime L r t
      change γ i t' = V (Q.endCollar i (r', t'))
      by_cases hr' : r' = 0
      · rw [hr', Q.endCollar_zero, hVchord]
      · have hpos : 0 < (r' : ℝ) := lt_of_le_of_ne r'.property.1 (fun h ↦ hr' (Subtype.ext h.symm))
        have hlog := Real.log_lt_log hpos ((collapsedCollarRadius_le _ _ r).trans_lt hrA)
        rw [Real.log_exp] at hlog
        have hdepth : A < signedEndLength i (collarStripPoint i (r',t')) := by
          rw [signedEndLength_collarStripPoint]
          linarith
        have he := hexact i (collarStripPoint i (r', t')) (collarStripPoint_mem i _) hdepth
        have hq : (r', t').1 ≠ (0 : ChordInterval) := hr'
        rw [sourceEndTime_collarStripPoint, ← originalEndCollar_eq_chart (D.endChart i) hq,
          originalEndCollar_of_ne (D.endChart i) hr' t'] at he
        rw [Q.endCollar_of_ne i hr', hVembed]
        exact he.symm
  intro z
  have hz : (z : ℂ) ∈ closedDisc := z.property
  by_cases hs : (z : ℂ) ∈ d.surface
  · by_cases hc : ∃ i q, q ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun q = (z : ℂ)
    · obtain ⟨i, q, hq, he⟩ := hc
      obtain ⟨p, _, hp⟩ := exists_originalEndCollar_eq (D.endChart i) hq
      have h : originalEndCollar (D.endChart i) p = z := Subtype.ext (hp.trans he)
      rw [← h]
      exact hChart i p.1 p.2
    · have hk := (hCover ⟨z, hs⟩).resolve_right hc
      change (z : ℂ) ∈ K at hk
      have hNo (i : Fin (n + 1)) : (z : ℂ) ∉ sourceDeepCollar D coord A i := by
        intro h
        have hT := sourceDeepCollar_mem_chart D coord hA h
        exact hc ⟨i, (coord i).toFun z, hT, (coord i).chart_toFun z hs hT⟩
      rw [recapSourceMap_of_not_deep D coord A L γ u hs hNo]
      have h := hCore ⟨z, hk⟩
      change f z = Q.embed ⟨z, hs⟩ at h
      rw [h, hVembed]
  · obtain ⟨i, hi⟩ : (z : ℂ) ∈ range d.puncture := by
      by_contra hp
      exact hs ⟨hz, hp⟩
    have h : originalEndCollar (D.endChart i) (0,0) = z :=
      Subtype.ext ((originalEndCollar_zero _ 0).trans hi)
    rw [← h]
    exact hChart i 0 0

end Collapse

end JainFirst.Unconditional.Extraction.EnergyArea
