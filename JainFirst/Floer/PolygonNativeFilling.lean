module

public import JainFirst.Floer.PolygonExpandedFamily
import Mathlib.Topology.ContinuousMap.Compact
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling

/-! The original finite-energy polygon, including both edges of each end,
determines its actual filled configuration on a chosen expansion. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}
  {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}

local notation "Square" => (ChordInterval × ChordInterval)

private theorem dense_chordInterval_strict :
    Dense {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1} := by
  intro t
  rw [closure_subtype]
  have hImage : Subtype.val '' {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1} = Ioo (0 : ℝ) 1 := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hs
      exact ⟨⟨s,Ioo_subset_Icc_self hs⟩,hs,rfl⟩
  rw [hImage, closure_Ioo zero_ne_one]
  exact t.property

/-- Native end convergence and closed labelled branes give a filled polygon
with exactly the given finite-energy solution. -/
theorem Polygon.exists_filled (P : PolygonExpansion D) (u : Polygon D L chord)
    (hL : ∀ i, IsClosed (L i)) :
    ∃ F : FilledPolygon P L chord, F.solution = u := by
  let flip (i : Fin (n + 1)) : C(ChordInterval, ChordInterval) :=
    if i = 0 then ⟨reflectedChordParameter, continuous_reflectedChordParameter⟩ else ContinuousMap.id _
  let ell (i : Fin (n + 1)) := (chord i).comp (flip i)
  let g (i : Fin (n + 1)) (s : ℝ) (t : ChordInterval) :=
    u.toFun ((D.endChart i).positivePoint s t)
  have hSmooth (i : Fin (n + 1)) : ContinuousOn (fun p : ℝ × ChordInterval ↦ g i p.1 p.2)
      (Ici 0 ×ˢ univ) :=
    u.smooth.continuousOn.comp (D.endChart i).continuousOn_positivePoint
      (fun p hp ↦ (D.endChart i).positivePoint_mem_surface hp.1 p.2)
  have hLim (i : Fin (n + 1)) : TendstoUniformlyOn (g i) (ell i) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := Metric.tendstoUniformlyOn_iff.mp (u.asymptotic i) ε hε
    by_cases hi : i = 0
    · subst i
      rw [show endFilter (decide ((0 : Fin (n + 1)) = 0)) = atBot by simp [endFilter]] at h
      filter_upwards [tendsto_neg_atTop_atBot.eventually h] with s hs t _
      simpa only [g, StripLikeEnd.positivePoint, flip, ell, ↓reduceIte,
        reflectedChordParameter, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Subtype.coe_mk] using
        hs (reflectedChordParameter t) (mem_univ _)
    · rw [show endFilter (decide (i=0)) = atTop by simp [endFilter,hi]] at h
      filter_upwards [h] with s hs t ht
      simpa only [g, StripLikeEnd.positivePoint, flip, ell, hi, ↓reduceIte,
        ContinuousMap.comp_apply, ContinuousMap.id_apply] using hs t ht
  let f (p : Unit × d.surface) : M := u.toFun p.2.val
  have hf : Continuous f :=
    (u.smooth.continuousOn.comp_continuous continuous_subtype_val Subtype.property).comp continuous_snd
  let c (i : Fin (n + 1)) (p : Unit × Square) : M := attachUniformEnd (g i) (ell i) p.2
  have hc (i : Fin (n + 1)) : Continuous (c i) :=
    (continuous_attachUniformEnd (hSmooth i) (hLim i)).comp continuous_snd
  obtain ⟨F, hRef, hEnds⟩ := P.exists_parameterExtension f hf
    (fun i p ↦ ell i p.2) c hc
    (by intro a i t; simp [c, attachUniformEnd])
    (by intro a i s hs t; simp only [c, attachUniformEnd, hs, ↓reduceIte, g, f])
  let m : C(closedDisc, M) := F.comp ⟨fun z ↦ ((), z), continuous_const.prodMk continuous_id⟩
  have hMap (z : d.surface) : m (P.embed z) = u.toFun z.val := hRef () z
  have hEnd (i : Fin (n + 1)) (t : ChordInterval) : m (P.endBoundary i t) =
      chord i (if i = 0 then chordParameter (1 - (t : ℝ)) else t) := by
    change F ((), P.endBoundary i t) = _
    rw [hEnds]
    by_cases hi : i = 0
    · have ht : chordParameter (1 - (t : ℝ)) = reflectedChordParameter t :=
        projIcc_of_mem zero_le_one (reflectedChordParameter t).property
      simp [ell, flip, hi, ht]
    · simp [ell, flip, hi]
  refine ⟨⟨u,m,hMap,?_,hEnd⟩,rfl⟩
  intro i t
  let lower := if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
    else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let point : C(ChordInterval, M) := m.comp (boundaryInclusion.comp (P.sideArc i))
  have hClosed : IsClosed (point ⁻¹' L i) := (hL i).preimage point.continuous
  apply closure_minimal (s := {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1}) _ hClosed (dense_chordInterval_strict t)
  intro v hv
  let θ := lower + (P.beginAngle i - lower) * (v : ℝ)
  have hl : lower < P.beginAngle i := (P.sideArc_angleBounds i).1
  have hv' : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := hv
  have hθ : θ ∈ Ioo lower (P.beginAngle i) := by
    refine ⟨?_,?_⟩ <;> dsimp [θ] <;>
      nlinarith [mul_pos (sub_pos.mpr hl) hv'.1, mul_pos (sub_pos.mpr hl) (sub_pos.mpr hv'.2)]
  have hMem : ((boundaryInclusion (P.sideArc i v) : closedDisc) : ℂ) ∈
      (fun z : ℝ ↦ Complex.exp ((z : ℂ) * Complex.I)) '' Ioo lower (P.beginAngle i) :=
    ⟨θ,hθ,rfl⟩
  rw [show (fun z : ℝ ↦ Complex.exp ((z : ℂ) * Complex.I)) '' Ioo lower (P.beginAngle i) =
      (fun z : d.surface ↦ (P.embed z : ℂ)) '' {z | z.val ∈ d.side i} from (P.side_embed i).symm]
      at hMem
  obtain ⟨z,hz,hEq⟩ := hMem
  change m (boundaryInclusion (P.sideArc i v)) ∈ L i
  rw [← Subtype.ext hEq, hMap]
  exact u.onSide i hz

/-- The values on the original source determine the uniform distance
bound for two genuine continuous extensions. -/
theorem PolygonExpansion.dist_le_of_original_source (P : PolygonExpansion D)
    (f g : C(closedDisc, M)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ w : d.surface, dist (f (P.embed w)) (g (P.embed w)) ≤ a) :
    dist f g ≤ a := by
  apply (ContinuousMap.dist_le ha).2
  have hs : IsClosed {w : closedDisc | dist (f w) (g w) ≤ a} :=
    isClosed_le (f.continuous.dist g.continuous) continuous_const
  exact fun w ↦ closure_minimal (by rintro _ ⟨z,rfl⟩; exact h z) hs (P.dense_range_embed w)

end JainFirst.Floer
