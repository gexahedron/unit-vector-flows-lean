module

public import JainFirst.Floer.Polygon
public import JainFirst.Floer.StripClass

/-!
# Compactified polygon maps and relative classes

A real compactification retains the full chord path at each end. The
expanded disc has alternating labelled boundary arcs and end intervals.
The positive fundamental chain is obtained by coning its boundary arcs to
the origin, with all the arcs oriented counterclockwise.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Convexity Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

/-- Counterclockwise parametrization of an arc of the unit circle. -/
def boundaryArc (a b : ℝ) : C(ChordInterval, discBoundary) :=
  ⟨fun t ↦ ⟨Complex.exp (((a + (b - a) * (t : ℝ) : ℝ) : ℂ) * Complex.I), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp, Complex.mul_re]
      simp⟩, (by fun_prop : Continuous fun t : ChordInterval ↦
      Complex.exp (((a + (b - a) * (t : ℝ) : ℝ) : ℂ) * Complex.I)).subtype_mk _⟩

/-- The inclusion of the boundary in the compactified disc. -/
def boundaryInclusion : C(discBoundary, closedDisc) :=
  ⟨fun z ↦ ⟨z, sphere_subset_closedBall z.property⟩, continuous_subtype_val.subtype_mk _⟩

private def radius (s : StdSimplex ℝ (Fin 3)) := 1 - s.weights 0

private theorem radius_nonneg (s : StdSimplex ℝ (Fin 3)) : 0 ≤ radius s :=
  sub_nonneg.mpr (s.weights_apply_le_one 0)

private theorem radius_continuous : Continuous radius :=
  continuous_const.sub (StdSimplex.continuous_weights_apply ℝ 0)

private def coneArc (a : C(ChordInterval, discBoundary)) (s : StdSimplex ℝ (Fin 3)) : ℂ :=
  (radius s : ℂ) * (a (chordParameter (s.weights 2 / radius s)) : ℂ)

private theorem norm_coneArc (a : C(ChordInterval, discBoundary))
    (s : StdSimplex ℝ (Fin 3)) : ‖coneArc a s‖ = radius s := by
  rw [coneArc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg s),
    mem_sphere_zero_iff_norm.mp (a _).property, mul_one]

private theorem coneArc_continuous (a : C(ChordInterval, discBoundary)) :
    Continuous (coneArc a) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : radius s = 0
  · have h0 : coneArc a s = 0 := norm_eq_zero.mp ((norm_coneArc a s).trans hs)
    change Tendsto (coneArc a) (𝓝 s) (𝓝 (coneArc a s))
    rw [h0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hrad : Tendsto radius (𝓝 s) (𝓝 (radius s)) := radius_continuous.continuousAt
    rw [hs] at hrad
    simpa only [norm_coneArc] using hrad
  · exact (continuous_ofReal.comp radius_continuous).continuousAt.mul
      ((continuous_subtype_val.comp a.continuous).continuousAt.comp
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).continuousAt.comp
          ((StdSimplex.continuous_weights_apply ℝ 2).continuousAt.div
            radius_continuous.continuousAt hs)))

/-- The singular triangle obtained by coning a parametrized boundary arc to the origin. -/
def boundarySector (a : C(ChordInterval, discBoundary)) :
    C(StdSimplex ℝ (Fin 3), closedDisc) :=
  ⟨fun s ↦ ⟨coneArc a s, by
      rw [mem_closedBall_zero_iff, norm_coneArc]
      exact sub_le_self _ (s.weights_nonneg 0)⟩, (coneArc_continuous a).subtype_mk _⟩

/-- Parametrize a singular edge by the barycentric coordinate of its terminal vertex. -/
def orientedEdge : C(StdSimplex ℝ (Fin 2), ChordInterval) :=
  ⟨fun s ↦ ⟨s.weights 1, s.weights_nonneg 1, s.weights_apply_le_one 1⟩,
    (StdSimplex.continuous_weights_apply ℝ 1).subtype_mk _⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}

/-- The intervals replacing the punctures, in the cyclic order of the source, together
with the corresponding embedding of the punctured disc. -/
structure PolygonExpansion (D : PolygonData d form) where
  /-- Initial angles of the intervals at the punctures. -/
  beginAngle : Fin (n + 1) → ℝ
  /-- Terminal angles of the intervals at the punctures. -/
  endAngle : Fin (n + 1) → ℝ
  /-- The angles lie in one turn. -/
  angleRange : ∀ i, 0 ≤ beginAngle i ∧ beginAngle i < endAngle i ∧ endAngle i < 2 * Real.pi
  /-- End intervals are disjoint and ordered, with positive length between successive ends. -/
  ordered : ∀ i j, i < j → endAngle i < beginAngle j
  /-- The expanded source, off the end intervals. -/
  embed : C(d.surface, closedDisc)
  /-- The embedding is a homeomorphism onto its range. -/
  isEmbedding : IsEmbedding embed
  /-- The range excludes exactly the end intervals, including their endpoints. -/
  range_embed : range embed = (⋃ i, range (boundaryInclusion.comp
    (boundaryArc (beginAngle i) (endAngle i))))ᶜ
  /-- The open sides are sent to the open arcs between the corresponding end intervals. -/
  side_embed : ∀ i, (fun z : d.surface ↦ (embed z : ℂ)) '' {z | z.val ∈ d.side i} =
    (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ''
      Ioo (if i.val = 0 then endAngle (Fin.last n) - 2 * Real.pi
        else endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) (beginAngle i)
  /-- In the compactification the strip chart approaches the end interval,
  with the output interval read in the opposite direction. -/
  endLimit : ∀ i, TendstoUniformlyOn
    (fun s (t : ChordInterval) ↦ by
      classical
      exact if h : (D.endChart i).toFun (s, t) ∈ d.surface then
        (embed ⟨(D.endChart i).toFun (s, t), h⟩ : ℂ) else 0)
    (fun t : ChordInterval ↦ (boundaryArc (beginAngle i) (endAngle i)
      (if i = 0 then chordParameter (1 - (t : ℝ)) else t) : ℂ))
    (endFilter (decide (i = 0))) univ

variable {D : PolygonData d form}

/-- The closed arc on the Lagrangian side immediately preceding the given end interval. -/
def PolygonExpansion.sideArc (P : PolygonExpansion D) (i : Fin (n + 1)) :
    C(ChordInterval, discBoundary) :=
  boundaryArc (if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
    else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) (P.beginAngle i)

/-- An extension of a geometric solution over the end intervals in the real compactification. -/
structure FilledPolygon (P : PolygonExpansion D)
    (L : Fin (n + 1) → Set M) (chord : Fin (n + 1) → C(ChordInterval, M)) where
  /-- The original finite-energy solution. -/
  solution : Polygon D L chord
  /-- Its extension across the full strip-like ends. -/
  map : C(closedDisc, M)
  /-- The restriction is the original solution. -/
  map_eq : ∀ z : d.surface, map (P.embed z) = solution.toFun z
  /-- The labelled boundary arcs map into the corresponding Lagrangians. -/
  map_side : ∀ i t, map (boundaryInclusion (P.sideArc i t)) ∈ L i
  /-- The end intervals are the original chords, with orientation taken into account. -/
  map_end : ∀ i (t : ChordInterval),
    map (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) =
      chord i (if i = 0 then chordParameter (1 - (t : ℝ)) else t)

variable {P : PolygonExpansion D} {L : Fin (n + 1) → Set M}
  {chord : Fin (n + 1) → C(ChordInterval, M)}

/-- The prescribed labelled sides met by the extended polygon. -/
def FilledPolygon.sideMap (u : FilledPolygon P L chord) (i : Fin (n + 1)) :
    C(ChordInterval, L i) :=
  ⟨fun t ↦ ⟨u.map (boundaryInclusion (P.sideArc i t)), u.map_side i t⟩,
    (u.map.continuous.comp (boundaryInclusion.continuous.comp
      (P.sideArc i).continuous)).subtype_mk _⟩

/-- The class of the oriented polygon. The end intervals occur only in the ambient chain,
so the boundary operator records their chord chains as open ends. -/
def FilledPolygon.polygonClassWithLabels {O : Type} (A : O → Set M)
    (label : Fin (n + 1) → O) (u : FilledPolygon P (A ∘ label) chord) :
    ↥(PolygonClass (TopCat.of M) A) :=
  PolygonClass.ofChains (X := TopCat.of M) A
    (∑ i, (simplexChain (u.map.comp (boundarySector (P.sideArc i))) +
      simplexChain (u.map.comp (boundarySector (boundaryArc (P.beginAngle i) (P.endAngle i))))))
    (∑ i, PolygonClass.side (X := TopCat.of M) A (label i) 1
      (simplexChain ((u.sideMap i).comp orientedEdge)))

/-- The oriented polygon class with one distinct boundary label for each side. -/
def FilledPolygon.polygonClass (u : FilledPolygon P L chord) :
    ↥(PolygonClass (TopCat.of M) L) :=
  polygonClassWithLabels L id u

end JainFirst.Floer
