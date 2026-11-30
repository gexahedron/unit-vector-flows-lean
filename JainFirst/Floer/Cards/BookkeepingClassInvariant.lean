module

public import JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.GeometricCounts

/-!
# First reductions for the class invariance of configurations

The compactified map of a filled polygon is determined by the solution, since the expanded
source is dense in the closed disc. Hence the polygon class of a configuration depends only on
its marked domain and its solution on the punctured surface. This settles
`FloerGeometry.ClassInvariant` for reparametrizations whose domains coincide and whose
solutions agree on the punctured surface; the general case needs the continuous extension of
the change of source over the end intervals.
-/

public noncomputable section

open Function Set Metric TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

/-- Points of the open disc are not on the end intervals of an expansion. -/
theorem PolygonExpansion.mem_range_embed_of_norm_lt_one (P : PolygonExpansion D)
    (z : closedDisc) (hz : ‖(z : ℂ)‖ < 1) : z ∈ range P.embed := by
  rw [P.range_embed]
  simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
  intro i t ht
  have hn := mem_sphere_zero_iff_norm.mp (boundaryArc (P.beginAngle i) (P.endAngle i) t).property
  have : ((boundaryInclusion.comp (boundaryArc (P.beginAngle i) (P.endAngle i))) t : ℂ) =
      (boundaryArc (P.beginAngle i) (P.endAngle i) t : ℂ) := rfl
  rw [ht] at this
  rw [this] at hz
  exact (lt_irrefl _ (hn ▸ hz))

/-- The expanded punctured surface is dense in the compactified disc. -/
theorem PolygonExpansion.dense_range_embed (P : PolygonExpansion D) :
    Dense (range P.embed) := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_half_pos
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  have hb : ‖((1 - δ : ℝ) : ℂ) * (z : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg (z : ℂ)]
  let b : closedDisc := ⟨((1 - δ : ℝ) : ℂ) * (z : ℂ), mem_closedBall_zero_iff.mpr hb.le⟩
  refine ⟨b, P.mem_range_embed_of_norm_lt_one b hb, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  have : (z : ℂ) - ((1 - δ : ℝ) : ℂ) * (z : ℂ) = (δ : ℂ) * (z : ℂ) := by push_cast; ring
  change ‖(z : ℂ) - ((1 - δ : ℝ) : ℂ) * (z : ℂ)‖ < ε
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
  calc δ * ‖(z : ℂ)‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hz1 hδ0.le
    _ = δ := mul_one δ
    _ ≤ ε / 2 := min_le_left _ _
    _ < ε := half_lt_self hε

variable {P : PolygonExpansion D} {L : Fin (n + 1) → Set M}
  {chord : Fin (n + 1) → C(ChordInterval, M)}

/-- The compactified map of a filled polygon is determined by the solution on the
punctured surface. -/
theorem FilledPolygon.map_eq_of_eqOn (u w : FilledPolygon P L chord)
    (h : EqOn u.solution.toFun w.solution.toFun d.surface) : u.map = w.map := by
  have hdense := P.dense_range_embed
  ext z
  have heq : EqOn u.map w.map (range P.embed) := by
    rintro _ ⟨y, rfl⟩
    rw [u.map_eq, w.map_eq]
    exact h y.property
  exact congrFun (Continuous.ext_on hdense u.map.continuous w.map.continuous heq) z

/-- The class of a filled polygon is determined by the solution on the punctured surface. -/
theorem FilledPolygon.polygonClassWithLabels_eq_of_eqOn (A : O → Set M)
    (label : Fin (n + 1) → O) (u w : FilledPolygon P (A ∘ label) chord)
    (h : EqOn u.solution.toFun w.solution.toFun d.surface) :
    u.polygonClassWithLabels A label = w.polygonClassWithLabels A label := by
  have hmap := u.map_eq_of_eqOn w h
  unfold FilledPolygon.polygonClassWithLabels FilledPolygon.sideMap
  simp only [hmap]

namespace FloerGeometry

variable {L : O → Set M} (D : FloerGeometry (form := form) L) (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Configurations on the same marked domain whose solutions agree on the punctured surface
have the same class. -/
theorem configurationClass_eq_of_eqOn (u v : D.Configurations X x z)
    (hd : u.val.1 = v.val.1)
    (h : EqOn u.val.2.solution.toFun v.val.2.solution.toFun u.val.1.surface) :
    D.configurationClass X x z u = D.configurationClass X x z v := by
  obtain ⟨⟨d, u⟩, hu⟩ := u
  obtain ⟨⟨d', v⟩, hv⟩ := v
  obtain rfl : d = d' := hd
  exact congrArg (fun c ↦ c - outputReversalClass L z.val)
    (FilledPolygon.polygonClassWithLabels_eq_of_eqOn L (sideLabels X) u v h)

/-- The class invariance holds for every reparametrization relating configurations on the
same marked domain by an automorphism that is the identity on the punctured surface. -/
theorem configurationClass_eq_of_reparametrization_id (u v : D.Configurations X x z)
    (hd : u.val.1 = v.val.1) (f : DiscAutomorphism)
    (hf : EqOn f.toFun id u.val.1.surface)
    (huv : EqOn u.val.2.solution.toFun (v.val.2.solution.toFun ∘ f.toFun) u.val.1.surface) :
    D.configurationClass X x z u = D.configurationClass X x z v := by
  refine D.configurationClass_eq_of_eqOn X x z u v hd fun w hw ↦ ?_
  rw [huv hw, comp_apply, hf hw, id]

end FloerGeometry

end JainFirst.Floer
