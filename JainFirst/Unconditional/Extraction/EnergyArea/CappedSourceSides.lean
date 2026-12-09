module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceCollapse
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import all JainFirst.Floer.PolygonFilling

/-!
# Labelled sides of the capped source collapse

The radial readjustment sends each open boundary side to the same original
side before expansion. Continuity then includes the two seam endpoints.
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

private theorem embed_mem_recapSide (Q : PolygonExpansion D) (i : Fin (n + 1))
    {w : d.surface} (hw : (w : ℂ) ∈ d.side i) : Q.embed w ∈ Q.sideSet i := by
  let lower := if i.val = 0 then Q.endAngle (Fin.last n) - 2 * Real.pi
    else Q.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have he : (Q.embed w : ℂ) ∈ (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ''
      Ioo lower (Q.beginAngle i) := by
    rw [← Q.side_embed i]
    exact ⟨w, hw, rfl⟩
  obtain ⟨θ, hθ, he⟩ := he
  have hℓ : lower < Q.beginAngle i := (Q.sideArc_angleBounds i).1
  let t : ChordInterval := ⟨(θ - lower) / (Q.beginAngle i - lower),
    div_nonneg (sub_nonneg.mpr hθ.1.le) (sub_nonneg.mpr hℓ.le),
    (div_le_one (sub_pos.mpr hℓ)).2 (by linarith [hθ.2])⟩
  refine ⟨t, Subtype.ext ?_⟩
  change Complex.exp (((lower + (Q.beginAngle i - lower) * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
      (Q.embed w : ℂ)
  have ht : lower + (Q.beginAngle i - lower) * (t : ℝ) = θ := by
    dsimp [t]
    rw [← mul_div_assoc, mul_comm (Q.beginAngle i - lower),
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hℓ.ne')]
    ring
  rwa [ht]

private theorem originalEndCollar_mem_sameSide {j : Fin (n + 1)}
    (r r' t : ChordInterval) (hr' : r' ≠ 0) (hrr : (r' : ℝ) ≤ r)
    (ht : t = 0 ∨ t = 1) {i : Fin (n + 1)}
    (hi : (originalEndCollar (D.endChart j) (r, t) : ℂ) ∈ d.side i) :
    (originalEndCollar (D.endChart j) (r', t) : ℂ) ∈ d.side i := by
  let c : C(ChordInterval, ℂ) := ⟨fun s ↦ originalEndCollar (D.endChart j) (s, t),
    continuous_subtype_val.comp ((originalEndCollar (D.endChart j)).continuous.comp
      (continuous_id.prodMk continuous_const))⟩
  let K := c '' Icc r' r
  have hK : IsCompact K := isCompact_Icc.image c.continuous
  have hconn : IsPreconnected K := isPreconnected_Icc.image _ c.continuous.continuousOn
  have hpos : 0 < (r' : ℝ) := lt_of_le_of_ne r'.property.1 (fun h ↦ hr' (Subtype.ext h.symm))
  have hS : K ⊆ d.surface ∩ discBoundary := by
    rintro z ⟨s, hs, rfl⟩
    have hs₀ : s ≠ 0 := fun h ↦ (hpos.trans_le hs.1).ne' (congrArg Subtype.val h)
    have hq : (s,t).1 ≠ (0 : ChordInterval) := hs₀
    refine ⟨?_, originalEndCollar_at_side (D.endChart j) hq ht⟩
    change (originalEndCollar (D.endChart j) (s,t) : ℂ) ∈ d.surface
    rw [originalEndCollar_eq_chart (D.endChart j) hq]
    exact (D.endChart j).mapsTo_surface (collarStripPoint_mem j (s,t))
  have hmeet : (K ∩ d.side i).Nonempty :=
    ⟨c r, ⟨r, ⟨hrr, le_rfl⟩, rfl⟩, hi⟩
  exact DiscBoundaryExpansion.compact_preconnected_subset_originalSide d hK hconn hS hmeet
    ⟨r', ⟨le_rfl, hrr⟩, rfl⟩

/-- A side curve avoiding the closed caps on its open interval is carried by the
smooth-time collapse into the corresponding expanded closed side. -/
theorem recapCollapse_mapsTo_sideSet (Q : PolygonExpansion D) (i : Fin (n + 1))
    (p : C(ChordInterval, closedDisc)) (hp : ∀ t, (p t : ℂ) ∈ d.side i)
    {K : Set ℂ} (hKs : K ⊆ d.surface)
    (hCover : ∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ j q,
      q ∈ endHalfStrip (decide (j = 0)) ∧ (D.endChart j).toFun q = (z : ℂ))
    (b : Fin (n + 1) → ℝ) (hb : ∀ j, b j ≤ 1 / 2) (L : ℝ)
    (hL : ∀ j, Real.exp (-L) < b j) (f : C(closedDisc, closedDisc))
    (hCore : ∀ z : K, f ⟨z, (hKs z.property).1⟩ = Q.embed ⟨z, hKs z.property⟩)
    (hCollar : ∀ j r t, f (originalEndCollar (D.endChart j) (r,t)) =
      Q.endCollar j (collapsedCollarRadius (b j) (Real.exp (-L)) r, sourceRecapCollarTime L r t))
    (hAvoid : ∀ t ∈ Ioo (0 : ChordInterval) 1, ∀ j (r s : ChordInterval), (r : ℝ) ≤ Real.exp (-L) →
      (originalEndCollar (D.endChart j) (r,s) : ℂ) ≠ (p t : ℂ)) :
    ∀ t, f (p t) ∈ Q.sideSet i := by
  have hOpen : Ioo (0 : ChordInterval) 1 ⊆ (f.comp p) ⁻¹' Q.sideSet i := by
    intro t ht
    have hZ : (p t : ℂ) ∈ d.surface ∩ discBoundary := by
      rw [← DiscBoundaryExpansion.originalSides_partition d]
      exact mem_iUnion.2 ⟨i, hp t⟩
    change f (p t) ∈ Q.sideSet i
    rcases hCover ⟨p t, hZ.1⟩ with hK | ⟨j, q, hq, he⟩
    · have h := hCore ⟨p t, hK⟩
      change f (p t) = Q.embed ⟨p t, hZ.1⟩ at h
      rw [h]
      exact embed_mem_recapSide Q i (hp t)
    · obtain ⟨⟨r,s⟩, hr, hc⟩ := exists_originalEndCollar_eq (D.endChart j) hq
      have hc' : (originalEndCollar (D.endChart j) (r,s) : ℂ) = (p t : ℂ) :=
        hc.trans he
      have hR : Real.exp (-L) < (r : ℝ) := lt_of_not_ge fun h ↦ hAvoid t ht j r s h hc'
      have hc'' : originalEndCollar (D.endChart j) (r,s) = p t := Subtype.ext hc'
      rw [← hc'', hCollar, sourceRecapCollarTime_eq_time hR.le]
      let r' := collapsedCollarRadius (b j) (Real.exp (-L)) r
      have hr' : r' ≠ 0 := collapsedCollarRadius_ne_zero (Real.exp_pos _).le (hL j) hR
      rw [Q.endCollar_of_ne j hr']
      apply embed_mem_recapSide Q i
      change (D.endChart j).positivePoint (-Real.log (r' : ℝ)) s ∈ d.side i
      rw [← originalEndCollar_of_ne (D.endChart j) hr' s]
      by_cases hbr : b j ≤ (r : ℝ)
      · rw [show r' = r from collapsedCollarRadius_eq_self (Real.exp_pos _).le (hL j) hbr, hc']
        exact hp t
      · have htEnd := collarBoundary_time_end (D.endChart j) hr
          ((lt_of_not_ge hbr).trans_le ((hb j).trans (by norm_num))) (hc'.symm ▸ hZ.2)
        exact originalEndCollar_mem_sameSide r r' s hr' (collapsedCollarRadius_le _ _ _) htEnd
          (hc'.symm ▸ hp t)
  have hC : IsClosed ((f.comp p) ⁻¹' Q.sideSet i) :=
    (isCompact_range (boundaryInclusion.comp (Q.sideArc i)).continuous).isClosed.preimage
      (f.comp p).continuous
  have h' := closure_minimal hOpen hC
  rw [closure_Ioo zero_ne_one, ← unitInterval.univ_eq_Icc] at h'
  exact fun t ↦ h' (mem_univ t)

open NativeInterface.PolygonEndLocalization (signedEndLength)

/-- Away from the short collars where the cap time changes, the filled map
agrees with the original punctured map. -/
theorem recapSourceMap_eq_original_of_no_shortCollar
    (coord : ∀ j, ClosedEndCoordinates (D.endChart j)) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (γ : Fin (n + 1) → ℝ → M) (u : ℂ → M)
    (hexact : ∀ j (q : ℝ × ℝ), q ∈ endHalfStrip (decide (j = 0)) → A < signedEndLength j q →
      u ((D.endChart j).toFun q) = γ j (sourceEndTime j q))
    {z : ℂ} (hz : z ∈ d.surface)
    (hAvoid : ∀ j (r s : ChordInterval), (r : ℝ) < Real.exp (-(L + 1)) →
      (originalEndCollar (D.endChart j) (r,s) : ℂ) ≠ z) :
    recapSourceMap D coord A L γ u z = u z := by
  apply recapSourceMap_eq_original_of_depth_le D coord hA hexact hz
  intro j
  by_contra! h
  have hd : z ∈ sourceDeepCollar D coord (L + 1) j := ⟨hz,h⟩
  have hq := sourceDeepCollar_mem_chart D coord (by linarith : 0 ≤ L + 1) hd
  have hb := (coord j).chart_toFun z hz hq
  obtain ⟨⟨r,s⟩, hr, hq⟩ := exists_originalEndCollar_eq (D.endChart j) hq
  have he := hq.trans hb
  have hs : (r,s).1 ≠ (0 : ChordInterval) := hr
  have hread : (coord j).toFun z = collarStripPoint j (r,s) := by
    rw [← he, originalEndCollar_eq_chart (D.endChart j) hs,
      (coord j).toFun_chart _ (collarStripPoint_mem j (r,s))]
  rw [hread, signedEndLength_collarStripPoint] at h
  have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h ↦ hr (Subtype.ext h.symm))
  have hr' : (r : ℝ) < Real.exp (-(L + 1)) := by
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact hAvoid j r s hr' he

end JainFirst.Unconditional.Extraction.EnergyArea
