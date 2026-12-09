module

public import JainFirst.NativeInterface.V2.OneNodeClusterClassification
public import JainFirst.NativeInterface.V2.TriangleRepresentativeTransport
import all JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V5.Cards.ClassInvariantDomains
import all JainFirst.Floer.GeometricCounts

/-! Recover the actual labels of either triangle component under arbitrary rescalings. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

private def componentSideOffset : Fin 3 → Set ℝ := ![Ioi b, Iio a, Ioo a b]

private def parentSideOffset (s : ℝ) : Fin 4 → Set ℝ :=
  ![Ioi b, Iio a, Ioo a (movingMark s), Ioo (movingMark s) b]

private def chosenParentSide (v : Fin 2) (i : Fin 3) : Fin 4 :=
  ![![0, 1, 3], ![3, 1, 2]] v i

private theorem component_side_eq (i : Fin 3) :
    normalizedTriangle.side i = realCayley '' componentSideOffset i := by
  fin_cases i
  · exact triangle_side_0
  · exact triangle_side_1
  · exact triangle_side_2

private theorem parent_side_eq (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    (oneNodeParentDomain u).side i = realCayley '' parentSideOffset (scaleAt u) i := by
  rw [oneNodeParentDomain_pos u hu, gluedQuadrilateral]
  fin_cases i
  · exact quadrilateral_side_0 _ _
  · exact quadrilateral_side_1 _ _
  · exact quadrilateral_side_2 _ _
  · exact quadrilateral_side_3 _ _

private theorem gauge_on_realCayley (u : SewingParameters 1 0) (hu : SewingPositive u)
    (v : Fin 2) (t : ℝ) :
    (oneNodeSewingGauge v u).toFun (realCayley t) =
      realCayley (if v = 0 then t else a + scaleAt u * (t - a)) := by
  rw [oneNodeSewingGauge, dite_eq_left hu]
  fin_cases v
  · rfl
  · exact childGauge_realCayley _ _ _

private theorem inverseCayley_realCayley_re (t : ℝ) :
    (inverseCayley (realCayley t)).re = t := by
  change (inverseCayley (cayley (t : ℂ))).re = t
  rw [inverseCayley_cayley (show 0 ≤ (t : ℂ).im by simp), ofReal_re]

private theorem parentSideOffset_eventually (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hs₀ : Tendsto s atTop (𝓝 0)) {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (v : Fin 2) (i : Fin 3) (hlim : t₀ ∈ componentSideOffset i)
    (hI : ∀ᶠ k in atTop, t k ∈ componentSideOffset i) :
    ∀ᶠ k in atTop, (if v = 0 then t k else a + s k * (t k - a)) ∈
      parentSideOffset (s k) (chosenParentSide v i) := by
  fin_cases v
  · fin_cases i
    · exact hI
    · exact hI
    · change ∀ᶠ k in atTop, t k ∈ Ioo (movingMark (s k)) b
      have ha : a < t₀ := (show t₀ ∈ Ioo a b from hlim).1
      filter_upwards [(movingMark_tendsto hs₀).eventually_lt ht ha, hI] with k hk htk
      exact ⟨hk, (show t k ∈ Ioo a b from htk).2⟩
  · fin_cases i
    · change ∀ᶠ k in atTop, a + s k * (t k - a) ∈ Ioo (movingMark (s k)) b
      have h := (tendsto_const_nhds (x := a)).add (hs₀.mul (ht.sub_const a))
      have h' : Tendsto (fun k ↦ a + s k * (t k - a)) atTop (𝓝 a) := by
        simpa only [zero_mul, add_zero] using h
      filter_upwards [h'.eventually (Iio_mem_nhds a_lt_b), hI] with k hk htk
      have htk' : b < t k := htk
      refine ⟨?_, hk⟩
      unfold movingMark separation
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right htk' a) (hs k)]
    · change ∀ᶠ k in atTop, a + s k * (t k - a) ∈ Iio a
      filter_upwards [hI] with k htk
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (hs k) (sub_neg.mpr htk))
    · change ∀ᶠ k in atTop, a + s k * (t k - a) ∈ Ioo a (movingMark (s k))
      filter_upwards [hI] with k htk
      have htk' : t k ∈ Ioo a b := htk
      refine ⟨lt_add_of_pos_right _ (mul_pos (hs k) (sub_pos.mpr htk'.1)), ?_⟩
      unfold movingMark separation
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right htk'.2 a) (hs k)]

private theorem gauges_eventually_mem_parentSide
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (v : Fin 2) (i : Fin 3)
    {w : ℕ → Circle} {z : Circle} (hw : Tendsto w atTop (𝓝 z))
    (hz : (z : ℂ) ∈ normalizedTriangle.side i) :
    ∀ᶠ k in atTop, (oneNodeSewingGauge v (seq k)).toFun (w k : ℂ) ∈
      (oneNodeParentDomain (seq k)).side (chosenParentSide v i) := by
  let t (k : ℕ) := (inverseCayley (w k : ℂ)).re
  let t₀ := (inverseCayley (z : ℂ)).re
  have h1 := contour_ne_one (normalizedTriangle.side_subset_surface i hz)
  have hw' : Tendsto (fun k ↦ (w k : ℂ)) atTop (𝓝 (z : ℂ)) :=
    (continuous_subtype_val.tendsto z).comp hw
  have ht : Tendsto t atTop (𝓝 t₀) :=
    (Complex.continuous_re.tendsto _).comp ((inverseCayley_continuousAt h1).tendsto.comp hw')
  have readOffset (q : Circle) (hq : (q : ℂ) ∈ normalizedTriangle.side i) :
      (inverseCayley (q : ℂ)).re ∈ componentSideOffset i ∧
        realCayley ((inverseCayley (q : ℂ)).re) = (q : ℂ) := by
    rw [component_side_eq] at hq
    obtain ⟨x, hx, he⟩ := hq
    rw [← he, inverseCayley_realCayley_re]
    exact ⟨hx, rfl⟩
  have hRead : ∀ᶠ k in atTop, t k ∈ componentSideOffset i ∧ realCayley (t k) = (w k : ℂ) :=
    (eventually_mem_side_of_tendsto (tendsto_const_nhds (x := normalizedTriangle)) hw hz).mono
      fun k hk ↦ readOffset (w k) hk
  have he := parentSideOffset_eventually (fun k ↦ scaleAt (seq k)) t
    (fun k ↦ scaleAt_pos (hseq k)) (scaleAt_tendsto_zero seq hzero) ht v i
    (readOffset z hz).1 (hRead.mono fun _ hk ↦ hk.1)
  filter_upwards [he, hRead] with k hk hread
  rw [parent_side_eq _ (hseq k), ← hread.2, gauge_on_realCayley _ (hseq k)]
  exact ⟨_, hk, rfl⟩

private theorem componentLimit_forgetLabels {O : Type} {n m : ℕ}
    {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
    {ds : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
    (h : V4.ComponentLimit X Y ds d φ π) :
    V4.ComponentLimit (fun _ ↦ ()) (fun _ ↦ ()) ds d φ π :=
  ⟨h.1, h.2.1, h.2.2.1, fun i z hz ↦
    (h.2.2.2 i z hz).mono fun _ ⟨j, hj, _⟩ ↦ ⟨j, hj, rfl⟩⟩

private theorem relativeGauge_tendsto_of_same_cluster
    {O : Type} (P : Fin 4 → O) (Z Z' : Fin 3 → O)
    (ds : ℕ → PolygonDomain 3) (φ ψ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hφ : V4.ComponentLimit P Z ds normalizedTriangle φ π)
    (hψ : V4.ComponentLimit P Z' ds normalizedTriangle ψ π)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun z)) atTop (𝓝 z) := by
  have h := V4.relativeComponentRescalings_tendsto_id (n := 2) (m := 1) le_rfl
    (fun _ ↦ ()) (fun _ ↦ ()) ds normalizedTriangle ψ φ π
    (componentLimit_forgetLabels hψ) (componentLimit_forgetLabels hφ)
    {z} (isCompact_singleton) (singleton_subset_iff.mpr hz) 0
  have hU : TendstoUniformlyOn (fun k ↦ (ψ k).invFun ∘ (φ k).toFun)
      (id : ℂ → ℂ) atTop {z} := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using h
  exact hU.tendsto_at (mem_singleton z)

private theorem chosenParentSide_labels {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (v : Fin 2) (i : Fin 3) :
    FloerGeometry.sideLabels (oneNodeParentLabels X Y) (chosenParentSide v i) =
      FloerGeometry.sideLabels (![X, Y] v) i := by
  fin_cases v <;> fin_cases i <;> first | rfl | exact hleft | exact hright

/-- A normalized triangle limit has exactly the cluster and labels of one
of the two actual components, for every rescaling that realizes the limit. -/
theorem oneNodeNormalizedComponentLimit_recovers {O : Type}
    (X Y Z : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hφ : V4.ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) normalizedTriangle φ π) :
    ∃ v : Fin 2, π = oneNodeCluster v ∧ Z = ![X, Y] v := by
  obtain ⟨v, hπ⟩ :=
    oneNodeComponentLimit_cluster_eq_root_or_child X Y Z seq hseq hzero normalizedTriangle φ π hφ
  subst π
  refine ⟨v, rfl, ?_⟩
  let ds (k : ℕ) := oneNodeParentDomain (seq k)
  let ψ (k : ℕ) := oneNodeSewingGauge v (seq k)
  have hψ := oneNodeSewingGauge_componentLimit X Y hleft hright seq hseq hzero v
  have hlabels (i : Fin 3) :
      FloerGeometry.sideLabels Z i = FloerGeometry.sideLabels (![X, Y] v) i := by
    obtain ⟨θ, hθlo, hθhi⟩ := exists_between (Floer.V5.sideStart_lt normalizedTriangle i)
    let z : Circle := Circle.exp θ
    have hz : (z : ℂ) ∈ normalizedTriangle.side i := ⟨θ, ⟨hθlo, hθhi⟩, rfl⟩
    let w (k : ℕ) : Circle :=
      ⟨(ψ k).invFun ((φ k).toFun z), (ψ k).symm.boundary ((φ k).boundary z.property)⟩
    have hw : Tendsto w atTop (𝓝 z) := tendsto_subtype_rng.2
      (relativeGauge_tendsto_of_same_cluster (oneNodeParentLabels X Y) Z (![X, Y] v)
        ds φ ψ (oneNodeCluster v) hφ hψ (normalizedTriangle.side_subset_surface i hz))
    have hc := gauges_eventually_mem_parentSide seq hseq hzero v i hw hz
    apply (eventually_const (f := (atTop : Filter ℕ))).mp
    filter_upwards [hc, hφ.2.2.2 i _ hz] with k hside hlabel
    change (ψ k).toFun ((ψ k).invFun ((φ k).toFun z)) ∈
      (ds k).side (chosenParentSide v i) at hside
    rw [(ψ k).inverse.2 ((φ k).mapsTo_closed (sphere_subset_closedBall z.property))] at hside
    obtain ⟨j, hj, h⟩ := hlabel
    rw [side_index_eq (ds k) hj hside] at h
    exact h.symm.trans (chosenParentSide_labels X Y hleft hright v i)
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [FloerGeometry.sideLabels, Fin.cases_zero] using hlabels 0
  · simpa only [FloerGeometry.sideLabels, Fin.cases_succ] using hlabels j.succ

/-- The same cluster and label recovery for an arbitrary triangle representative. -/
theorem oneNodeTriangleComponentLimit_recovers {O : Type}
    (X Y Z : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (d : PolygonDomain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hφ : V4.ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    ∃ v : Fin 2, π = oneNodeCluster v ∧ Z = ![X, Y] v := by
  have h' := componentLimit_changeRepresentative (triangleNormalizer d).symm
    (triangleNormalizer_inv_puncture d) (fun i z hz ↦ by
      change (triangleNormalizer d).invFun z ∈ d.side i
      rw [← triangleNormalizer_inv_image_side d i]
      exact mem_image_of_mem _ hz) hφ
  exact oneNodeNormalizedComponentLimit_recovers X Y Z hleft hright seq hseq hzero _ π h'

end JainFirst.NativeInterface.V2
