module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionEquation
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! The autonomous equation of the actual negative polygon end. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T

section Actual

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L)
  (hform : form.IsNondegenerate) {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)

include hform

/-- The original flow-transported output end is smooth on its actual closed tail. -/
theorem contMDiffOn_polygonEndFlow_negative_closed (hi : i = 0) {a : ℝ} (ha : 0 ≤ a) :
    ContMDiffOn P I ∞ v (Iic (-a) ×ˢ T) :=
  (contMDiffOn_polygonEndFlow D hform X d u i).mono (by
    intro q hq
    exact ⟨by simpa [hi] using hq.1.trans (neg_nonpos.mpr ha), hq.2⟩)

/-- The autonomous structure identity along the original output tail gives
the actual negative equation on the full closed width. -/
theorem eventually_polygonEndFlow_cr_negative_closed (hD : D.MatchesEnds) (hi : i = 0)
    (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, ∀ w : TangentSpace I (v (s, t)),
      chordFlowPulledStructure B hform (v (s, t)) t w = J (v (s, t)) w) :
    ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0)) := by
  apply eventually_negativeHalfStrip_cr_closed
    (contMDiffOn_polygonEndFlow_negative_closed D hform X d u i hi zero_le_one) J
  filter_upwards [hJ, eventually_lt_atBot (0 : ℝ)] with s hjs hs t ht
  have hz : (s, t) ∈ interior (endHalfStrip (decide (i = 0))) :=
    (mem_interior_endHalfStrip_iff _ _).2 ⟨by simpa [hi] using hs, ht⟩
  exact (polygonEndFlow_equation D hD hform X d u i hz).trans
    (hjs t (Ioo_subset_Icc_self ht) _)

end Actual

section Round

variable {Indices O : Type} [Fintype Indices]

variable {L : O → Set (Indices → UnitSphere)}
  (A : FloerGeometry (form := sphereProductForm Indices) L) (hA : A.MatchesEnds)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set (Indices → UnitSphere)}
  {ends : Fin (n + 1) → C(ChordInterval, Indices → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "B" => A.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (A.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)

include hA

/-- A round neighbourhood of the prescribed output chord graph makes the
actual output equation round up to both original edges. -/
theorem eventually_polygonEndFlow_round_cr_negative_closed (hi : i = 0) (a : Indices → Vec3)
    (hB : chordVectorField B = fun _ ↦
      (sphereProductForm Indices).hamiltonianVectorField (sphereProductHeight a))
    {U : Set (ℝ × (Indices → UnitSphere))} (hU : IsOpen U)
    (hg : ∀ t : ChordInterval, (t.val, ends i t) ∈ U)
    (hJ : ∀ p ∈ U, (A.stripDataAtEnd X i).complexStructure.tangentEndomorphism p =
      (potentialProductStructure Indices).toEndomorphism p.2) :
    ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      mfderivWithin P (sphereProductModel Indices) v S (s, t) (0, 1) =
        potentialProductStructure Indices (v (s, t))
          (mfderivWithin P (sphereProductModel Indices) v S (s, t) (1, 0)) := by
  have hσ := (sphereProductForm_isSymplectic Indices).isNondegenerate
  apply eventually_polygonEndFlow_cr_negative_closed A hσ X d u i hA hi
    (potentialProductStructure Indices)
  have hlim : TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ (u.toFun ∘ e) (s, t)) (ends i) atBot univ := by
    simpa [endFilter, hi] using u.asymptotic i
  filter_upwards [eventually_endGraph_mem_of_uniformLimit (ends i) hlim hU hg] with s hs t ht w
  apply chordFlowPulledStructure_eq_round_at_height B a hB t (v (s, t)) ?_ w
  have hmem : (t, chordFlow B 0 t (v (s, t))) ∈ U := by
    rw [chordFlowRawEnd_recover B hσ (u.toFun ∘ e) (s, t)]
    exact hs t ht
  exact hJ _ hmem

end Round

end JainFirst.Floer.V4
