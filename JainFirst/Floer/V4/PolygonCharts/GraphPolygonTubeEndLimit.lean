module

public import JainFirst.GraphNativeStripConcentration

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.Analysis.CompactFiberFirstJet
public import JainFirst.NativeInterface.PolygonValueEndLimit
import all JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! On the actual graph tube, vanishing completed displacement preserves
the original limiting chord on the entire closed transverse interval. -/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator NNReal Topology

namespace JainFirst.Floer.V4

open NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))

theorem exists_graphPolygonTube_dist_le_displacement {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > (0 : ℝ), ∀ w ∈ d.surface, ∀ v : Fibre, ‖v‖ ≤ r →
      dist (A.tube G φ labels (w,v)) (u w) ≤ C * ‖v‖ := by
  let χ := graphPolygonRotationParameters (ι := Fin (n+1)) (E := E)
  let K : Set Feature := range χ
  have hK : IsCompact K := isCompact_range χ.continuous
  let Q := graphPolygonTransportAmbient G φ labels (u 0)
  obtain ⟨C,hC,hBound⟩ := JainFirst.Analysis.exists_fiberDifference_firstJet_bound Q univ isOpen_univ
    (ρ := r+1) (by linarith) (contDiff_graphPolygonTransportAmbient G φ labels (u 0)).contDiffOn
    K hK (subset_univ K) hr (by linarith) (A := 0) le_rfl
  refine ⟨C,hC,fun w hw v hv ↦ ?_⟩
  have hF : A.features w ∈ K := A.features_range_subset (mem_range_self w)
  have h := hBound (A.features w) hF v hv (0 : Feature) (0 : Fibre) (by simp)
  have hm : ‖Q (A.features w,v) - Q (A.features w,0)‖ ≤ C * ‖v‖ := by
    simpa only [map_zero,Prod.mk_zero_zero,norm_zero,add_zero] using h
  have h₁ : Q (A.features w,v) = sphereProductInclusion D (A.tube G φ labels (w,v)) :=
    congrFun (A.transportAmbient_eq_tube G φ labels w) v
  have h₀ : Q (A.features w,0) = sphereProductInclusion D (u w) :=
    (congrFun (A.transportAmbient_eq_tube G φ labels w) 0).trans
      (congrArg (sphereProductInclusion D) (A.tube_zero G φ labels hw))
  rw [h₁,h₀,← dist_eq_norm] at hm
  rwa [(sphereProductInclusion_isometry D).dist_eq] at hm

theorem tendstoUniformlyOn_graphPolygonTube_end
    {form : SmoothTwoForm Iₛ P} (Q : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
    {δ : ℝ} (hδ : 0 < δ) (hC : CylindricalOnEnds Q S δ)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {F : Fin (n+1) → ℂ → Submodule ℝ Fibre}
    (T : PolygonValueTube (I := Iₛ) (M := P) d S F p) (hT : T.tube = A.tube G φ labels)
    (b : PolygonW1p S d F p) (i : Fin (n+1)) (g : C(ChordInterval,P))
    (hg : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u ((Q.endChart i).toFun (s,t))) g
      (endFilter (decide (i = 0))) univ) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦ T.map b ((Q.endChart i).toFun (s,t))) g
      (endFilter (decide (i = 0))) univ := by
  obtain ⟨C,hCpos,hBound⟩ := exists_graphPolygonTube_dist_le_displacement G φ labels A
    (r := ‖T.read b‖) (norm_nonneg _)
  have hSmall := Metric.tendstoUniformlyOn_iff.1 (T.tendstoUniformlyOn_valueAt_end Q hS hδ hC hp b i)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg (ε/2) (half_pos hε),
    hSmall (ε/(2*C)) (div_pos hε (by positivity)),eventually_mem_endHalfStrip (decide (i = 0))]
    with s hs hsm hIn t ht
  let w := (Q.endChart i).toFun (s,t)
  have hws : w ∈ d.surface := (Q.endChart i).mapsTo_surface (hIn t.val t.property)
  have hN : ‖T.valueAt b w‖ ≤ ‖T.read b‖ := by
    rw [T.valueAt_eq hws]
    exact (T.read b).norm_coe_le_norm ⟨w,hws⟩
  have hSmall' : ‖T.valueAt b w‖ < ε/(2*C) := by
    simpa only [dist_zero_left,dist_zero_right] using hsm t ht
  have hMap : dist (T.map b w) (u w) < ε/2 := by
    rw [PolygonValueTube.map,hT]
    refine (hBound w hws _ hN).trans_lt ?_
    calc
      C * ‖T.valueAt b w‖ < C * (ε/(2*C)) := mul_lt_mul_of_pos_left hSmall' hCpos
      _ = ε/2 := by field_simp
  have hU : dist (g t) (u w) < ε/2 := hs t ht
  exact (dist_triangle _ (u w) _).trans_lt (by linarith [dist_comm (u w) (T.map b w)])

end JainFirst.Floer.V4
