module

public import JainFirst.NativeInterface.V2.CommonOutputSewingClassification
public import JainFirst.NativeInterface.V2.CommonOutputSewingEnds
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.CommonOutputSewingEnds
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.TriangleGauge
import JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.GeometricCounts

/-! Both actual common-output gauges realize their labelled triangle limits. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private def rawMarks (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : RealBoundaryMarks 2 :=
  ⟨mergedCoordinate normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr,
    mergedCoordinate_strictMono normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr hr'⟩

private theorem rawMarks_coordinate (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (rawMarks r hr hr').coordinate = ![a, b, b + secondInputDilation r hr * (b - a)] :=
  rawCoordinates r hr

private def triangleMarks : RealBoundaryMarks 1 :=
  ⟨finiteCoordinate normalizedTriangle, coordinate_strictMono normalizedTriangle⟩

private theorem triangleMarks_coordinate : triangleMarks.coordinate = ![a, b] := by
  funext i
  fin_cases i
  · exact coordinate_first
  · exact coordinate_second

private theorem triangleMarks_domain : triangleMarks.domain = normalizedTriangle := by
  apply domain_eq_of_reflection_angles
  funext i
  fin_cases i
  · rfl
  · change boundaryCayleyAngle (triangleMarks.coordinate 0) = _
    rw [triangleMarks_coordinate]
    exact boundaryCayleyAngle_a
  · change boundaryCayleyAngle (triangleMarks.coordinate 1) = _
    rw [triangleMarks_coordinate]
    exact boundaryCayleyAngle_b

private theorem secondInputDilation_tendsto (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (hzero : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k ↦ secondInputDilation (r k) (hr k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (secondInputDilation_pos (r k) (hr k)).le)
    (fun k ↦ secondInputDilation_le_two_mul (r k) (hr k)) ?_
  simpa only [mul_zero] using hzero.const_mul 2

private theorem rawRootComponentLimit {O : Type} (X Y : Fin 3 → O)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2) (hzero : Tendsto r atTop (𝓝 0)) :
    V4.ComponentLimit (oneNodeSecondParentLabels X Y) X
      (fun k ↦ rawSecondInputParent (r k) (hr k) (hr' k)) normalizedTriangle
      (fun _ ↦ outputFrame normalizedTriangle) (secondInputCluster 0) := by
  let ms (k : ℕ) := rawMarks (r k) (hr k) (hr' k)
  let π : Fin 4 → Fin 3 := ![0,1,2,2]
  let j : Fin 3 → Fin 4 := ![0,1,2]
  have he : secondInputCluster 0 = π := by funext i; fin_cases i <;> rfl
  rw [he, ← triangleMarks_domain]
  change V4.ComponentLimit (oneNodeSecondParentLabels X Y) X (fun k ↦ (ms k).domain)
    triangleMarks.domain (fun _ ↦ outputFrame normalizedTriangle) π
  have hm : Tendsto (fun k ↦ b + secondInputDilation (r k) (hr k) * (b - a)) atTop (𝓝 b) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := b)).add
      ((secondInputDilation_tendsto r hr hzero).mul_const (b - a))
  refine RealBoundaryMarks.componentLimit _ _ ms triangleMarks (fun _ ↦ outputFrame normalizedTriangle)
    (fun _ ↦ id) (fun _ x ↦ triangle_outputFrame_toFun _) π j (by decide) rfl ?_ ?_ ?_
  · intro i
    simp only [triangle_outputFrame_invFun]
    fin_cases i
    · change Tendsto (fun k ↦ (ms k).domain.puncture 0) atTop (𝓝 (triangleMarks.domain.puncture 0))
      simp only [RealBoundaryMarks.puncture_zero]
      exact tendsto_const_nhds
    · change Tendsto (fun k ↦ (ms k).domain.puncture (0 : Fin 3).succ) atTop
        (𝓝 (triangleMarks.domain.puncture (0 : Fin 2).succ))
      simp only [RealBoundaryMarks.puncture_succ, ms, rawMarks_coordinate, triangleMarks_coordinate]
      exact tendsto_const_nhds
    · change Tendsto (fun k ↦ (ms k).domain.puncture (1 : Fin 3).succ) atTop
        (𝓝 (triangleMarks.domain.puncture (1 : Fin 2).succ))
      simp only [RealBoundaryMarks.puncture_succ, ms, rawMarks_coordinate, triangleMarks_coordinate]
      exact tendsto_const_nhds
    · change Tendsto (fun k ↦ (ms k).domain.puncture (2 : Fin 3).succ) atTop
        (𝓝 (triangleMarks.domain.puncture (1 : Fin 2).succ))
      simp only [RealBoundaryMarks.puncture_succ, ms, rawMarks_coordinate, triangleMarks_coordinate]
      exact (continuousAt_realCayley b).tendsto.comp hm
  · intro i x hx
    fin_cases i
    · change triangleMarks.coordinate 1 < x at hx
      rw [triangleMarks_coordinate] at hx
      filter_upwards [hm.eventually (Iio_mem_nhds hx)] with k hk
      change (ms k).coordinate 2 < x
      simp only [ms, rawMarks_coordinate]
      exact hk
    · change x < triangleMarks.coordinate 0 at hx
      rw [triangleMarks_coordinate] at hx
      filter_upwards with k
      change x < (ms k).coordinate 0
      simp only [ms, rawMarks_coordinate]
      exact hx
    · change x ∈ Ioo (triangleMarks.coordinate 0) (triangleMarks.coordinate 1) at hx
      rw [triangleMarks_coordinate] at hx
      filter_upwards with k
      change x ∈ Ioo ((ms k).coordinate 0) ((ms k).coordinate 1)
      simp only [ms, rawMarks_coordinate]
      exact hx
  · intro i
    fin_cases i <;> rfl

private def pulledMarks (s : ℝ) (hs : 0 < s) : RealBoundaryMarks 2 where
  coordinate := ![a - (b - a) / s, a, b]
  ordered := by
    have h : a - (b - a) / s < a := sub_lt_self _ (div_pos (sub_pos.mpr a_lt_b) hs)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a_lt_b, h.trans a_lt_b]

private theorem realBoundaryPoint_tendsto_atBot : Tendsto realBoundaryPoint atBot (𝓝 1) := by
  have hArc : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hθ : Tendsto boundaryCayleyAngle atBot (𝓝 0) := by
    change Tendsto (fun x : ℝ ↦ 2 * (Real.arctan x + Real.pi / 2)) atBot (𝓝 0)
    simpa only [neg_add_cancel, mul_zero] using
      (hArc.add_const (Real.pi / 2)).const_mul 2
  have hc : Continuous phase := by unfold phase; fun_prop
  have h := hc.continuousAt.tendsto.comp hθ
  have hphase : phase 0 = 1 := by simp [phase]
  rw [hphase] at h
  exact h.congr phase_boundaryCayleyAngle

private theorem pulledFirst_tendsto (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hZero : Tendsto s atTop (𝓝 0)) : Tendsto (fun k ↦ a - (b - a) / s k) atTop atBot := by
  have hS : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hZero, Eventually.of_forall hs⟩
  have hM := hS.inv_tendsto_nhdsGT_zero.atTop_mul_const (sub_pos.mpr a_lt_b)
  refine tendsto_atBot.2 fun x ↦ ?_
  filter_upwards [hM.eventually_ge_atTop (a - x)] with k hk
  change a - x ≤ (s k)⁻¹ * (b - a) at hk
  rw [div_eq_mul_inv, mul_comm (b - a)]
  linarith

private theorem rawChildComponentLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2) (hzero : Tendsto r atTop (𝓝 0)) :
    V4.ComponentLimit (oneNodeSecondParentLabels X Y) Y
      (fun k ↦ rawSecondInputParent (r k) (hr k) (hr' k)) normalizedTriangle
      (fun k ↦ rawChildGauge (r k) (hr k)) (secondInputCluster 1) := by
  let s (k : ℕ) := secondInputDilation (r k) (hr k)
  have hs (k) : 0 < s k := secondInputDilation_pos (r k) (hr k)
  let ms (k : ℕ) := rawMarks (r k) (hr k) (hr' k)
  let ps (k : ℕ) := pulledMarks (s k) (hs k)
  let π : Fin 4 → Fin 3 := ![0,0,1,2]
  let j : Fin 3 → Fin 4 := ![0,2,3]
  have he : secondInputCluster 1 = π := by funext i; fin_cases i <;> rfl
  have hp := pulledFirst_tendsto s hs (secondInputDilation_tendsto r hr hzero)
  have H : V4.ComponentLimit (oneNodeSecondParentLabels X Y) Y (fun k ↦ (ms k).domain)
      triangleMarks.domain (fun k ↦ (affine (r k) (hr k)).gauge) π := by
    refine RealBoundaryMarks.componentLimit_of_affine _ _ ms ps triangleMarks (fun k ↦ affine (r k) (hr k))
      ?_ π j (by decide) rfl ?_ ?_ ?_
    · intro k i
      simp only [ms, rawMarks_coordinate]
      change _ = s k * (ps k).coordinate i + (affine (r k) (hr k)).offset
      rw [affine_offset]
      fin_cases i
      · change a = s k * (a - (b - a) / s k) + (b - s k * a)
        field_simp [(hs k).ne']
        ring
      · change b = s k * a + (b - s k * a)
        ring
      · change b + s k * (b - a) = s k * b + (b - s k * a)
        ring
    · intro i
      fin_cases i
      · change Tendsto (fun k ↦ (ps k).domain.puncture 0) atTop (𝓝 (triangleMarks.domain.puncture 0))
        simp only [RealBoundaryMarks.puncture_zero]
        exact tendsto_const_nhds
      · change Tendsto (fun k ↦ (ps k).domain.puncture (0 : Fin 3).succ) atTop (𝓝 (triangleMarks.domain.puncture 0))
        simp only [RealBoundaryMarks.puncture_succ, RealBoundaryMarks.puncture_zero, ps, pulledMarks]
        exact realBoundaryPoint_tendsto_atBot.comp hp
      · change Tendsto (fun k ↦ (ps k).domain.puncture (1 : Fin 3).succ) atTop
          (𝓝 (triangleMarks.domain.puncture (0 : Fin 2).succ))
        simp only [RealBoundaryMarks.puncture_succ, ps, pulledMarks, triangleMarks_coordinate]
        exact tendsto_const_nhds
      · change Tendsto (fun k ↦ (ps k).domain.puncture (2 : Fin 3).succ) atTop
          (𝓝 (triangleMarks.domain.puncture (1 : Fin 2).succ))
        simp only [RealBoundaryMarks.puncture_succ, ps, pulledMarks, triangleMarks_coordinate]
        exact tendsto_const_nhds
    · intro i x hx
      fin_cases i
      · change triangleMarks.coordinate 1 < x at hx
        rw [triangleMarks_coordinate] at hx
        filter_upwards with k
        exact hx
      · change x < triangleMarks.coordinate 0 at hx
        rw [triangleMarks_coordinate] at hx
        filter_upwards [hp.eventually_lt_atBot x] with k hk
        exact ⟨hk, hx⟩
      · change x ∈ Ioo (triangleMarks.coordinate 0) (triangleMarks.coordinate 1) at hx
        rw [triangleMarks_coordinate] at hx
        filter_upwards with k
        exact hx
    · intro i
      fin_cases i
      · exact hright
      · exact hleft
      · rfl
  rw [triangleMarks_domain] at H
  refine ⟨he ▸ H.1, he ▸ H.2.1, ?_, ?_⟩
  · rw [he]
    intro i
    refine (H.2.2.1 i).congr fun k ↦ ?_
    change (affine (r k) (hr k)).gauge.invFun ((ms k).domain.puncture i) =
      (outputFrame normalizedTriangle).invFun ((affine (r k) (hr k)).gauge.invFun ((ms k).domain.puncture i))
    rw [triangle_outputFrame_invFun]
  · intro i z hz
    filter_upwards [H.2.2.2 i z hz] with k hk
    obtain ⟨j, hj, hlabel⟩ := hk
    refine ⟨j, ?_, hlabel⟩
    change (affine (r k) (hr k)).gauge.toFun ((outputFrame normalizedTriangle).toFun z) ∈ (ms k).domain.side j
    rwa [triangle_outputFrame_toFun]

private theorem normalize_componentParents {O : Type} {P : Fin 4 → O} {Z : Fin 3 → O}
    {ds : ℕ → Domain 3} {d : Domain 2} {φ : ℕ → DiscAutomorphism} {π : Fin 4 → Fin 3}
    (h : V4.ComponentLimit P Z ds d φ π) :
    V4.ComponentLimit P Z (fun k ↦ (stableNormalizedDomain (by decide : 2 ≤ 3) (ds k)).val) d
      (fun k ↦ (φ k).trans (stableNormalizer (by decide : 2 ≤ 3) (ds k))) π := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro i
    simpa only [DiscAutomorphism.trans, Function.comp_apply, stableNormalizer_inv_puncture] using h.2.2.1 i
  · intro i z hz
    filter_upwards [h.2.2.2 i z hz] with k hk
    obtain ⟨j, hj, hlabel⟩ := hk
    refine ⟨j, ?_, hlabel⟩
    rw [← stableNormalizer_image_side]
    exact mem_image_of_mem _ hj

/-- Each of the actual normalized common-output gauges realizes its ordered
labelled component, with the component's nodal and inherited marks. -/
theorem secondInputGauge_componentLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2)
    (hzero : Tendsto r atTop (𝓝 0)) (v : Fin 2) :
    V4.ComponentLimit (oneNodeSecondParentLabels X Y) (![X, Y] v)
      (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) normalizedTriangle
      (fun k ↦ secondInputEndGauge (r k) (hr k) (hr' k) v) (secondInputCluster v) := by
  fin_cases v
  · exact normalize_componentParents (rawRootComponentLimit X Y r hr hr' hzero)
  · exact normalize_componentParents (rawChildComponentLimit X Y hleft hright r hr hr' hzero)

end JainFirst.NativeInterface.V2.CommonOutputSewing
