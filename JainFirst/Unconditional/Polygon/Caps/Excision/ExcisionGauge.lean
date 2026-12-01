module

public import JainFirst.Unconditional.Polygon.Caps.Excision.SelectedEndGauge

/-!
# The glued gauge of the selected polygon (node `linear-excision`, LE-1)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): a complex trivialization of the
glued bundle over the closed disc (the setting of McDuff–Salamon, *J-holomorphic curves*,
Theorem C.1.10). On the polygon side the gauge is the body gauge `G_P` off the ends, the end gauge
`G_E = Â_k g⁻¹ C_k` beyond depth `a_k − 1/4` of end `k`, and the freeze–retract patch
`h_k(q* + λ(q − q*)) ∘ G_P` in between (no path in `GL(r, ℂ)` is used).

* `excisionGauge M z = G_P z + Σ_k [a_k − 1 < dep_k z] (G̃_k (Γ_k z) − G_P z)`;
* `excisionCapGauge M k = Â_k ∘ (2 J_k)⁻¹`, constant and complex-linear for `J_k`;
* `excisionJ`: the glued complex structure (`Jc` off the collars, `C⁻¹ P' C` beyond `a_k − 1`);
* `excisionGauge_eq_end`, `excisionGauge_eq_body`, `excisionGauge_deep`: the local descriptions;
* `excisionGauge_complex`: `G ∘ J_glue = I • G` on the surface; `contDiffOn_excisionGauge`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **The glued gauge on the polygon side.** -/
@[expose] def excisionGauge (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  selectedBodyGauge M w + ∑ k, if selectedDeepDepth M k - 1 < (Rh).endDepth k w then
    endPatched M k ((Rh).chartCoordinate k w) - selectedBodyGauge M w else 0

theorem endDepth_eq_signed (k : Fin (n + 1)) (w : ℂ) :
    (Rh).endDepth k w = signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w) := by
  by_cases hk : k = 0 <;> simp [AffineEndRadii.endDepth, signedStripTailLength, hk]

/-- At a surface point of positive depth in one end, the depths of all other ends are `≤ 0`. -/
theorem endDepth_nonpos_of_ne {k j : Fin (n + 1)} (hjk : j ≠ k) {w : ℂ}
    (hw : w ∈ d₀.val.surface) (hk : 0 < (Rh).endDepth k w) : (Rh).endDepth j w ≤ 0 := by
  have h1 : (Rh).endCutoff 0 k w ≠ 0 := fun h ↦
    (not_le.2 hk) (((Rh).endCutoff_eq_zero_iff 0 k w).1 h)
  have h2 := (Rh).endCutoff_eq_zero_of_ne le_rfl hjk hw h1
  exact ((Rh).endCutoff_eq_zero_iff 0 j w).1 h2

theorem selectedDeepDepth_pos (k : Fin (n + 1)) : 1 < selectedDeepDepth M k - 1 + 1 := by
  have hs := ((selectedDeep_spec M).2.2.2.2 k).1
  have h0 := (selectedEndModel M k).start_nonneg
  linarith

/-- **The glued gauge in the deep part of end `k`.** -/
theorem excisionGauge_eq_end {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    excisionGauge M w = endPatched M k ((Rh).chartCoordinate k w) := by
  have hpos : 0 < (Rh).endDepth k w := by
    have := selectedDeepDepth_pos M k
    linarith
  have hsum : (∑ j, if selectedDeepDepth M j - 1 < (Rh).endDepth j w then
      endPatched M j ((Rh).chartCoordinate j w) - selectedBodyGauge M w else 0) =
      endPatched M k ((Rh).chartCoordinate k w) - selectedBodyGauge M w := by
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left hk]
    · intro j _ hjk
      have hj := endDepth_nonpos_of_ne hjk hw hpos
      have := selectedDeepDepth_pos M j
      rw [ite_eq_right (by linarith)]
    · simp
  rw [excisionGauge, hsum]
  abel


/-- **The glued complex structure on the polygon side.** -/
@[expose] def excisionJ (w : ℂ) : Fibre →L[ℝ] Fibre :=
  selectedBodyJ M w + ∑ k, if selectedDeepDepth M k - 1 < (Rh).endDepth k w then
    endStructure M k ((Rh).chartCoordinate k w) - selectedBodyJ M w else 0

theorem sum_ite_single {Y : Type} [AddCommGroup Y] (p : Fin (n + 1) → Prop) [DecidablePred p]
    (f : Fin (n + 1) → Y) {k : Fin (n + 1)} (hk : p k) (h : ∀ j, j ≠ k → ¬ p j) :
    (∑ j, if p j then f j else 0) = f k := by
  rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right (h j hj)) (by simp), ite_eq_left hk]

theorem sum_ite_none {Y : Type} [AddCommGroup Y] (p : Fin (n + 1) → Prop) [DecidablePred p]
    (f : Fin (n + 1) → Y) (h : ∀ j, ¬ p j) : (∑ j, if p j then f j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h j)

theorem other_inactive {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    ∀ j, j ≠ k → ¬ selectedDeepDepth M j - 1 < (Rh).endDepth j w := by
  have hpos : 0 < (Rh).endDepth k w := by
    have := selectedDeepDepth_pos M k
    linarith
  intro j hjk
  have hj := endDepth_nonpos_of_ne hjk hw hpos
  have := selectedDeepDepth_pos M j
  linarith

theorem excisionJ_eq_end {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    excisionJ M w = endStructure M k ((Rh).chartCoordinate k w) := by
  rw [excisionJ, sum_ite_single _ _ hk (other_inactive M hw hk)]
  abel

theorem excisionGauge_eq_body {w : ℂ}
    (h : ∀ k, ¬ selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    excisionGauge M w = selectedBodyGauge M w := by
  rw [excisionGauge, sum_ite_none _ _ h, add_zero]

theorem excisionJ_eq_body {w : ℂ}
    (h : ∀ k, ¬ selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    excisionJ M w = selectedBodyJ M w := by
  rw [excisionJ, sum_ite_none _ _ h, add_zero]

/-- The chart coordinate of a collar point lies in the collar of the strip. -/
theorem chartCoordinate_mem_endCollar {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    {c : ℝ} (hk : c < (Rh).endDepth k w) : (Rh).chartCoordinate k w ∈ endCollar k c :=
  ⟨(Rh).chartCoordinate_mem_closedStrip k hw, by rwa [← endDepth_eq_signed]⟩

/-- The end chart inverts the chart coordinate on the deep part of end `k`. -/
theorem endChart_chartCoordinate {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : (selectedEndModel M k).start < (Rh).endDepth k w) :
    ((Kd).endChart k).toFun ((Rh).chartCoordinate k w) = w := by
  have hq : (Rh).chartCoordinate k w ∈ endHalfStrip (decide (k = 0)) :=
    endHalfStrip_of_deep M k ((Rh).chartCoordinate_mem_closedStrip k hw)
      (by rwa [← endDepth_eq_signed])
  exact ((selectedEndModel M k).end_eq hq).trans ((Rh).chart_chartCoordinate k hw)

/-- **The glued gauge intertwines the glued structure with `I`** on the surface. -/
theorem excisionGauge_complex {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    excisionGauge M w (excisionJ M w v) = Complex.I • excisionGauge M w v := by
  by_cases h : ∃ k, selectedDeepDepth M k - 1 < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    have hq := chartCoordinate_mem_endCollar hw hk
    rw [excisionGauge_eq_end M hw hk, excisionJ_eq_end M hw hk]
    exact endPatched_endStructure M k hq.1 hq.2 v
  · have h' : ∀ k, ¬ selectedDeepDepth M k - 1 < (Rh).endDepth k w := fun k hk ↦ h ⟨k, hk⟩
    rw [excisionGauge_eq_body M h', excisionJ_eq_body M h']
    exact selectedBodyGauge_complex M hw v

/-- **Beyond `a_k + 1` the glued gauge is the cap gauge read in the source frame.** -/
theorem excisionGauge_deep {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w) :
    excisionGauge M w = excisionCapGauge M k ∘L (selectedEndModel M k).C ((Rh).chartCoordinate k w) := by
  have hk' : selectedDeepDepth M k - 1 < (Rh).endDepth k w := by linarith
  have hk'' : selectedDeepDepth M k - 1 / 4 < signedStripTailLength (decide (k = 0))
      ((Rh).chartCoordinate k w) := by rw [← endDepth_eq_signed]; linarith
  rw [excisionGauge_eq_end M hw hk', endPatched_eq_end M k hk'',
    endGauge_of_ge M k (by rw [← endDepth_eq_signed]; exact hk)]

/-- One summand of the glued gauge is smooth on the surface. -/
theorem contDiffOn_excisionGauge_summand (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun w ↦ if selectedDeepDepth M k - 1 < (Rh).endDepth k w then
      endPatched M k ((Rh).chartCoordinate k w) - selectedBodyGauge M w else 0) d₀.val.surface := by
  intro w hw
  have hc : ContinuousAt ((Rh).endDepth k) w := ((Rh).endDepth_contDiffAt k hw).continuousAt
  by_cases h : (Rh).endDepth k w < selectedDeepDepth M k - 3 / 4
  · have hev : ∀ᶠ w' in 𝓝 w, (Rh).endDepth k w' < selectedDeepDepth M k - 3 / 4 :=
      hc.eventually (Iio_mem_nhds h)
    refine (contDiffWithinAt_const (c := (0 : Fibre →L[ℝ] (Fin rk → ℂ)))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with w' hw' hd
      split_ifs with hl
      · have hst : (selectedEndModel M k).start < (Rh).endDepth k w' := by
          have := ((selectedDeep_spec M).2.2.2.2 k).1
          linarith
        rw [endPatched_eq_body M k (by rw [← endDepth_eq_signed]; exact hd.le),
          endChart_chartCoordinate M hw' hst, sub_self]
      · rfl
    · split_ifs with hl
      · have hst : (selectedEndModel M k).start < (Rh).endDepth k w := by
          have := ((selectedDeep_spec M).2.2.2.2 k).1
          linarith
        rw [endPatched_eq_body M k (by rw [← endDepth_eq_signed]; exact h.le),
          endChart_chartCoordinate M hw hst, sub_self]
      · rfl
  · have hl : selectedDeepDepth M k - 1 < (Rh).endDepth k w := by linarith [not_lt.1 h]
    have hev : ∀ᶠ w' in 𝓝 w, selectedDeepDepth M k - 1 < (Rh).endDepth k w' :=
      hc.eventually (Ioi_mem_nhds hl)
    have hΓ : ContDiffOn ℝ ∞ ((Rh).chartCoordinate k) d₀.val.surface :=
      fun z hz ↦ ((Rh).chartCoordinate_contDiffAt k hz).contDiffWithinAt
    have hF : ContDiffOn ℝ ∞ (fun w' ↦ endPatched M k ((Rh).chartCoordinate k w') -
        selectedBodyGauge M w')
        (d₀.val.surface ∩ {w' | selectedDeepDepth M k - 1 < (Rh).endDepth k w'}) :=
      ((contDiffOn_endPatched M k).comp (hΓ.mono inter_subset_left)
        fun z hz ↦ chartCoordinate_mem_endCollar hz.1 hz.2).sub
        ((contDiffOn_selectedBodyGauge M).mono inter_subset_left)
    have hFw := (contDiffWithinAt_inter hev).1 (hF w ⟨hw, hl⟩)
    refine hFw.congr_of_eventuallyEq ?_ (ite_eq_left hl)
    filter_upwards [nhdsWithin_le_nhds hev] with w' hw'
    exact ite_eq_left hw'

/-- **The glued gauge is smooth on the surface.** -/
theorem contDiffOn_excisionGauge : ContDiffOn ℝ ∞ (excisionGauge M) d₀.val.surface := by
  change ContDiffOn ℝ ∞ (fun w ↦ selectedBodyGauge M w + ∑ k, if selectedDeepDepth M k - 1 <
    (Rh).endDepth k w then endPatched M k ((Rh).chartCoordinate k w) - selectedBodyGauge M w else 0)
    d₀.val.surface
  exact (contDiffOn_selectedBodyGauge M).add
    (ContDiffOn.sum fun k _ ↦ contDiffOn_excisionGauge_summand M k)


end JainFirst.Unconditional.Polygon.Caps.Excision
