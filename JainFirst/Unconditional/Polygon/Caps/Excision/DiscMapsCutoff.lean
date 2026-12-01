module

public import JainFirst.Unconditional.Polygon.Caps.Excision.Cutoffs
public import JainFirst.Unconditional.Polygon.Caps.Excision.PolygonPlaneFrames
public import JainFirst.Floer.V4.PolygonCharts.AffineEndPartition

/-!
# The cutoffs of the disc half of the excision (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156),
applied to all ends at once as in (12.3): the polygon is moved to the glued closed disc with the
cutoff `β = Π_k cos θ_k(dep_k)` and the cap of end `k` with `σ_k = sin θ_k(dep_k)` (`1` at the
filled puncture `ζ_k`), `θ_k = excisionAngle (ρ k)`. For radii `R` of a polygon domain and depths
`ρ` (generic, so that the shifted depths used for compactness are covered as well):

* `bodyCutoffOf R ρ`, `capCutoffOf R ρ k` (zero off the punctured closed disc), smooth on the WHOLE
  closed disc (`contDiffOn_bodyCutoffOf`, `contDiffOn_capCutoffOf`): near a puncture they are locally
  constant;
* their compact regions `bodyRegionOf`, `capRegionOf` (compact, inside the closed disc, the cap region
  avoiding the other punctures) off which they vanish;
* the partition of unity `bodyCutoffOf_sq_add` (`β² + Σ σ_k² = 1` on the surface), the neck product
  `bodyCutoffOf_mul_capCutoffOf` (`β σ_k = cos θ_k sin θ_k (dep_k)`), the disjointness of the cap
  cutoffs, and the germs of all of these at open-disc points.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn) (ρ : Fin (n + 1) → ℝ)


/-- At a surface point of positive depth in one end, every other end has depth `≤ 0`. -/
theorem endDepth_nonpos_of_pos {k j : Fin (n + 1)} (hjk : j ≠ k) {w : ℂ} (hw : w ∈ d.surface)
    (hk : 0 < R.endDepth k w) : R.endDepth j w ≤ 0 := by
  have h1 : R.endCutoff 0 k w ≠ 0 := fun h ↦ (not_le.2 hk) ((R.endCutoff_eq_zero_iff 0 k w).1 h)
  have h2 := R.endCutoff_eq_zero_of_ne le_rfl hjk hw h1
  exact (R.endCutoff_eq_zero_iff 0 j w).1 h2

theorem mem_surface_iff' {w : ℂ} :
    w ∈ d.surface ↔ w ∈ closedBall (0 : ℂ) 1 ∧ ∀ k, w ≠ d.puncture k := by
  change w ∈ Floer.closedDisc \ range d.puncture ↔ _
  simp only [Set.mem_sdiff, mem_range, not_exists]
  exact and_congr Iff.rfl ⟨fun h k e ↦ h k e.symm, fun h k e ↦ h k e.symm⟩

theorem openDisc_subset_surface' : Floer.openDisc ⊆ d.surface :=
  DiscBoundaryExpansion.openDisc_subset_surface d

/-! ### The two cutoffs -/

open scoped Classical in
/-- **The polygon cutoff** `β = Π_k cos θ_k(dep_k)` on the punctured surface, `0` elsewhere. -/
@[expose] def bodyCutoffOf (w : ℂ) : ℝ :=
  if w ∈ d.surface then ∏ k, excisionCos (ρ k) (R.endDepth k w) else 0

open scoped Classical in
/-- **The cap cutoff of end `k`**: `1` at the puncture `ζ_k`, `sin θ_k(dep_k)` on the punctured
surface, `0` elsewhere. -/
@[expose] def capCutoffOf (k : Fin (n + 1)) (w : ℂ) : ℝ :=
  if w = d.puncture k then 1 else if w ∈ d.surface then excisionSin (ρ k) (R.endDepth k w) else 0

variable {R ρ}

theorem bodyCutoffOf_of_mem {w : ℂ} (hw : w ∈ d.surface) :
    bodyCutoffOf R ρ w = ∏ k, excisionCos (ρ k) (R.endDepth k w) := by
  simp [bodyCutoffOf, hw]

theorem bodyCutoffOf_of_not_mem {w : ℂ} (hw : w ∉ d.surface) : bodyCutoffOf R ρ w = 0 := by
  simp [bodyCutoffOf, hw]

theorem capCutoffOf_puncture (k : Fin (n + 1)) : capCutoffOf R ρ k (d.puncture k) = 1 := by
  simp [capCutoffOf]

theorem capCutoffOf_of_mem (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ d.surface) :
    capCutoffOf R ρ k w = excisionSin (ρ k) (R.endDepth k w) := by
  have hne : w ≠ d.puncture k := (mem_surface_iff'.1 hw).2 k
  simp [capCutoffOf, hw, hne]

theorem capCutoffOf_of_not_mem (k : Fin (n + 1)) {w : ℂ} (hw : w ∉ d.surface)
    (hk : w ≠ d.puncture k) : capCutoffOf R ρ k w = 0 := by
  simp [capCutoffOf, hw, hk]

/-- On end `k` the polygon cutoff is the cosine of end `k`. -/
theorem bodyCutoffOf_eq_cos (hρ : ∀ j, 0 ≤ ρ j) {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.surface)
    (hk : 0 < R.endDepth k w) : bodyCutoffOf R ρ w = excisionCos (ρ k) (R.endDepth k w) := by
  rw [bodyCutoffOf_of_mem hw]
  refine Finset.prod_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
  exact excisionCos_of_le ((endDepth_nonpos_of_pos R hjk hw hk).trans (hρ j))

/-- Off the deep parts of the ends the polygon cutoff is `1`. -/
theorem bodyCutoffOf_eq_one {w : ℂ} (hw : w ∈ d.surface) (h : ∀ k, R.endDepth k w ≤ ρ k) :
    bodyCutoffOf R ρ w = 1 := by
  rw [bodyCutoffOf_of_mem hw]
  exact Finset.prod_eq_one fun k _ ↦ excisionCos_of_le (h k)

/-- Beyond `ρ k + 1` in end `k` the polygon cutoff vanishes. -/
theorem bodyCutoffOf_eq_zero_of_deep {k : Fin (n + 1)} {w : ℂ}
    (hk : ρ k + 1 ≤ R.endDepth k w) : bodyCutoffOf R ρ w = 0 := by
  by_cases hw : w ∈ d.surface
  · rw [bodyCutoffOf_of_mem hw]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (excisionCos_of_ge hk)
  · exact bodyCutoffOf_of_not_mem hw

/-- Beyond `ρ k + 1` in end `k` the cap cutoff of end `k` is `1`. -/
theorem capCutoffOf_eq_one {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.surface)
    (hk : ρ k + 1 ≤ R.endDepth k w) : capCutoffOf R ρ k w = 1 := by
  rw [capCutoffOf_of_mem k hw]
  exact excisionSin_of_ge hk

/-- Below `ρ k` in end `k` the cap cutoff of end `k` vanishes. -/
theorem capCutoffOf_eq_zero_of_le {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.surface)
    (hk : R.endDepth k w ≤ ρ k) : capCutoffOf R ρ k w = 0 := by
  rw [capCutoffOf_of_mem k hw]
  exact excisionSin_of_le hk

/-- The cap cutoff of end `k` vanishes on the deep part of another end. -/
theorem capCutoffOf_eq_zero_of_ne (hρ : ∀ j, 0 ≤ ρ j) {j k : Fin (n + 1)} (hjk : j ≠ k) {w : ℂ}
    (hw : w ∈ d.surface) (hj : 0 < R.endDepth j w) : capCutoffOf R ρ k w = 0 :=
  capCutoffOf_eq_zero_of_le hw ((endDepth_nonpos_of_pos R (Ne.symm hjk) hw hj).trans (hρ k))

/-- **Partition of unity on the surface**: `β² + Σ_k σ_k² = 1`. -/
theorem bodyCutoffOf_sq_add (hρ : ∀ j, 0 ≤ ρ j) {w : ℂ} (hw : w ∈ d.surface) :
    bodyCutoffOf R ρ w ^ 2 + ∑ k, capCutoffOf R ρ k w ^ 2 = 1 := by
  by_cases h : ∃ k, 0 < R.endDepth k w
  · obtain ⟨k, hk⟩ := h
    rw [bodyCutoffOf_eq_cos hρ hw hk, Finset.sum_eq_single k
      (fun j _ hjk ↦ by rw [capCutoffOf_eq_zero_of_ne hρ (Ne.symm hjk) hw hk]; ring)
      (fun h ↦ absurd (Finset.mem_univ k) h), capCutoffOf_of_mem k hw]
    exact excisionCos_sq_add_sin_sq _
  · push Not at h
    rw [bodyCutoffOf_eq_one hw fun k ↦ (h k).trans (hρ k)]
    rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [capCutoffOf_eq_zero_of_le hw ((h k).trans (hρ k))]; ring]
    ring

/-- **The neck product**: `β σ_k = cos θ_k sin θ_k (dep_k)` on the surface. -/
theorem bodyCutoffOf_mul_capCutoffOf (hρ : ∀ j, 0 ≤ ρ j) (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ d.surface) :
    bodyCutoffOf R ρ w * capCutoffOf R ρ k w = excisionCosSin (ρ k) (R.endDepth k w) := by
  by_cases hk : 0 < R.endDepth k w
  · rw [bodyCutoffOf_eq_cos hρ hw hk, capCutoffOf_of_mem k hw]
    rfl
  · have hle : R.endDepth k w ≤ ρ k := (not_lt.1 hk).trans (hρ k)
    rw [capCutoffOf_eq_zero_of_le hw hle, mul_zero, excisionCosSin, excisionSin_of_le hle,
      mul_zero]

/-- Two different cap cutoffs have disjoint supports on the surface. -/
theorem capCutoffOf_mul_capCutoffOf (hρ : ∀ j, 0 ≤ ρ j) {j k : Fin (n + 1)} (hjk : j ≠ k)
    {w : ℂ} (hw : w ∈ d.surface) : capCutoffOf R ρ j w * capCutoffOf R ρ k w = 0 := by
  by_cases hj : 0 < R.endDepth j w
  · rw [capCutoffOf_eq_zero_of_ne hρ hjk hw hj, mul_zero]
  · rw [capCutoffOf_eq_zero_of_le hw ((not_lt.1 hj).trans (hρ j)), zero_mul]

/-! ### The compact regions -/

variable (R ρ) in
/-- **The polygon region** `dep_k ≤ ρ k + 1` for every end, in the surface. -/
@[expose] def bodyRegionOf : Set ℂ := {w | w ∈ d.surface ∧ ∀ k, R.endDepth k w ≤ ρ k + 1}

variable (R ρ) in
/-- **The cap region of end `k`**: the puncture `ζ_k` and the surface points with `ρ k ≤ dep_k`. -/
@[expose] def capRegionOf (k : Fin (n + 1)) : Set ℂ :=
  {w | w = d.puncture k ∨ (w ∈ d.surface ∧ ρ k ≤ R.endDepth k w)}

theorem bodyRegionOf_subset : bodyRegionOf R ρ ⊆ d.surface := fun _ h ↦ h.1

theorem bodyCutoffOf_eq_zero_of_not_mem {w : ℂ} (h : w ∉ bodyRegionOf R ρ) :
    bodyCutoffOf R ρ w = 0 := by
  by_cases hw : w ∈ d.surface
  · have : ∃ k, ρ k + 1 < R.endDepth k w := by
      by_contra hc
      push Not at hc
      exact h ⟨hw, hc⟩
    obtain ⟨k, hk⟩ := this
    exact bodyCutoffOf_eq_zero_of_deep hk.le
  · exact bodyCutoffOf_of_not_mem hw

theorem capCutoffOf_eq_zero_of_not_mem {k : Fin (n + 1)} {w : ℂ} (h : w ∉ capRegionOf R ρ k) :
    capCutoffOf R ρ k w = 0 := by
  have hk : w ≠ d.puncture k := fun e ↦ h (Or.inl e)
  by_cases hw : w ∈ d.surface
  · exact capCutoffOf_eq_zero_of_le hw (le_of_lt (not_le.1 fun hle ↦ h (Or.inr ⟨hw, hle⟩)))
  · exact capCutoffOf_of_not_mem k hw hk

theorem capRegionOf_subset {k : Fin (n + 1)} {w : ℂ} (h : w ∈ capRegionOf R ρ k) :
    w ∈ closedBall (0 : ℂ) 1 ∧ ∀ j, j ≠ k → w ≠ d.puncture j := by
  rcases h with h | ⟨hw, -⟩
  · refine ⟨h ▸ sphere_subset_closedBall (d.puncture_mem_discBoundary k), fun j hjk e ↦ hjk ?_⟩
    exact V4.polygonDomain_puncture_injective d (e.symm.trans h)
  · exact ⟨(mem_surface_iff'.1 hw).1, fun j _ ↦ (mem_surface_iff'.1 hw).2 j⟩

/-- A set inside the closed disc whose complement is a neighbourhood of each of its points is
compact. -/
theorem isCompact_of_compl_mem_nhds {A : Set ℂ} (hA : A ⊆ closedBall (0 : ℂ) 1)
    (h : ∀ w ∈ closedBall (0 : ℂ) 1, w ∉ A → Aᶜ ∈ 𝓝 w) : IsCompact A := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset hA)
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw ↦ ?_)
  by_cases hwb : w ∈ closedBall (0 : ℂ) 1
  · exact h w hwb hw
  · exact mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hwb)
      fun y hy hyA ↦ hy (hA hyA)

theorem isCompact_bodyRegionOf : IsCompact (bodyRegionOf R ρ) := by
  refine isCompact_of_compl_mem_nhds (fun w hw ↦ (mem_surface_iff'.1 hw.1).1) fun w hwb hw ↦ ?_
  by_cases hws : w ∈ d.surface
  · have : ∃ k, ρ k + 1 < R.endDepth k w := by
      by_contra hc
      push Not at hc
      exact hw ⟨hws, hc⟩
    obtain ⟨k, hk⟩ := this
    filter_upwards [(R.endDepth_contDiffAt k hws).continuousAt.eventually (Ioi_mem_nhds hk)]
      with y hy hyA
    exact (not_le.2 hy) (hyA.2 k)
  · obtain ⟨j, hj⟩ : ∃ j, w = d.puncture j := by
      by_contra hc
      push Not at hc
      exact hws (mem_surface_iff'.2 ⟨hwb, hc⟩)
    obtain ⟨V, hV, hjV, hdep⟩ := exists_nhds_puncture_depth R j (ρ j + 1)
    filter_upwards [hV.mem_nhds (hj ▸ hjV)] with y hy hyA
    exact (not_le.2 (hdep y ⟨hy, hyA.1⟩)) (hyA.2 j)

theorem isCompact_capRegionOf (hρ : ∀ j, 0 < ρ j) (k : Fin (n + 1)) :
    IsCompact (capRegionOf R ρ k) := by
  refine isCompact_of_compl_mem_nhds (fun w hw ↦ (capRegionOf_subset hw).1) fun w hwb hw ↦ ?_
  have hwk : w ≠ d.puncture k := fun e ↦ hw (Or.inl e)
  have hnk : {y : ℂ | y ≠ d.puncture k} ∈ 𝓝 w := isOpen_ne.mem_nhds hwk
  by_cases hws : w ∈ d.surface
  · have hlt : R.endDepth k w < ρ k := not_le.1 fun hle ↦ hw (Or.inr ⟨hws, hle⟩)
    filter_upwards [(R.endDepth_contDiffAt k hws).continuousAt.eventually (Iio_mem_nhds hlt), hnk]
      with y hy hyk hyA
    rcases hyA with hyA | ⟨-, hyA⟩
    · exact hyk hyA
    · exact (not_le.2 hy) hyA
  · obtain ⟨j, hj⟩ : ∃ j, w = d.puncture j := by
      by_contra hc
      push Not at hc
      exact hws (mem_surface_iff'.2 ⟨hwb, hc⟩)
    have hjk : j ≠ k := fun e ↦ hwk (e ▸ hj)
    obtain ⟨V, hV, hjV, hdep⟩ := exists_nhds_puncture_depth R j 0
    filter_upwards [hV.mem_nhds (hj ▸ hjV), hnk] with y hy hyk hyA
    rcases hyA with hyA | ⟨hys, hyA⟩
    · exact hyk hyA
    · have h0 := endDepth_nonpos_of_pos R (Ne.symm hjk) hys (hdep y ⟨hy, hys⟩)
      linarith [hρ k]

/-! ### Smoothness on the closed disc -/

/-- Away from the punctures the closed disc is the surface. -/
theorem eventually_mem_surface {w : ℂ} (hw : w ∈ d.surface) :
    ∀ᶠ y in 𝓝[closedBall (0 : ℂ) 1] w, y ∈ d.surface := by
  have hU : (range d.puncture)ᶜ ∈ 𝓝 w :=
    (Set.finite_range _).isClosed.isOpen_compl.mem_nhds fun ⟨k, hk⟩ ↦ (mem_surface_iff'.1 hw).2 k hk.symm
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hyb
  exact mem_surface_iff'.2 ⟨hyb, fun k e ↦ hy ⟨k, e.symm⟩⟩

theorem contDiffAt_bodyFormula {w : ℂ} (hw : w ∈ d.surface) :
    ContDiffAt ℝ ∞ (fun y ↦ ∏ k, excisionCos (ρ k) (R.endDepth k y)) w :=
  contDiffAt_prod fun k _ ↦ (contDiff_excisionCos (ρ := ρ k)).contDiffAt.comp w (R.endDepth_contDiffAt k hw)

theorem contDiffAt_capFormula (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ d.surface) :
    ContDiffAt ℝ ∞ (fun y ↦ excisionSin (ρ k) (R.endDepth k y)) w :=
  (contDiff_excisionSin (ρ := ρ k)).contDiffAt.comp w (R.endDepth_contDiffAt k hw)

/-- **The polygon cutoff is smooth on the closed disc** (it vanishes near every puncture). -/
theorem contDiffOn_bodyCutoffOf : ContDiffOn ℝ ∞ (bodyCutoffOf R ρ) (closedBall (0 : ℂ) 1) := by
  intro w hwb
  by_cases hws : w ∈ d.surface
  · refine (contDiffAt_bodyFormula hws).contDiffWithinAt.congr_of_eventuallyEq ?_
      (bodyCutoffOf_of_mem hws)
    filter_upwards [eventually_mem_surface hws] with y hy using bodyCutoffOf_of_mem hy
  · obtain ⟨j, hj⟩ : ∃ j, w = d.puncture j := by
      by_contra hc
      push Not at hc
      exact hws (mem_surface_iff'.2 ⟨hwb, hc⟩)
    obtain ⟨V, hV, hjV, hdep⟩ := exists_nhds_puncture_depth R j (ρ j + 1)
    refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      (bodyCutoffOf_of_not_mem hws)
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds (hj ▸ hjV))] with y hy
    by_cases hys : y ∈ d.surface
    · exact bodyCutoffOf_eq_zero_of_deep (hdep y ⟨hy, hys⟩).le
    · exact bodyCutoffOf_of_not_mem hys

/-- **The cap cutoff of end `k` is smooth on the closed disc** (locally `1` at `ζ_k`, locally `0` at
the other punctures). -/
theorem contDiffOn_capCutoffOf (hρ : ∀ j, 0 < ρ j) (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (capCutoffOf R ρ k) (closedBall (0 : ℂ) 1) := by
  intro w hwb
  by_cases hws : w ∈ d.surface
  · refine (contDiffAt_capFormula k hws).contDiffWithinAt.congr_of_eventuallyEq ?_
      (capCutoffOf_of_mem k hws)
    filter_upwards [eventually_mem_surface hws] with y hy using capCutoffOf_of_mem k hy
  · obtain ⟨j, hj⟩ : ∃ j, w = d.puncture j := by
      by_contra hc
      push Not at hc
      exact hws (mem_surface_iff'.2 ⟨hwb, hc⟩)
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨V, hV, hjV, hdep⟩ := exists_nhds_puncture_depth R j (ρ j + 1)
      have hO : IsOpen (d.puncture '' {i | i ≠ j})ᶜ := ((Set.toFinite _).image _).isClosed.isOpen_compl
      have hjO : d.puncture j ∈ (d.puncture '' {i | i ≠ j})ᶜ := by
        rintro ⟨i, hi, hij⟩
        exact hi (V4.polygonDomain_puncture_injective d hij)
      refine (contDiffWithinAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        (hj ▸ capCutoffOf_puncture j)
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds (hj ▸ hjV)),
        nhdsWithin_le_nhds (hO.mem_nhds (hj ▸ hjO)), self_mem_nhdsWithin] with y hy hyO hyb
      by_cases hyj : y = d.puncture j
      · rw [hyj, capCutoffOf_puncture]
      · have hys : y ∈ d.surface := by
          refine mem_surface_iff'.2 ⟨hyb, fun i e ↦ ?_⟩
          by_cases hij : i = j
          · exact hyj (hij ▸ e)
          · exact hyO ⟨i, hij, e.symm⟩
        exact capCutoffOf_eq_one hys (hdep y ⟨hy, hys⟩).le
    · have hwk : w ≠ d.puncture k := fun e ↦ hjk (V4.polygonDomain_puncture_injective d (hj.symm.trans e))
      obtain ⟨V, hV, hjV, hdep⟩ := exists_nhds_puncture_depth R j 0
      refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        (capCutoffOf_of_not_mem k hws hwk)
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds (hj ▸ hjV)),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hwk)] with y hy hyk
      by_cases hys : y ∈ d.surface
      · exact capCutoffOf_eq_zero_of_ne (fun i ↦ (hρ i).le) hjk hys (hdep y ⟨hy, hys⟩)
      · exact capCutoffOf_of_not_mem k hys hyk

/-! ### Germs at open-disc points -/

theorem bodyCutoffOf_eventuallyEq {w : ℂ} (hw : w ∈ Floer.openDisc) :
    bodyCutoffOf R ρ =ᶠ[𝓝 w] fun y ↦ ∏ k, excisionCos (ρ k) (R.endDepth k y) := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy using
    bodyCutoffOf_of_mem (openDisc_subset_surface' hy)

theorem capCutoffOf_eventuallyEq (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    capCutoffOf R ρ k =ᶠ[𝓝 w] fun y ↦ excisionSin (ρ k) (R.endDepth k y) := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy using
    capCutoffOf_of_mem k (openDisc_subset_surface' hy)

theorem contDiffAt_bodyCutoffOf {w : ℂ} (hw : w ∈ Floer.openDisc) :
    ContDiffAt ℝ ∞ (bodyCutoffOf R ρ) w :=
  (contDiffAt_bodyFormula (openDisc_subset_surface' hw)).congr_of_eventuallyEq
    (bodyCutoffOf_eventuallyEq hw)

theorem contDiffAt_capCutoffOf (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    ContDiffAt ℝ ∞ (capCutoffOf R ρ k) w :=
  (contDiffAt_capFormula k (openDisc_subset_surface' hw)).congr_of_eventuallyEq
    (capCutoffOf_eventuallyEq k hw)

/-- Near an open-disc point the product of the polygon cutoff and a cap cutoff is the neck cutoff. -/
theorem bodyCapCutoffOf_eventuallyEq (hρ : ∀ j, 0 ≤ ρ j) (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ Floer.openDisc) :
    (fun y ↦ bodyCutoffOf R ρ y * capCutoffOf R ρ k y) =ᶠ[𝓝 w]
      fun y ↦ excisionCosSin (ρ k) (R.endDepth k y) := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy using
    bodyCutoffOf_mul_capCutoffOf hρ k (openDisc_subset_surface' hy)

/-- Near an open-disc point two different cap cutoffs have vanishing product. -/
theorem capCutoffOf_mul_eventually_zero (hρ : ∀ j, 0 < ρ j) {j k : Fin (n + 1)} (hjk : j ≠ k)
    {w : ℂ} (hw : w ∈ Floer.openDisc) :
    (fun y ↦ capCutoffOf R ρ j y * capCutoffOf R ρ k y) =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hws := openDisc_subset_surface' (d := d) hw
  have hc := (R.endDepth_contDiffAt j hws).continuousAt
  by_cases hj : 0 < R.endDepth j w
  · filter_upwards [isOpen_ball.mem_nhds hw, hc.eventually (Ioi_mem_nhds hj)] with y hy hyj
    rw [capCutoffOf_eq_zero_of_ne (fun i ↦ (hρ i).le) hjk (openDisc_subset_surface' hy) hyj,
      mul_zero]
  · have hlt : R.endDepth j w < ρ j := lt_of_le_of_lt (not_lt.1 hj) (hρ j)
    filter_upwards [isOpen_ball.mem_nhds hw, hc.eventually (Iio_mem_nhds hlt)] with y hy hyj
    rw [capCutoffOf_eq_zero_of_le (openDisc_subset_surface' hy) hyj.le, zero_mul]

/-- Near an open-disc point the cutoffs square-sum to `1`. -/
theorem bodyCutoffOf_sq_add_eventuallyEq (hρ : ∀ j, 0 ≤ ρ j) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    (fun y ↦ bodyCutoffOf R ρ y ^ 2 + ∑ k, capCutoffOf R ρ k y ^ 2) =ᶠ[𝓝 w] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy using
    bodyCutoffOf_sq_add hρ (openDisc_subset_surface' hy)

/-- Off the polygon region the polygon cutoff vanishes near every open-disc point. -/
theorem bodyCutoffOf_eventually_zero {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hwr : w ∉ bodyRegionOf R ρ) : bodyCutoffOf R ρ =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hws := openDisc_subset_surface' (d := d) hw
  have : ∃ k, ρ k + 1 < R.endDepth k w := by
    by_contra hc
    push Not at hc
    exact hwr ⟨hws, hc⟩
  obtain ⟨k, hk⟩ := this
  filter_upwards [(R.endDepth_contDiffAt k hws).continuousAt.eventually (Ioi_mem_nhds hk)]
    with y hy using bodyCutoffOf_eq_zero_of_deep hy.le

/-- Off the cap region the cap cutoff vanishes near every open-disc point. -/
theorem capCutoffOf_eventually_zero {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hwr : w ∉ capRegionOf R ρ k) : capCutoffOf R ρ k =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hws := openDisc_subset_surface' (d := d) hw
  have hlt : R.endDepth k w < ρ k := not_le.1 fun hle ↦ hwr (Or.inr ⟨hws, hle⟩)
  filter_upwards [isOpen_ball.mem_nhds hw,
    (R.endDepth_contDiffAt k hws).continuousAt.eventually (Iio_mem_nhds hlt)] with y hy hyk
  exact capCutoffOf_eq_zero_of_le (openDisc_subset_surface' hy) hyk.le

end JainFirst.Unconditional.Polygon.Caps.Excision
