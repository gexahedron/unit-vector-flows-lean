module

public import JainFirst.Unconditional.Polygon.Caps.Excision.PolygonPlaneFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.Parameters
public import JainFirst.Floer.V4.RelativeRescaling

/-!
# The glued loop of the capped polygon (node `linear-excision`, LE-1)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3): the glued boundary condition of the polygon
with its `n + 1` caps is a loop of totally real planes in `ℂʳ` along the boundary circle of the closed
disc, the boundary condition of the closed-disc operator of McDuff–Salamon, *J-holomorphic curves*,
2nd ed., Theorem C.1.10.

For cap paths `γ : SelectedCapPaths M` and a cut `c : ExcisionCut M L`:

* `excisionCapPlanes M γ L k`: the literal cap planes of end `k` (`outputCapPlanes` for `k = 0`,
  `inputCapPlanes` for `k = j.succ`);
* `excisionCapActive M c k z`: `z = ζ_k` or `c.ρ k + 1/2 < dep_k z`; at most one end is active;
* `excisionPlanes M γ c z`: the cap planes read through the cap gauge where an end is active, the
  polygon planes read through the glued gauge elsewhere;
* `excisionPlanes_agree`: on `a_k + 1 ≤ dep_k ≤ L` both readings agree (`excisionGauge_deep`, the trace
  clause of the end model, `C_inv`);
* `excisionPlanes_isMaximalTotallyReal`, `excisionPlanes_hasLocalSmoothBases`;
* `excisionLoop M γ c := circleLoop …`, `excisionLoop_smooth`, and the descriptions on overlapping ranges
  `excisionLoop_polygon` (`∀ k, dep_k ≤ ρ_k + 1`), `excisionLoop_cap`, `excisionLoop_outputCap`,
  `excisionLoop_inputCap` (`ρ_k ≤ dep_k` or `z = ζ_k`).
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
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev
open AffineEndRadiiCaps

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### The cap planes of the ends -/

section CapPlanes

variable (γ : SelectedCapPaths M) (L : ℝ)

/-- **The literal cap planes of end `k`**: `outputCapPlanes Rh γ.out L 0` for the output end,
`inputCapPlanes Rh (γ.inp j) j.succ L 0` for the input end `j.succ`. -/
@[expose] def excisionCapPlanes (k : Fin (n + 1)) (w : ℂ) : Submodule ℝ Fibre :=
  Fin.cases (motive := fun _ ↦ Submodule ℝ Fibre) (outputCapPlanes (Rh) γ.out L 0 w)
    (fun j ↦ inputCapPlanes (Rh) (γ.inp j) j.succ L 0 w) k

theorem excisionCapPlanes_zero (w : ℂ) :
    excisionCapPlanes M γ L 0 w = outputCapPlanes (Rh) γ.out L 0 w := rfl

theorem excisionCapPlanes_succ (j : Fin n) (w : ℂ) :
    excisionCapPlanes M γ L j.succ w = inputCapPlanes (Rh) (γ.inp j) j.succ L 0 w := rfl

/-- The frame of the cap planes of end `k`. -/
@[expose] def excisionCapFrame (k : Fin (n + 1)) (w : ℂ) : Fibre →L[ℝ] Fibre :=
  Fin.cases (motive := fun _ ↦ Fibre →L[ℝ] Fibre) (outputCapFrame (Rh) γ.out L w)
    (fun j ↦ inputCapFrame (Rh) (γ.inp j) j.succ L w) k

/-- The inverse frame of the cap planes of end `k`. -/
@[expose] def excisionCapFrameInv (k : Fin (n + 1)) (w : ℂ) : Fibre →L[ℝ] Fibre :=
  Fin.cases (motive := fun _ ↦ Fibre →L[ℝ] Fibre) (outputCapFrameInv (Rh) γ.out L w)
    (fun j ↦ inputCapFrameInv (Rh) (γ.inp j) j.succ L w) k

/-- The start plane of the cap path of end `k` (upper plane for the output, lower for inputs). -/
@[expose] def excisionCapStart (k : Fin (n + 1)) : Submodule ℝ Fibre :=
  Fin.cases (motive := fun _ ↦ Submodule ℝ Fibre) (selectedEndModel M 0).c.upperPlane
    (fun j ↦ (selectedEndModel M j.succ).c.lowerPlane) k

theorem excisionCapPlanes_eq_map (k : Fin (n + 1)) (w : ℂ) :
    excisionCapPlanes M γ L k w =
      (excisionCapStart M k).map (excisionCapFrame M γ L k w : Fibre →ₗ[ℝ] Fibre) := by
  cases k using Fin.cases with
  | zero => exact outputCapPlanes_eq_map (Rh) γ.out L 0 w
  | succ j => exact inputCapPlanes_eq_map (Rh) (γ.inp j) j.succ L 0 w

theorem excisionCapFrame_inv (k : Fin (n + 1)) (w : ℂ) (v : Fibre) :
    excisionCapFrameInv M γ L k w (excisionCapFrame M γ L k w v) = v := by
  cases k using Fin.cases with
  | zero => exact (outputCapFrame_inv (Rh) γ.out L w v).1
  | succ j => exact (inputCapFrame_inv (Rh) (γ.inp j) j.succ L w v).1

theorem finrank_excisionCapStart (k : Fin (n + 1)) :
    Module.finrank ℝ (excisionCapStart M k) = rk := by
  cases k using Fin.cases with
  | zero => exact finrank_upperPlane M 0
  | succ j => exact finrank_lowerPlane M j.succ

/-- **The cap frame is smooth on the closed disc away from the other punctures** (through the
filled puncture of the end). -/
theorem excisionCapFrame_contDiffAt (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ closedDisc)
    (hne : ∀ j, j ≠ k → w ≠ d₀.val.puncture j) :
    ContDiffAt ℝ ∞ (excisionCapFrame M γ L k) w := by
  cases k using Fin.cases with
  | zero =>
    refine outputCapFrame_contDiffAt (Rh) γ.out L ?_
    rw [outputCapDomain, mem_capDomain_surface]
    exact ⟨hw, hne _ (Fin.succ_ne_zero _)⟩
  | succ j =>
    refine inputCapFrame_contDiffAt (Rh) (γ.inp j) j.succ L ?_
    rw [inputCapDomain, mem_capDomain_surface]
    exact ⟨hw, hne 0 (Fin.succ_ne_zero j).symm⟩

/-- **LE-1, cap side**: the glued cap planes are maximal totally real. -/
theorem excisionCapPlane_isMaximalTotallyReal (k : Fin (n + 1)) (w : ℂ) :
    IsMaximalTotallyReal (imagUnit rk)
      ((excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ))) := by
  cases k using Fin.cases with
  | zero => exact gluedOutputCapPlane_isMaximalTotallyReal M γ.out L w
  | succ j => exact gluedInputCapPlane_isMaximalTotallyReal M j.succ (γ.inp j) L w

/-- **Bases of the glued cap planes of end `k`**, smooth on the closed disc away from the other
punctures. -/
theorem excisionCap_localBasis (k : Fin (n + 1)) :
    ∃ b : ℂ → Fin rk → Fin rk → ℂ,
      (∀ w ∈ closedDisc, (∀ j, j ≠ k → w ≠ d₀.val.puncture j) → ContDiffAt ℝ ∞ b w) ∧
      ∀ w, LinearIndependent ℝ (b w) ∧ Submodule.span ℝ (Set.range (b w)) =
        (excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  let e := Module.finBasisOfFinrankEq ℝ (excisionCapStart M k) (finrank_excisionCapStart M k)
  refine ⟨fun w j ↦ excisionCapGauge M k (excisionCapFrame M γ L k w (e j : Fibre)), ?_, ?_⟩
  · intro w hw hne
    refine contDiffAt_pi.2 fun j ↦ ?_
    exact (excisionCapGauge M k).contDiff.contDiffAt.comp w
      ((excisionCapFrame_contDiffAt M γ L k hw hne).clm_apply contDiffAt_const)
  · intro w
    rw [excisionCapPlanes_eq_map]
    exact capFrame_basis M k e (excisionCapFrame_inv M γ L k w)

end CapPlanes

/-! ### The polygon planes on the circle -/

/-- On a side point only the planes of that side are nonzero. -/
theorem iSup_polygonPlanes {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i) :
    (⨆ j, polygonPlanes M j w) = polygonPlanes M i w := by
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      exact le_rfl
    · have hn' : w ∉ d₀.val.side j := fun h ↦
        Set.disjoint_left.1 (DiscBoundaryExpansion.originalSides_separated d₀.val hj) h hw
      have h0 : polygonPlanes M j w = ⊥ := by
        change GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide j w = ⊥
        rw [GraphPolygonReferenceField.planes, dite_eq_right hn']
      rw [h0]
      exact bot_le
  · exact le_iSup (fun j ↦ polygonPlanes M j w) i

/-- **The two readings agree on the neck** in the source frame: on a side point with
`start_k < dep_k ≤ L`, `C_k (planes M.A i z) = capPlanes_k z`. -/
theorem polygonPlanes_map_endC (γ : SelectedCapPaths M) (L : ℝ) {i k : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) (h1 : (selectedEndModel M k).start < (Rh).endDepth k w)
    (h2 : (Rh).endDepth k w ≤ L) :
    (polygonPlanes M i w).map
        ((selectedEndModel M k).C ((Rh).chartCoordinate k w) : Fibre →ₗ[ℝ] Fibre) =
      excisionCapPlanes M γ L k w := by
  have hwS := side_subset_surface' d₀.val i hw
  set p := (Rh).chartCoordinate k w with hp
  have hsign : (Rh).endDepth k w = signedStripTailLength (decide (k = 0)) p :=
    endDepth_eq_signed k w
  have hpos : 0 < signedStripTailLength (decide (k = 0)) p := by
    rw [← hsign]
    linarith [(selectedEndModel M k).start_nonneg]
  obtain ⟨b', hb', hH, he⟩ := exists_side_point (selectedEndModel M k) hwS
    (side_subset_discBoundary d₀.val i hw) hpos
  have hik := side_eq_of_mem (selectedEndModel M k) hw hH he
  have hdeep : p ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    ⟨show (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) p by
      rw [← hsign]; exact h1, (Rh).chartCoordinate_mem_closedStrip k hwS⟩
  have key : ∀ v, v ∈ polygonPlanes M i w ↔
      (selectedEndModel M k).C p v ∈ excisionCapPlanes M γ L k w := by
    intro v
    rw [hik]
    cases k using Fin.cases with
    | zero =>
      have hst : (selectedEndModel M 0).start < -p.1 := by
        have : signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) p = -p.1 := by
          simp [signedStripTailLength]
        rw [← this, ← hsign]
        exact h1
      have hL : -p.1 ≤ L := by
        have : signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) p = -p.1 := by
          simp [signedStripTailLength]
        rw [← this, ← hsign]
        exact h2
      obtain ⟨-, htr⟩ := outputCapPlanes_trace (Rh) (selectedEndModel M 0) γ.out hst hL b'
      rw [he, ← hb'] at htr
      exact htr v
    | succ j =>
      have hsj : signedStripTailLength (decide (j.succ = 0)) p = p.1 := by
        simp [signedStripTailLength, Fin.succ_ne_zero]
      have hst : (selectedEndModel M j.succ).start < p.1 := by
        rw [← hsj, ← hsign]
        exact h1
      have hL : p.1 ≤ L := by
        rw [← hsj, ← hsign]
        exact h2
      obtain ⟨-, htr⟩ := inputCapPlanes_trace (Rh) (selectedEndModel M j.succ)
        (Fin.succ_ne_zero j) (γ.inp j) hst hL b'
      rw [he, ← hb'] at htr
      exact htr v
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (key v).1 hv
  · intro hy
    refine ⟨(selectedEndModel M k).Ci p y, (key _).2 ?_, ((selectedEndModel M k).C_inv p hdeep y).2⟩
    rw [((selectedEndModel M k).C_inv p hdeep y).2]
    exact hy

/-- **The two readings of the glued planes agree** on `a_k + 1 ≤ dep_k ≤ L`. -/
theorem excisionPlanes_agree (γ : SelectedCapPaths M) (L : ℝ) {i k : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) (h1 : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w)
    (h2 : (Rh).endDepth k w ≤ L) :
    (polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) =
      (excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hwS := side_subset_surface' d₀.val i hw
  have hst : (selectedEndModel M k).start < (Rh).endDepth k w := by
    linarith [selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1))]
  rw [excisionGauge_deep M hwS h1, ← polygonPlanes_map_endC M γ L hw hst h2]
  ext y
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-! ### The glued family on the circle -/

section Loop

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

/-- **End `k` is active at `z`**: `z` is its puncture, or a surface point deeper than `ρ_k + 1/2`. -/
@[expose] def excisionCapActive (k : Fin (n + 1)) (w : ℂ) : Prop :=
  w = d₀.val.puncture k ∨ (w ∈ d₀.val.surface ∧ c.ρ k + 1 / 2 < (Rh).endDepth k w)

/-- At most one end is active at a point. -/
theorem excisionCapActive_unique {k k' : Fin (n + 1)} {w : ℂ}
    (h : excisionCapActive M c k w) (h' : excisionCapActive M c k' w) : k = k' := by
  by_contra hne
  rcases h with h | ⟨hs, hd⟩ <;> rcases h' with h' | ⟨hs', hd'⟩
  · exact hne (V4.polygonDomain_puncture_injective _ (h.symm.trans h'))
  · exact hs'.2 ⟨k, h.symm⟩
  · exact hs.2 ⟨k', h'.symm⟩
  · have hpos : 0 < (Rh).endDepth k w := by linarith [c.four_lt k]
    have := endDepth_nonpos_of_ne (fun e ↦ hne e.symm) hs hpos
    linarith [c.four_lt k']

open scoped Classical in
/-- **The glued boundary family on the circle**: the cap planes through the cap gauge where an end
is active, the polygon planes through the glued gauge elsewhere. -/
@[expose] def excisionPlanes (w : Circle) : Submodule ℝ (Fin rk → ℂ) :=
  if h : ∃ k, excisionCapActive M c k w then
    (excisionCapPlanes M γ L h.choose w).map
      (excisionCapGauge M h.choose : Fibre →ₗ[ℝ] (Fin rk → ℂ))
  else (⨆ i, polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ))

theorem excisionPlanes_of_active {k : Fin (n + 1)} {w : Circle}
    (hk : excisionCapActive M c k w) :
    excisionPlanes M γ c w =
      (excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  classical
  have h : ∃ k, excisionCapActive M c k w := ⟨k, hk⟩
  rw [excisionPlanes, dite_eq_left h]
  have hk' : h.choose = k := excisionCapActive_unique M c h.choose_spec hk
  rw [hk']

theorem excisionPlanes_of_inactive {i : Fin (n + 1)} {w : Circle}
    (h : ∀ k, ¬ excisionCapActive M c k w) (hw : (w : ℂ) ∈ d₀.val.side i) :
    excisionPlanes M γ c w =
      (polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  classical
  have h' : ¬ ∃ k, excisionCapActive M c k w := fun ⟨k, hk⟩ ↦ h k hk
  rw [excisionPlanes, dite_eq_right h', iSup_polygonPlanes M hw]

theorem circle_mem_closedDisc (w : Circle) : (w : ℂ) ∈ closedDisc :=
  sphere_subset_closedBall w.2

theorem circle_mem_discBoundary (w : Circle) : (w : ℂ) ∈ discBoundary := w.2

/-- **The polygon description** on `∀ k, dep_k ≤ ρ_k + 1`. -/
theorem excisionPlanes_polygon {i : Fin (n + 1)} {w : Circle} (hw : (w : ℂ) ∈ d₀.val.side i)
    (hdep : ∀ k, (Rh).endDepth k w ≤ c.ρ k + 1) :
    excisionPlanes M γ c w =
      (polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hwS := side_subset_surface' d₀.val i hw
  by_cases ha : ∃ k, excisionCapActive M c k w
  · obtain ⟨k, hk⟩ := ha
    rw [excisionPlanes_of_active M γ c hk]
    rcases hk with hk | ⟨-, hk⟩
    · exact absurd ⟨k, hk.symm⟩ hwS.2
    · exact (excisionPlanes_agree M γ L hw (by linarith [c.deep k])
        (by linarith [hdep k, c.cap k])).symm
  · exact excisionPlanes_of_inactive M γ c (fun k hk ↦ ha ⟨k, hk⟩) hw

/-- **The cap description** on `ρ_k ≤ dep_k` and at the puncture `ζ_k`. -/
theorem excisionPlanes_cap {k : Fin (n + 1)} {w : Circle}
    (h : (w : ℂ) = d₀.val.puncture k ∨
      ((w : ℂ) ∈ d₀.val.surface ∧ c.ρ k ≤ (Rh).endDepth k w)) :
    excisionPlanes M γ c w =
      (excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  by_cases ha : excisionCapActive M c k w
  · exact excisionPlanes_of_active M γ c ha
  · rcases h with h | ⟨hs, hd⟩
    · exact absurd (Or.inl h) ha
    · have hna : ∀ k', ¬ excisionCapActive M c k' w := by
        intro k' hk'
        by_cases hkk : k' = k
        · exact ha (hkk ▸ hk')
        · rcases hk' with hk' | ⟨-, hk'⟩
          · exact hs.2 ⟨k', hk'.symm⟩
          · have hpos : 0 < (Rh).endDepth k' w := by linarith [c.four_lt k']
            have := endDepth_nonpos_of_ne (fun e ↦ hkk e.symm) hs hpos
            linarith [c.four_lt k]
      obtain ⟨i, hi⟩ := exists_side_of_mem d₀.val hs (circle_mem_discBoundary w)
      have hle : (Rh).endDepth k w ≤ c.ρ k + 1 / 2 := by
        by_contra hlt
        exact ha (Or.inr ⟨hs, lt_of_not_ge hlt⟩)
      rw [excisionPlanes_of_inactive M γ c hna hi]
      exact excisionPlanes_agree M γ L hi (by linarith [c.deep k]) (by linarith [c.cap k])

/-- **LE-1: the glued planes are maximal totally real** at every circle point. -/
theorem excisionPlanes_isMaximalTotallyReal (w : Circle) :
    IsMaximalTotallyReal (imagUnit rk) (excisionPlanes M γ c w) := by
  by_cases ha : ∃ k, excisionCapActive M c k w
  · obtain ⟨k, hk⟩ := ha
    rw [excisionPlanes_of_active M γ c hk]
    exact excisionCapPlane_isMaximalTotallyReal M γ L k w
  · have hwS : (w : ℂ) ∈ d₀.val.surface :=
      ⟨circle_mem_closedDisc w, fun ⟨k, hk⟩ ↦ ha ⟨k, Or.inl hk.symm⟩⟩
    obtain ⟨i, hi⟩ := exists_side_of_mem d₀.val hwS (circle_mem_discBoundary w)
    rw [excisionPlanes_of_inactive M γ c (fun k hk ↦ ha ⟨k, hk⟩) hi]
    exact gluedPolygonPlane_isMaximalTotallyReal M hi

/-- **LE-1: local smooth bases of the glued planes.** -/
theorem excisionPlanes_hasLocalSmoothBases : HasLocalSmoothBases (excisionPlanes M γ c) := by
  apply hasLocalSmoothBases_of_sphere
  intro w₀
  by_cases hp : ∃ k, (w₀ : ℂ) = d₀.val.puncture k
  · -- near a puncture: the cap description
    obtain ⟨k, hk⟩ := hp
    obtain ⟨V₁, hV₁, hkV₁, hdep⟩ := exists_nhds_puncture_depth (Rh) k (c.ρ k)
    let V₂ : Set ℂ := (d₀.val.puncture '' {j | j ≠ k})ᶜ
    have hV₂ : IsOpen V₂ := ((Set.toFinite _).image _).isClosed.isOpen_compl
    have hkV₂ : d₀.val.puncture k ∈ V₂ := by
      rintro ⟨j, hj, hjk⟩
      exact hj (V4.polygonDomain_puncture_injective _ hjk)
    obtain ⟨b, hb, hbasis⟩ := excisionCap_localBasis M γ L k
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, hk ▸ ⟨hkV₁, hkV₂⟩, b, ?_, fun w hw ↦ ?_⟩
    · intro y hy
      refine (hb y (sphere_subset_closedBall hy.1) fun j hj hyj ↦ hy.2.2 ⟨j, hj, hyj.symm⟩).contDiffWithinAt
    · refine ⟨(hbasis w).1, ?_⟩
      rw [(hbasis w).2]
      refine (excisionPlanes_cap M γ c ?_).symm
      by_cases hwk : (w : ℂ) = d₀.val.puncture k
      · exact Or.inl hwk
      · have hwS : (w : ℂ) ∈ d₀.val.surface := by
          refine ⟨circle_mem_closedDisc w, ?_⟩
          rintro ⟨j, hj⟩
          by_cases hjk : j = k
          · exact hwk (hjk ▸ hj.symm)
          · exact hw.2 ⟨j, hjk, hj⟩
        exact Or.inr ⟨hwS, (hdep w ⟨hw.1, hwS⟩).le⟩
  · have hwS : (w₀ : ℂ) ∈ d₀.val.surface :=
      ⟨circle_mem_closedDisc w₀, fun ⟨k, hk⟩ ↦ hp ⟨k, hk.symm⟩⟩
    obtain ⟨i, hi⟩ := exists_side_of_mem d₀.val hwS (circle_mem_discBoundary w₀)
    have hcont : ∀ k, ContinuousAt ((Rh).endDepth k) w₀ := fun k ↦
      ((Rh).endDepth_contDiffAt k hwS).continuousAt
    let V₀ : Set ℂ := (Set.range d₀.val.puncture)ᶜ
    have hV₀ : IsOpen V₀ := (Set.finite_range _).isClosed.isOpen_compl
    by_cases hdeep : ∃ k, c.ρ k < (Rh).endDepth k w₀
    · -- deep in end `k`: the cap description
      obtain ⟨k, hk⟩ := hdeep
      obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1
        ((hcont k).eventually (Ioi_mem_nhds hk))
      obtain ⟨b, hb, hbasis⟩ := excisionCap_localBasis M γ L k
      refine ⟨V₁ ∩ V₀, hV₁.inter hV₀, ⟨hw₀V₁, hwS.2⟩, b, ?_, fun w hw ↦ ?_⟩
      · intro y hy
        exact (hb y (sphere_subset_closedBall hy.1)
          fun j _ hyj ↦ hy.2.2 ⟨j, hyj.symm⟩).contDiffWithinAt
      · have hwS' : (w : ℂ) ∈ d₀.val.surface := ⟨circle_mem_closedDisc w, hw.2⟩
        refine ⟨(hbasis w).1, ?_⟩
        rw [(hbasis w).2]
        exact (excisionPlanes_cap M γ c (Or.inr ⟨hwS', (hV₁sub hw.1 : _ < _).le⟩)).symm
    · -- the polygon description
      simp only [not_exists, not_lt] at hdeep
      have hev : ∀ᶠ y in 𝓝 (w₀ : ℂ), ∀ k, (Rh).endDepth k y < c.ρ k + 1 :=
        Filter.eventually_all.2 fun k ↦
          (hcont k).eventually (Iio_mem_nhds (by linarith [hdeep k]))
      obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1 hev
      obtain ⟨V₂, hV₂, hw₀V₂, hV₂side⟩ := exists_open_side d₀.val i hi
      obtain ⟨V₃, hV₃, hw₀V₃, b, hb, hbasis⟩ := exists_polygonPlanes_localBasis M hi
      refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁.inter hV₂).inter hV₃, ⟨⟨hw₀V₁, hw₀V₂⟩, hw₀V₃⟩, b, ?_,
        fun w hw ↦ ?_⟩
      · refine hb.mono fun y hy ↦ ?_
        exact side_subset_surface' d₀.val i (hV₂side ⟨hy.2.1.2, hy.1⟩)
      · have hwi : (w : ℂ) ∈ d₀.val.side i := hV₂side ⟨hw.1.2, w.2⟩
        rw [excisionPlanes_polygon M γ c hwi fun k ↦ (hV₁sub hw.1.1 k).le]
        exact hbasis w ⟨hw.2, hwi⟩

/-- **LE-1: the glued loop** of the capped polygon (Seidel (11.9)/(12.3); the boundary condition of
the closed-disc operator of McDuff–Salamon Theorem C.1.10). -/
@[expose] def excisionLoop : TotallyRealLoop (Fin rk → ℂ) :=
  circleLoop (excisionPlanes M γ c) (excisionPlanes_isMaximalTotallyReal M γ c)
    (excisionPlanes_hasLocalSmoothBases M γ c)

theorem circlePlanes_excisionLoop (w : Circle) :
    circlePlanes (excisionLoop M γ c) w = excisionPlanes M γ c w :=
  circlePlanes_circleLoop _ _ w

/-- **LE-1: the glued loop is a smooth totally real boundary condition.** -/
theorem excisionLoop_smooth : IsSmoothTotallyRealBoundary (circlePlanes (excisionLoop M γ c)) := by
  have h : circlePlanes (excisionLoop M γ c) = excisionPlanes M γ c :=
    funext (circlePlanes_excisionLoop M γ c)
  rw [h]
  exact (excisionPlanes_hasLocalSmoothBases M γ c).isSmoothTotallyRealBoundary
    (excisionPlanes_isMaximalTotallyReal M γ c)

/-- **LE-1, polygon description**: at a side point with `dep_k ≤ ρ_k + 1` for every end, the glued
loop is the polygon planes read through the glued gauge. -/
theorem excisionLoop_polygon {i : Fin (n + 1)} {w : Circle} (hw : (w : ℂ) ∈ d₀.val.side i)
    (hdep : ∀ k, (Rh).endDepth k w ≤ c.ρ k + 1) :
    circlePlanes (excisionLoop M γ c) w =
      (polygonPlanes M i w).map (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  rw [circlePlanes_excisionLoop]
  exact excisionPlanes_polygon M γ c hw hdep

/-- **LE-1, cap description**: at the puncture `ζ_k` or at a surface point with `ρ_k ≤ dep_k`, the
glued loop is the cap planes of end `k` read through the cap gauge. -/
theorem excisionLoop_cap {k : Fin (n + 1)} {w : Circle}
    (h : (w : ℂ) = d₀.val.puncture k ∨
      ((w : ℂ) ∈ d₀.val.surface ∧ c.ρ k ≤ (Rh).endDepth k w)) :
    circlePlanes (excisionLoop M γ c) w =
      (excisionCapPlanes M γ L k w).map (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)) := by
  rw [circlePlanes_excisionLoop]
  exact excisionPlanes_cap M γ c h

/-- **LE-1, output cap description** with the literal output cap planes. -/
theorem excisionLoop_outputCap {w : Circle}
    (h : (w : ℂ) = d₀.val.puncture 0 ∨
      ((w : ℂ) ∈ d₀.val.surface ∧ c.ρ 0 ≤ (Rh).endDepth 0 w)) :
    circlePlanes (excisionLoop M γ c) w =
      (outputCapPlanes (Rh) γ.out L 0 w).map
        (excisionCapGauge M 0 : Fibre →ₗ[ℝ] (Fin rk → ℂ)) :=
  excisionLoop_cap M γ c h

/-- **LE-1, input cap description** with the literal input cap planes of end `j.succ`. -/
theorem excisionLoop_inputCap (j : Fin n) {w : Circle}
    (h : (w : ℂ) = d₀.val.puncture j.succ ∨
      ((w : ℂ) ∈ d₀.val.surface ∧ c.ρ j.succ ≤ (Rh).endDepth j.succ w)) :
    circlePlanes (excisionLoop M γ c) w =
      (inputCapPlanes (Rh) (γ.inp j) j.succ L 0 w).map
        (excisionCapGauge M j.succ : Fibre →ₗ[ℝ] (Fin rk → ℂ)) :=
  excisionLoop_cap M γ c h

end Loop

end JainFirst.Unconditional.Polygon.Caps.Excision
