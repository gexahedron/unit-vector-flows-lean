module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.SideFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.StripParity
import all JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane

/-!
# The cap frames on the necks (CD-5, step N)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h (the cap path carries the orientation of one brane at the
end chord to that of the other). On the neck `dep_k ≤ L` of end `k` the cap frames are cylindrical
(`inputCapCoordinate_strip`, `outputCapCoordinate_strip`, `CapPath.left`, `CapPath.right`):

* input end: identity on the lower side `t = 0`, `γ.frame 1` on the upper side `t = 1`;
* output end: identity on the upper side, `γ.frame 1` on the lower side.

With the brane clauses `InputBraneCompatible` / `OutputBraneCompatible` the cap frame applied to the start brane basis
is positively related to the brane basis of the plane of that side (`inputCapFrame_neck_pos`,
`outputCapFrame_neck_pos`).
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision
open AffineEndRadiiCaps

/-! ### Generic: positively related basis frames -/

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two bases of one subspace with the same orientation give frames related by a change of positive
determinant. -/
theorem basisFrame_eq_comp_of_orientation {Λ : Submodule ℝ V} (e e' : Basis ι ℝ Λ)
    (h : e.orientation = e'.orientation) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), basisFrame e' = basisFrame e ∘ₗ P ∧ 0 < LinearMap.det P := by
  refine ⟨(e'.equivFun.symm.trans e.equivFun).toLinearMap, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    simp [basisFrame]
  · have hmat : LinearMap.toMatrix' (e'.equivFun.symm.trans e.equivFun).toLinearMap = e.toMatrix e' := by
      ext k j
      rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
      have hs : e'.equivFun.symm (Pi.single j 1) = e' j := by
        rw [LinearEquiv.symm_apply_eq]
        funext k
        rw [Basis.equivFun_self]
        simp [Pi.single_apply, eq_comm]
      change e.equivFun (e'.equivFun.symm (Pi.single j 1)) k = _
      rw [hs]
      rfl
    rw [← LinearMap.det_toMatrix', hmat, ← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos e e').1 h

end Generic

/-! ### Cylindrical cap frames on the neck -/

section Neck

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

theorem strip_chartCoordinate (i : Fin (n + 1)) {w : ℂ} (hw : w ∈ d.surface) :
    R.strip i (R.chartCoordinate i w) = w :=
  (R.chart_apply i (R.chartCoordinate_mem_closedStrip i hw)).symm.trans (R.chart_chartCoordinate i hw)

theorem one_le_exp_pi_mul {y : ℝ} (hy : 0 ≤ y) : 1 ≤ Real.exp (Real.pi * y) :=
  Real.one_le_exp (mul_nonneg Real.pi_pos.le hy)

/-- **The input cap frame on the neck**: the identity on the lower side, `γ.frame 1` on the upper side. -/
theorem inputCapFrame_neck (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) {L : ℝ} {w : ℂ}
    (hw : w ∈ d.surface) (b : Bool)
    (hq : R.chartCoordinate i w = ((R.chartCoordinate i w).1, if b then 1 else 0))
    (hL : (R.chartCoordinate i w).1 ≤ L) :
    inputCapFrame R γ i L w = if b then γ.frame 1 else ContinuousLinearMap.id ℝ V := by
  set q := R.chartCoordinate i w with hqdef
  have hqS : q ∈ Floer.closedStrip := R.chartCoordinate_mem_closedStrip i hw
  have hx := inputCapCoordinate_strip R i L hqS
  rw [strip_chartCoordinate R i hw] at hx
  have he := one_le_exp_pi_mul (sub_nonneg.2 hL)
  rw [inputCapFrame, hx]
  cases b with
  | false =>
    have h2 : q.2 = 0 := by rw [hq]; rfl
    rw [h2, mul_zero, Real.cos_zero, mul_one]
    exact γ.left _ (by linarith)
  | true =>
    have h2 : q.2 = 1 := by rw [hq]; rfl
    rw [h2, mul_one, Real.cos_pi]
    exact γ.right _ (by linarith)

/-- **The output cap frame on the neck**: the identity on the upper side, `γ.frame 1` on the lower side. -/
theorem outputCapFrame_neck (γ : CapPath Ω J Λs Λe) {L : ℝ} {w : ℂ}
    (hw : w ∈ d.surface) (b : Bool)
    (hq : R.chartCoordinate 0 w = ((R.chartCoordinate 0 w).1, if b then 1 else 0))
    (hL : -(R.chartCoordinate 0 w).1 ≤ L) :
    outputCapFrame R γ L w = if b then ContinuousLinearMap.id ℝ V else γ.frame 1 := by
  set q := R.chartCoordinate 0 w with hqdef
  have hqS : q ∈ Floer.closedStrip := R.chartCoordinate_mem_closedStrip 0 hw
  have hpS : ((-q.1, 1 - q.2) : ℝ × ℝ) ∈ Floer.closedStrip := by
    obtain ⟨h1, h2⟩ := hqS
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  have hx := outputCapCoordinate_strip R L hpS
  have hqq : ((-(-q.1, 1 - q.2).1, 1 - (-q.1, 1 - q.2).2) : ℝ × ℝ) = q := by
    ext <;> simp
  rw [hqq, strip_chartCoordinate R 0 hw] at hx
  have he := one_le_exp_pi_mul (show 0 ≤ L - -q.1 by linarith)
  rw [outputCapFrame, hx]
  cases b with
  | false =>
    have h2 : q.2 = 0 := by rw [hq]; rfl
    simp only [h2, sub_zero, mul_one, Real.cos_pi]
    exact γ.right _ (by linarith)
  | true =>
    have h2 : q.2 = 1 := by rw [hq]; rfl
    simp only [h2, sub_self, mul_zero, Real.cos_zero, mul_one]
    exact γ.left _ (by linarith)

end Neck

/-! ### The selected necks -/

section Selected

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "ι" => Fin (Fintype.card Dt)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- The transported positive lower brane basis of end `k` (the basis of `InputBraneCompatible`). -/
abbrev loopLowerBasis [Nonempty Dt] (k : Fin (n + 1)) : Basis ι ℝ (selectedEndModel M k).c.lowerPlane :=
  braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X k) (selectedStripDataAtEnd_hamiltonian X k)
    (selectedEndChord M k) (selectedEndChart M k) (selectedEndChord_spec M k).1
    (selectedEndChord_spec M k).2.2.1

/-- The transported positive upper brane basis of end `k`. -/
abbrev loopUpperBasis [Nonempty Dt] (k : Fin (n + 1)) : Basis ι ℝ (selectedEndModel M k).c.upperPlane :=
  braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X k) (selectedStripDataAtEnd_hamiltonian X k)
    (selectedEndChord M k) (selectedEndChart M k) (selectedEndChord_spec M k).1
    (selectedEndChord_spec M k).2.2.2.1

/-- **The brane frame of side `b` of end `k`**: the lower brane basis for `b = false`, the upper one for `b = true`. -/
@[expose] def loopSideFrame [Nonempty Dt] (k : Fin (n + 1)) (b : Bool) : (ι → ℝ) →ₗ[ℝ] Fibre :=
  if b then basisFrame (loopUpperBasis M k) else basisFrame (loopLowerBasis M k)

theorem range_loopSideFrame [Nonempty Dt] (k : Fin (n + 1)) (b : Bool) :
    LinearMap.range (loopSideFrame M k b) = (selectedEndModel M k).c.planes b 0 := by
  cases b <;> simp [loopSideFrame, range_basisFrame, StripTransverseModel.planes]

theorem exists_id_pos {ι' : Type*} [Fintype ι'] [DecidableEq ι'] :
    ∃ P : (ι' → ℝ) →ₗ[ℝ] (ι' → ℝ), P = LinearMap.id ∧ 0 < LinearMap.det P :=
  ⟨LinearMap.id, rfl, by simp⟩

/-- **Input necks**: the input cap frame on the start brane basis is positively related to the brane frame of the side. -/
theorem inputCapFrame_neck_pos [Nonempty Dt] (j : Fin n)
    (γ : CapPath (selectedEndModel M j.succ).c.form (selectedEndModel M j.succ).c.complexStructure
      (selectedEndModel M j.succ).c.lowerPlane (selectedEndModel M j.succ).c.upperPlane)
    (hγ : InputBraneCompatible M j.succ γ) {L : ℝ} {w : ℂ} (hw : w ∈ d₀.val.surface) (b : Bool)
    (hq : (Rh).chartCoordinate j.succ w = (((Rh).chartCoordinate j.succ w).1, if b then 1 else 0))
    (hL : ((Rh).chartCoordinate j.succ w).1 ≤ L) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      ((inputCapFrame (Rh) γ j.succ L w : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre) ∘ₗ
          basisFrame (loopLowerBasis M j.succ) = loopSideFrame M j.succ b ∘ₗ P ∧ 0 < LinearMap.det P := by
  rw [inputCapFrame_neck (Rh) γ j.succ hw b hq hL]
  cases b with
  | false =>
    refine ⟨LinearMap.id, ?_, by simp⟩
    rfl
  | true =>
    have ho : (loopUpperBasis M j.succ).orientation = ((loopLowerBasis M j.succ).map γ.endMap).orientation := by
      rw [Basis.orientation_map]
      unfold InputBraneCompatible at hγ
      exact hγ.symm
    obtain ⟨P, hP, hdet⟩ := basisFrame_eq_comp_of_orientation _ _ ho
    refine ⟨P, ?_, hdet⟩
    simp only [loopSideFrame, ↓reduceIte]
    rw [← hP]
    refine LinearMap.ext fun v ↦ ?_
    exact capPath_frame_one_basisFrame γ _ v

/-- **Output necks**: the output cap frame on the start (upper) brane basis is positively related to the brane frame
of the side. -/
theorem outputCapFrame_neck_pos [Nonempty Dt]
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (hγ : OutputBraneCompatible M γ) {L : ℝ} {w : ℂ} (hw : w ∈ d₀.val.surface) (b : Bool)
    (hq : (Rh).chartCoordinate 0 w = (((Rh).chartCoordinate 0 w).1, if b then 1 else 0))
    (hL : -((Rh).chartCoordinate 0 w).1 ≤ L) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      ((outputCapFrame (Rh) γ L w : Fibre →L[ℝ] Fibre) : Fibre →ₗ[ℝ] Fibre) ∘ₗ
          basisFrame (loopUpperBasis M 0) = loopSideFrame M 0 b ∘ₗ P ∧ 0 < LinearMap.det P := by
  rw [outputCapFrame_neck (Rh) γ hw b hq hL]
  cases b with
  | true =>
    refine ⟨LinearMap.id, ?_, by simp⟩
    rfl
  | false =>
    have ho : (loopLowerBasis M 0).orientation = ((loopUpperBasis M 0).map γ.endMap).orientation := by
      rw [Basis.orientation_map]
      unfold OutputBraneCompatible at hγ
      exact hγ.symm
    obtain ⟨P, hP, hdet⟩ := basisFrame_eq_comp_of_orientation _ _ ho
    refine ⟨P, ?_, hdet⟩
    simp only [loopSideFrame, Bool.false_eq_true, ↓reduceIte]
    rw [← hP]
    refine LinearMap.ext fun v ↦ ?_
    exact capPath_frame_one_basisFrame γ _ v

end Selected

end JainFirst.Unconditional.Polygon.Caps.Degree
