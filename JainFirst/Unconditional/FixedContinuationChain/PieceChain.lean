module

public import JainFirst.Unconditional.FixedContinuationChain.Piece
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore

/-! Telescope the two original collar prisms as well as the analytic end
contributions. Only equality of the physical path and its clock is used. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

set_option Elab.async false
local notation "side" d:max => ite (d = true) chordFinish chordStart

namespace Piece

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  {W : NativeCylindricalTestWindow hR} {L : Bool → Set (Xₘ D)}
  (C : MixedStageCobordismRelativeSections D L)
  (c : (ℝ × (I → Xₘ D)) → ℝ) (p : Piece W L)

def taperedEnd (d : Bool) : I → Xₘ D := fun t ↦ p.slice 0 (side d,t)

def charge (d : Bool) : ℝ := c (p.face d) + endAngle C (p.taperedEnd d)

def Indexed (k : ℤ) : Prop :=
  SquareIndex C (p.slice 0) p.taperedEnd (charge C c p) k

theorem taperedEnd_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) :
    p.taperedEnd d = q.taperedEnd j := funext fun t ↦ DFunLike.congr_fun (path_eq h 0) t

theorem charge_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) :
    charge C c p d = charge C c q j := by
  unfold charge
  rw [h,taperedEnd_eq h]

variable {N : ℕ} (q : Fin (N+1) → Piece W L)
  (ho : (q 0).face false = p.face false)
  (hi : (q (Fin.last N)).face true = p.face true)
  (hm : ∀ i : Fin N, (q i.castSucc).face true = (q i.succ).face false)

include ho hi hm

theorem closed (τ : I) :
    PolygonClass.boundary (X := TopCat.of (Xₘ D)) L
      (p.classAt τ - ∑ i, (q i).classAt τ) = 0 := by
  rw [map_sub,map_sum,p.boundary_classAt]
  simp only [boundary_classAt]
  rw [sum_end_differences (fun i ↦ (q i).endChain τ false) (fun i ↦ (q i).endChain τ true)
    (fun i ↦ endChain_eq (hm i) τ), endChain_eq hi τ, endChain_eq ho τ,sub_self]

theorem collar_difference :
    p.classAt 1 - ∑ i, (q i).classAt 1 = p.classAt 0 - ∑ i, (q i).classAt 0 := by
  have hh (w : Piece W L) :
      w.classAt 1 = w.classAt 0 + (w.correction true - w.correction false) := by
    rw [w.class_correction]
    abel
  simp only [hh,Finset.sum_add_distrib]
  rw [sum_end_differences (fun i ↦ (q i).correction false) (fun i ↦ (q i).correction true)
    (fun i ↦ correction_eq (hm i)), correction_eq hi, correction_eq ho]
  abel

theorem chain_index {k : ℤ} {l : Fin (N+1) → ℤ}
    (hu : Indexed C c p k) (hv : ∀ i, Indexed C c (q i) (l i)) :
    ∃ B : (PolygonClass.boundary (X := TopCat.of (Xₘ D)) L).ker,
      B.val = p.classAt 1 - ∑ i, (q i).classAt 1 ∧ k - ∑ i, l i = C.maslov B := by
  let B : (PolygonClass.boundary (X := TopCat.of (Xₘ D)) L).ker :=
    ⟨_,closed p q ho hi hm 1⟩
  refine ⟨B,rfl,?_⟩
  exact matched_indices C (p.slice 0) (fun i ↦ (q i).slice 0)
    (p.slice_low 0) (p.slice_high 0) (fun i ↦ (q i).slice_low 0) (fun i ↦ (q i).slice_high 0)
    p.taperedEnd (fun i ↦ (q i).taperedEnd) (charge C c p) (fun i ↦ charge C c (q i))
    k l hu hv (taperedEnd_eq ho) (taperedEnd_eq hi) (fun i ↦ taperedEnd_eq (hm i))
    (charge_eq C c ho) (charge_eq C c hi) (fun i ↦ charge_eq C c (hm i)) B
    (collar_difference p q ho hi hm)

end Piece

end JainFirst.Unconditional.FixedContinuationChain
