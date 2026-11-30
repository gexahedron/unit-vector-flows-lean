module

public import JainFirst.CornerCapDeterminantParity
public import JainFirst.ChordCapRotation
import all JainFirst.ChordCapRotation
import all JainFirst.CornerCapDeterminantParity
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
public import Mathlib.Algebra.BigOperators.Fin
import all TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
import all Mathlib.Topology.Path

/-!
# Assembly of capped boundary segments and their determinant return

Local tangent and cap frames need not agree at a seam. The next frame is based
at the preceding endpoint by composing with its initial inverse. This constructs
a continuous global frame following every supplied totally real segment.

For a finite cyclic chain the actual normalized determinant return is the product
of the local returns. The Maslov parity is zero precisely when that product is
one. No determinant closure, orientation, cap index or generator grading is a
field or an implicit premise. Geometric tangent frames and their endpoint
identifications must still be supplied in an application to a native polygon.
-/

public noncomputable section

open Module Set TauCeti
open scoped BigOperators unitInterval Classical

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def spliceFrame (A B : I → E ≃L[ℂ] E) (t : I) : E ≃L[ℂ] E :=
  if ht : (t : ℝ) ≤ 1 / 2 then
    A ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
  else (A 1).trans ((B 0).symm.trans
    (B ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩))

private theorem continuous_spliceFrame (A B : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hB : Continuous fun t ↦ (B t : E →L[ℂ] E)) :
    Continuous fun t ↦ (spliceFrame A B t : E →L[ℂ] E) := by
  let C (s : I) := (A 1).trans ((B 0).symm.trans (B s))
  let a : Path (A 0 : E →L[ℂ] E) (A 1) := ⟨⟨fun t ↦ A t, hA⟩, rfl, rfl⟩
  have hC : (fun s ↦ (C s : E →L[ℂ] E)) =
      fun s ↦ (B s : E →L[ℂ] E).comp ((A 1).trans (B 0).symm : E →L[ℂ] E) := by
    ext s v
    rfl
  let c : Path (A 1 : E →L[ℂ] E) (C 1) :=
    ⟨⟨fun s ↦ C s, hC ▸ hB.clm_comp_const _⟩, by ext v; simp [C], rfl⟩
  convert (a.trans c).continuous using 1
  ext t
  rw [Path.trans_apply]
  dsimp only [spliceFrame]
  split_ifs <;> rfl

private theorem spliceFrame_zero (A B : I → E ≃L[ℂ] E) :
    spliceFrame A B 0 = A 0 := by
  simp [spliceFrame]

private theorem spliceFrame_one (A B : I → E ≃L[ℂ] E) :
    spliceFrame A B 1 = (A 1).trans ((B 0).symm.trans (B 1)) := by
  norm_num [spliceFrame]

private theorem normalizedDet_spliceFrame (A B : I → E ≃L[ℂ] E) :
    (spliceFrame A B 1).normalizedDet / (spliceFrame A B 0).normalizedDet =
      ((A 1).normalizedDet / (A 0).normalizedDet) *
        ((B 1).normalizedDet / (B 0).normalizedDet) := by
  rw [spliceFrame_zero, spliceFrame_one]
  simp only [ContinuousLinearEquiv.normalizedDet_trans,
    ContinuousLinearEquiv.normalizedDet_symm, div_eq_mul_inv]
  ac_rfl

/-- The continuous global frame obtained by basing every next segment at the preceding end. -/
def assembledFrame : {n : ℕ} → (Fin (n + 1) → I → E ≃L[ℂ] E) → I → E ≃L[ℂ] E
  | 0, A => A 0
  | n + 1, A => spliceFrame (A 0) (assembledFrame (fun j : Fin (n + 1) ↦ A j.succ))

/-- Finite frame assembly preserves operator-norm continuity, including every seam. -/
theorem continuous_assembledFrame {n : ℕ} (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E)) :
    Continuous fun t ↦ (assembledFrame A t : E →L[ℂ] E) := by
  induction n with
  | zero => exact hA 0
  | succ n ih => exact continuous_spliceFrame _ _ (hA 0) (ih _ (fun j ↦ hA j.succ))

private theorem assembledFrame_zero {n : ℕ} (A : Fin (n + 1) → I → E ≃L[ℂ] E) :
    assembledFrame A 0 = A 0 0 := by
  cases n with
  | zero => rfl
  | succ n => exact spliceFrame_zero _ _

/-- The determinant return of the assembled frame is the product of all local returns. -/
theorem normalizedDet_assembledFrame {n : ℕ} (A : Fin (n + 1) → I → E ≃L[ℂ] E) :
    (assembledFrame A 1).normalizedDet / (assembledFrame A 0).normalizedDet =
      ∏ j, (A j 1).normalizedDet / (A j 0).normalizedDet := by
  induction n with
  | zero => simp [assembledFrame]
  | succ n ih =>
    change (spliceFrame _ _ 1).normalizedDet / (spliceFrame _ _ 0).normalizedDet = _
    rw [normalizedDet_spliceFrame, ih]
    exact (Fin.prod_univ_succ (fun j : Fin (n + 2) ↦
      (A j 1).normalizedDet / (A j 0).normalizedDet)).symm

private def framedPath (L : Submodule ℝ E)
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E)) :
    TotallyRealPath E where
  toFun t := L.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  exists_frame := ⟨L, hL, A, hA, fun _ ↦ rfl⟩

private theorem spliceFrame_planes (L M : Submodule ℝ E) (A B : I → E ≃L[ℂ] E)
    (hseam : L.map ((A 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      M.map ((B 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) (s : I) :
    L.map (((A 1).trans ((B 0).symm.trans (B s))).toLinearEquiv.toLinearMap
      |>.restrictScalars ℝ) = M.map ((B s).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  have h := congrArg (Submodule.map
    (((B 0).symm.trans (B s)).toLinearEquiv.toLinearMap.restrictScalars ℝ)) hseam
  rw [← Submodule.map_comp, ← Submodule.map_comp] at h
  convert h using 1; congr 1; ext v; simp

/-- The assembled path follows the local totally real planes after the specified seam matching. -/
def assembledBoundaryPath {n : ℕ} (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E)) : TotallyRealPath E :=
  framedPath (L 0) (hL 0) (assembledFrame A) (continuous_assembledFrame A hA)

/-- On each half the assembled boundary follows the corresponding supplied segment.
Only equality of the seam planes is required; the two local frames may differ. -/
theorem assembledBoundaryPath_trans {n : ℕ} (L : Fin (n + 2) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 2) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E))
    (hseam : (L 0).map ((A 0 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (L 1).map ((A 1 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) (t : I) :
    assembledBoundaryPath L hL A hA t =
      if ht : (t : ℝ) ≤ 1 / 2 then
        (L 0).map ((A 0 ⟨2 * t,
          (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩).toLinearEquiv.toLinearMap
            |>.restrictScalars ℝ)
      else assembledBoundaryPath (fun j : Fin (n + 1) ↦ L j.succ) (fun j ↦ hL j.succ)
        (fun j ↦ A j.succ) (fun j ↦ hA j.succ)
        ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ := by
  change (L 0).map ((spliceFrame _ _ t).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
  unfold spliceFrame
  split_ifs with ht
  · rfl
  · apply spliceFrame_planes
    rw [assembledFrame_zero]
    exact hseam

private theorem assembledBoundaryPath_zero {n : ℕ} (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E)) :
    assembledBoundaryPath L hL A hA 0 =
      (L 0).map ((A 0 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  change (L 0).map _ = _
  rw [assembledFrame_zero]

/-- Seam matching makes the terminal assembled plane equal the last prescribed plane. -/
theorem assembledBoundaryPath_one {n : ℕ} (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E))
    (hseam : ∀ j : Fin n,
      (L j.castSucc).map ((A j.castSucc 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L j.succ).map ((A j.succ 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    assembledBoundaryPath L hL A hA 1 =
      (L (Fin.last n)).map ((A (Fin.last n) 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (L 0).map (((spliceFrame _ _) 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
    rw [spliceFrame_one]
    have hs : (L 0).map ((A 0 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L 1).map ((assembledFrame (fun j : Fin (n + 1) ↦ A j.succ) 0).toLinearEquiv
          |>.toLinearMap.restrictScalars ℝ) := by
      rw [assembledFrame_zero]
      exact hseam 0
    rw [spliceFrame_planes _ _ _ _ hs]
    exact ih (fun j ↦ L j.succ) (fun j ↦ hL j.succ) (fun j ↦ A j.succ)
      (fun j ↦ hA j.succ) (fun j ↦ hseam j.succ)

/-- A cyclic chain of actual totally real boundary segments gives a capped boundary loop. -/
def assembledBoundaryLoop {n : ℕ} (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E))
    (hseam : ∀ j : Fin n,
      (L j.castSucc).map ((A j.castSucc 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L j.succ).map ((A j.succ 0).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hclose : (L (Fin.last n)).map
      ((A (Fin.last n) 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L 0).map ((A 0 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    TotallyRealLoop E :=
  (assembledBoundaryPath L hL A hA).toTotallyRealLoop (by
    rw [assembledBoundaryPath_zero, assembledBoundaryPath_one L hL A hA hseam, hclose])

/-- The determinant product of a matched cyclic chain is exactly the sign of its
Maslov index. This computes the return without assuming that it is positive. -/
theorem normalizedDet_assembledBoundaryLoop {n : ℕ}
    (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E))
    (hseam : ∀ j : Fin n,
      (L j.castSucc).map ((A j.castSucc 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L j.succ).map ((A j.succ 0).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hclose : (L (Fin.last n)).map
      ((A (Fin.last n) 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L 0).map ((A 0 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    ((∏ j, (A j 1).normalizedDet / (A j 0).normalizedDet : Circle) : ℂ) =
      (-1 : ℂ) ^ (assembledBoundaryLoop L hL A hA hseam hclose).maslovIndex := by
  rw [← normalizedDet_assembledFrame, Circle.coe_div]
  apply (div_eq_iff (assembledFrame A 0).normalizedDet.coe_ne_zero).2
  exact CornerCap.normalizedDet_endpoint (assembledBoundaryLoop L hL A hA hseam hclose)
    (assembledFrame A) (continuous_assembledFrame A hA) (fun _ ↦ rfl)

/-- The actual Maslov parity of the assembled boundary is computed by the local determinant
returns. It vanishes exactly when their product closes. -/
theorem maslovIndex_assembledBoundaryLoop_mod_two {n : ℕ}
    (L : Fin (n + 1) → Submodule ℝ E)
    (hL : ∀ j, IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (L j))
    (A : Fin (n + 1) → I → E ≃L[ℂ] E)
    (hA : ∀ j, Continuous fun t ↦ (A j t : E →L[ℂ] E))
    (hseam : ∀ j : Fin n,
      (L j.castSucc).map ((A j.castSucc 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L j.succ).map ((A j.succ 0).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hclose : (L (Fin.last n)).map
      ((A (Fin.last n) 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (L 0).map ((A 0 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    ((assembledBoundaryLoop L hL A hA hseam hclose).maslovIndex : ZMod 2) =
      if (∏ j, (A j 1).normalizedDet / (A j 0).normalizedDet) = 1 then 0 else 1 := by
  rw [CornerCap.maslovIndex_mod_two_eq_frameParity
    (assembledBoundaryLoop L hL A hA hseam hclose) (assembledFrame A)
    (continuous_assembledFrame A hA) (fun _ ↦ rfl), CornerCap.frameParity]
  have heq : (assembledFrame A 0).normalizedDet = (assembledFrame A 1).normalizedDet ↔
      (∏ j, (A j 1).normalizedDet / (A j 0).normalizedDet) = 1 := by
    rw [← normalizedDet_assembledFrame, div_eq_one]
    exact eq_comm
  simp only [heq]

private def pathBase (Λ : TotallyRealPath E) : Submodule ℝ E :=
  Classical.choose Λ.exists_frame

private theorem pathBase_maximal (Λ : TotallyRealPath E) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (pathBase Λ) :=
  (Classical.choose_spec Λ.exists_frame).1

private def pathFrame (Λ : TotallyRealPath E) : I → E ≃L[ℂ] E :=
  Classical.choose (Classical.choose_spec Λ.exists_frame).2

private theorem pathFrame_continuous (Λ : TotallyRealPath E) :
    Continuous fun t ↦ (pathFrame Λ t : E →L[ℂ] E) :=
  (Classical.choose_spec (Classical.choose_spec Λ.exists_frame).2).1

private theorem pathFrame_planes (Λ : TotallyRealPath E) (t : I) :
    Λ t = (pathBase Λ).map ((pathFrame Λ t).toLinearEquiv.toLinearMap.restrictScalars ℝ) :=
  (Classical.choose_spec (Classical.choose_spec Λ.exists_frame).2).2 t

private def loopOfPaths {n : ℕ} (Λ : Fin (n + 1) → TotallyRealPath E)
    (hseam : ∀ j : Fin n, Λ j.castSucc 1 = Λ j.succ 0)
    (hclose : Λ (Fin.last n) 1 = Λ 0 0) : TotallyRealLoop E :=
  assembledBoundaryLoop (fun j ↦ pathBase (Λ j)) (fun j ↦ pathBase_maximal (Λ j))
    (fun j ↦ pathFrame (Λ j)) (fun j ↦ pathFrame_continuous (Λ j))
    (fun j ↦ by simpa only [← pathFrame_planes] using hseam j)
    (by simpa only [← pathFrame_planes] using hclose)

variable {ι : Type*} [Fintype ι]

/-- The actual diagonal corner cap, transported by the prescribed complex fibre coordinates. -/
def transportedCornerCap (U : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (θ : ι → ℝ) :
    TotallyRealPath (ι → ℂ) :=
  (ChordCap.positiveRotationPath θ).map (fun _ ↦ U) continuous_const

/-- The transported cap starts at the actual first plane in the corner coordinates. -/
theorem transportedCornerCap_zero (U : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (θ : ι → ℝ) :
    transportedCornerCap U θ 0 = (ChordCap.realPlane ι).map
      (U.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  simp [transportedCornerCap]

/-- The transported cap ends at the actual second plane in the corner coordinates. -/
theorem transportedCornerCap_one (U : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (θ : ι → ℝ) :
    transportedCornerCap U θ 1 = (ChordCap.rotationPlane θ).map
      (U.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  simp [transportedCornerCap]

private def capSide (Λ : TotallyRealPath (ι → ℂ))
    (U : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (θ : ι → ℝ)
    (hend : Λ 1 = (ChordCap.realPlane ι).map
      (U.toLinearEquiv.toLinearMap.restrictScalars ℝ)) : TotallyRealPath (ι → ℂ) :=
  Λ.trans (transportedCornerCap U θ) (by rw [transportedCornerCap_zero]; exact hend)

/-- Assemble supplied tangent sides with explicit transported corner rotations.
All seams are matched as subspaces; local complex frames need not close or agree. -/
def cappedBoundaryLoop {n : ℕ} (Λ : Fin (n + 1) → TotallyRealPath (ι → ℂ))
    (U : Fin (n + 1) → (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (θ : Fin (n + 1) → ι → ℝ)
    (hend : ∀ j, Λ j 1 = (ChordCap.realPlane ι).map
      ((U j).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hnext : ∀ j : Fin n, (ChordCap.rotationPlane (θ j.castSucc)).map
      ((U j.castSucc).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Λ j.succ 0)
    (hclose : (ChordCap.rotationPlane (θ (Fin.last n))).map
      ((U (Fin.last n)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Λ 0 0) :
    TotallyRealLoop (ι → ℂ) :=
  loopOfPaths (fun j ↦ capSide (Λ j) (U j) (θ j) (hend j))
    (fun j ↦ by simpa only [capSide, TotallyRealPath.trans_one, TotallyRealPath.trans_zero,
      transportedCornerCap_one] using hnext j)
    (by simpa only [capSide, TotallyRealPath.trans_one, TotallyRealPath.trans_zero,
      transportedCornerCap_one] using hclose)

/-- A diagonal corner frame has its actual, generally nontrivial determinant phase. -/
theorem normalizedDet_cornerFrame (θ : ι → ℝ) :
    ((ChordCap.rotationFrame θ).normalizedDet : ℂ) =
      Complex.exp (((∑ i, θ i : ℝ) : ℂ) * Complex.I) := by
  rw [ContinuousLinearEquiv.coe_normalizedDet, ChordCap.det_rotationFrame,
    Complex.norm_exp_ofReal_mul_I]
  simp

end JainFirst.Floer.V5.Native
