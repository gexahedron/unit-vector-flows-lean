module

public import JainFirst.Floer.PolygonCapExtension
import all JainFirst.RelativeLineWinding
import all JainFirst.DiscBoundaryWinding

/-! Read relative winding in an extending determinant line frame. -/

public noncomputable section

open Bundle CategoryTheory Complex Filter Set TauCeti
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "P₂" => diskBoundaryPair 2

/-- The oriented disk winding of a line section is the degree of its
direction in an explicitly specified extending frame. -/
theorem exists_lineSectionCoordinateDegree {M ι : Type} [TopologicalSpace M]
    (C : VectorBundleCore ℂ M ℂ ι) (w : P₂ ⟶ thomPair ℂ C.Fiber)
    (v : C((P₂).fst, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (TopPair.Hom.fst w z).proj = (v z).proj) :
    ∃ (f : C(Circle, Circle)), complexLineSectionWinding w complexOrientedDiskClass = Circle.degree f.toBasedLoop ∧
      ∀ p : Circle, ∃ r : ℝ, 0 < r ∧
        let z := (P₂).map (sphereOneIsoCircleUnlifted.inv p)
        @Div.div ℂ inferInstance (TopPair.Hom.fst w z).2 (v z).2 = r • (f p : ℂ) := by
  let g := (TopPair.Hom.fst w).hom
  let a (z : (P₂).fst) : ℂ := @Div.div ℂ inferInstance (g z).2 (v z).2
  have hread (z : (P₂).fst) :
      g z = TotalSpace.mk' ℂ (v z).proj (a z • (v z).2) := by
    let r : ℂ := (g z).2
    let d : ℂ := (v z).2
    have hd : d ≠ 0 := hv z
    have ha' : r = a z * d := (div_mul_cancel₀ r hd).symm
    calc
      g z = (⟨(g z).proj,r⟩ : C.TotalSpace) := rfl
      _ = (⟨(v z).proj,r⟩ : C.TotalSpace) :=
        congrArg (fun x : M ↦ (⟨x,r⟩ : C.TotalSpace)) (hproj z)
      _ = _ := congrArg (TotalSpace.mk' ℂ (v z).proj) ha'
  have ha : Continuous a := continuous_iff_continuousAt.2 fun z ↦
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul v.continuous.continuousAt
      g.continuous.continuousAt (Eventually.of_forall hread) (hv z)
  have hb (z : (P₂).snd) : a ((P₂).map z) ≠ 0 := by
    have hg : g ((P₂).map z) ∈ zeroSectionCompl ℂ C.Fiber := by
      let q : ↥(zeroSectionCompl ℂ C.Fiber) := TopPair.Hom.snd w z
      have hq : q.val = g ((P₂).map z) := TopPair.Hom.w_apply w z
      rw [← hq]
      exact q.property
    intro hz
    exact (mem_zeroSectionCompl.mp hg) (by rw [hread, hz, zero_smul])
  let c : P₂ ⟶ complexPuncturedPair := TopPair.ofHom (TopCat.ofHom ⟨a, ha⟩)
    (TopCat.ofHom ⟨fun z ↦ ⟨a ((P₂).map z), hb z⟩,
      (ha.comp (P₂).map.hom.continuous).subtype_mk _⟩) (TopCat.ext fun _ ↦ rfl)
  let f : C(Circle, Circle) := (puncturedComplexDirection.comp (TopPair.Hom.snd c).hom).comp
    sphereOneIsoCircleUnlifted.inv.hom
  have hframe : w = scaleFramePairMap c v hv := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    rw [scaleFramePairMap_fst_apply]
    exact hread z
  let : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) := fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  refine ⟨f, ?_, ?_⟩
  · rw [hframe, complexLineSectionWinding_scaleFramePairMap, ModuleCat.comp_apply,
      complexRelativeWinding_disk]
  · intro p
    let z := (P₂).map (sphereOneIsoCircleUnlifted.inv p)
    have hpos : 0 < ‖a z‖ := norm_pos_iff.mpr (hb _)
    refine ⟨‖a z‖, hpos, ?_⟩
    change a z = ‖a z‖ • (complSingletonHomotopyEquivSphere (0 : ℂ)
      (TopPair.Hom.snd c (sphereOneIsoCircleUnlifted.inv p)) : ℂ)
    rw [coe_complSingletonHomotopyEquivSphere_apply]
    change a z = ‖a z‖ • (‖a z - 0‖⁻¹ • (a z - 0))
    rw [sub_zero, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Two directions with the same positive radial readout coincide. -/
theorem direction_eq_of_pos_smul {z w : Circle} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h : r • (z : ℂ) = s • (w : ℂ)) : z = w := by
  have hrs := congrArg norm h
  simp only [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs,
    mul_one] at hrs
  rw [← hrs] at h
  apply Circle.ext
  change (r : ℂ) * (z : ℂ) = (r : ℂ) * (w : ℂ) at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h

end JainFirst.Floer
