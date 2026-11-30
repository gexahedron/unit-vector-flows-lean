module

public import JainFirst.SphereIntersection
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith

/-!
# The complement of the diagonal in two spheres

The projection of the space of pairs of distinct points to the first sphere
has the antipodal graph as a section. Radially normalizing the line segment from
the second point to the antipode of the first gives a deformation to that section.
-/

@[expose] public noncomputable section

open Metric Set
open scoped unitInterval

namespace JainFirst

/-- The complement of the diagonal in the product of two round spheres. -/
def offDiagonal : Set (UnitSphere × UnitSphere) := {p | p.1 ≠ p.2}

/-- The antipodal map of the round sphere. -/
def roundSphereAntipode : C(UnitSphere, UnitSphere) := ⟨Neg.neg, continuous_neg⟩

/-- The antipodal graph, viewed as a map into the complement of the diagonal. -/
def antipodalSection : C(UnitSphere, offDiagonal) := by
  let f : C(UnitSphere, UnitSphere × UnitSphere) :=
    ⟨fun x => (x, -x), continuous_id.prodMk continuous_neg⟩
  have hf (x : UnitSphere) : f x ∈ offDiagonal := by
    intro h
    change x = -x at h
    have hx : ‖(x : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hx' : (x : Vec3) ≠ 0 := by
      intro hz
      simp [hz] at hx
    have he : (x : Vec3) = -(x : Vec3) := by
      simpa only [coe_neg_sphere] using congrArg Subtype.val h
    have hz : (2 : ℝ) • (x : Vec3) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp he.symm
    exact hx' ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  exact ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩

/-- The first projection on the complement of the diagonal. -/
def offDiagonalFst : C(offDiagonal, UnitSphere) :=
  ⟨fun p => p.val.1, continuous_subtype_val.fst⟩

private def antipodalSegment (q : I × offDiagonal) : Vec3 :=
  (1 - (q.1 : ℝ)) • (q.2.val.2 : Vec3) - (q.1 : ℝ) • (q.2.val.1 : Vec3)

private theorem continuous_antipodalSegment : Continuous antipodalSegment := by
  unfold antipodalSegment
  fun_prop

private theorem antipodalSegment_ne_smul (q : I × offDiagonal) (r : ℝ) (hr : 0 ≤ r) :
    antipodalSegment q ≠ r • (q.2.val.1 : Vec3) := by
  intro he
  let a := 1 - (q.1 : ℝ)
  let x : Vec3 := q.2.val.1
  let y : Vec3 := q.2.val.2
  have ha : 0 ≤ a := sub_nonneg.mpr q.1.property.2
  have hx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.val.1.property
  have hy : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.val.2.property
  change a • y - (q.1 : ℝ) • x = r • x at he
  have h : a • y = (r + (q.1 : ℝ)) • x := by
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp he
  have hnorm := congrArg norm h
  rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg (add_nonneg hr q.1.property.1)] at hnorm
  have ha' : a ≠ 0 := by
    intro hz
    have ht : (q.1 : ℝ) = 1 := sub_eq_zero.mp hz |>.symm
    linarith
  rw [← hnorm, smul_right_inj ha'] at h
  exact q.2.property (Subtype.ext h.symm)

private theorem antipodalSegment_ne_zero (q : I × offDiagonal) : antipodalSegment q ≠ 0 := by
  simpa only [zero_smul] using antipodalSegment_ne_smul q 0 le_rfl

private def antipodalSphereSegment : C(I × offDiagonal, UnitSphere) := by
  let u : I × offDiagonal → Vec3 := NormedSpace.normalize ∘ antipodalSegment
  have hu : Continuous u := by
    change Continuous (fun q => ‖antipodalSegment q‖⁻¹ • antipodalSegment q)
    exact (continuous_antipodalSegment.norm.inv₀
      (fun q => norm_ne_zero_iff.mpr (antipodalSegment_ne_zero q))).smul
      continuous_antipodalSegment
  exact ⟨fun q => ⟨u q, mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (antipodalSegment_ne_zero q))⟩,
    hu.subtype_mk _⟩

private theorem antipodalSphereSegment_ne_first (q : I × offDiagonal) :
    antipodalSphereSegment q ≠ q.2.val.1 := by
  intro h
  have h' := congrArg (fun y : UnitSphere => ‖antipodalSegment q‖ • (y : Vec3)) h
  exact antipodalSegment_ne_smul q _ (norm_nonneg _)
    ((NormedSpace.norm_smul_normalize (antipodalSegment q)).symm.trans h')

/-- The deformation within the complement from the identity to the antipodal section. -/
@[no_expose]
def offDiagonalDeformation :
    (ContinuousMap.id offDiagonal).Homotopy (antipodalSection.comp offDiagonalFst) where
  toContinuousMap := by
    let c := (offDiagonalFst.comp ContinuousMap.snd).prodMk antipodalSphereSegment
    have hc (q : I × offDiagonal) : c q ∈ offDiagonal :=
      (antipodalSphereSegment_ne_first q).symm
    exact ⟨fun q => ⟨c q, hc q⟩, c.continuous.subtype_mk hc⟩
  map_zero_left p := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change NormedSpace.normalize (antipodalSegment (0, p)) = (p.val.2 : Vec3)
    rw [show antipodalSegment (0, p) = (p.val.2 : Vec3) by simp [antipodalSegment]]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp p.val.2.property)
  map_one_left p := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change NormedSpace.normalize (antipodalSegment (1, p)) = ((-p.val.1 : UnitSphere) : Vec3)
    rw [show antipodalSegment (1, p) = -(p.val.1 : Vec3) by simp [antipodalSegment],
      NormedSpace.normalize_neg, coe_neg_sphere,
      NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp p.val.1.property)]

/-- The complement of the diagonal retracts up to homotopy onto the first sphere. -/
def offDiagonalHomotopyEquiv : ContinuousMap.HomotopyEquiv offDiagonal UnitSphere where
  toFun := offDiagonalFst
  invFun := antipodalSection
  left_inv := ⟨ContinuousMap.Homotopy.symm offDiagonalDeformation⟩
  right_inv := by
    have h : offDiagonalFst.comp antipodalSection = ContinuousMap.id UnitSphere := by ext; rfl
    rw [h]

/-- On the complement, the second projection is homotopic to the antipode of the first. -/
theorem offDiagonal_snd_homotopic_antipode :
    (ContinuousMap.snd.comp (ContinuousMap.subtypeVal offDiagonal)).Homotopic
      (roundSphereAntipode.comp offDiagonalFst) := by
  let p : C(offDiagonal, UnitSphere) :=
    ContinuousMap.snd.comp (ContinuousMap.subtypeVal offDiagonal)
  exact ⟨(ContinuousMap.Homotopy.refl p).comp offDiagonalDeformation⟩

end JainFirst
