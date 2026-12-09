module

public import JainFirst.PaperFaithful.Pearl2.Positivity
public import JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.Disc

/-! The actual ordered three-marked core of an ordinary binary pearl.
Its source is in the fixed counterclockwise order output, left, right.
Conformal orbit data identify maps with the same values on the closed disc. -/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- Fixed marks in the source order of the cohomological binary operation. -/
def centerMarks : Fin 3 ↪ discBoundary where
  toFun i := ⟨normalizedTriangle.puncture i, normalizedTriangle.puncture_mem_discBoundary i⟩
  inj' _ _ hab := V4.polygonDomain_puncture_injective normalizedTriangle (congrArg Subtype.val hab)

/-- A conformal orbit of an actual solution with the specified marked order.
The representative is required only on the closed disc. -/
structure Core (J : SmoothAlmostComplexStructure triangleModel TrineProduct) where
  relClass : Λ
  orbit : DiscModuli (L := triangle) J 3 relClass
  normalized : ∃ u : MarkedDisc (L := triangle) J 3 relClass,
    Quotient.mk _ u = orbit ∧ u.mark = centerMarks

namespace Core

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

def representative (u : Core J) : MarkedDisc (L := triangle) J 3 u.relClass :=
  u.normalized.choose

theorem representative_eq (u : Core J) : Quotient.mk _ u.representative = u.orbit :=
  u.normalized.choose_spec.1

theorem representative_mark (u : Core J) : u.representative.mark = centerMarks :=
  u.normalized.choose_spec.2

@[expose] def eval (u : Core J) (i : Fin 3) : TrineLevel := DiscModuli.eval i u.orbit

theorem eval_eq_representative (u : Core J) (i : Fin 3) :
    u.eval i = u.representative.map.val.eval (centerMarks i) := by
  unfold eval
  rw [← u.representative_eq]
  change u.representative.map.val.eval (u.representative.mark i) = _
  rw [u.representative_mark]

/-- An actual map at the fixed three marks realizes its own conformal orbit. -/
@[expose] def ofMap (u : HolomorphicDisc triangleModel triangle J) : Core J :=
  let v : MarkedDisc (L := triangle) J 3 u.val.relClass := ⟨u, rfl, centerMarks⟩
  ⟨u.val.relClass, Quotient.mk _ v, ⟨v, rfl, rfl⟩⟩

theorem ofMap_relClass (u : HolomorphicDisc triangleModel triangle J) :
    (ofMap u).relClass = u.val.relClass := rfl

theorem ofMap_eval (u : HolomorphicDisc triangleModel triangle J) (i : Fin 3) :
    (ofMap u).eval i = u.val.eval (centerMarks i) := rfl

/-- For already normalized cores, equality of both physical maps on their
closed source implies equality of the full marked orbit. -/
theorem eq_of_eqOn (u v : Core J)
    (h : EqOn u.representative.map.val v.representative.map.val closedDisc) : u = v := by
  have hclass : u.relClass = v.relClass :=
    u.representative.class_eq.symm.trans
      ((V4.disc_relClass_eq_of_eqOn h).trans v.representative.class_eq)
  obtain ⟨B, ub, hu⟩ := u
  obtain ⟨C, vc, hv⟩ := v
  change B = C at hclass
  subst C
  have horbit : ub = vc := by
    change (⟨B, ub, hu⟩ : Core J).orbit = (⟨B, vc, hv⟩ : Core J).orbit
    rw [← representative_eq, ← representative_eq]
    apply Quotient.sound
    refine ⟨DiscAutomorphism.refl, h, fun i ↦ ?_⟩
    change ((⟨B, ub, hu⟩ : Core J).representative.mark i : ℂ) =
      ((⟨B, vc, hv⟩ : Core J).representative.mark i : ℂ)
    rw [representative_mark, representative_mark]
  cases horbit
  rfl

theorem maslov_nonneg (hJ : trineProductForm.Tames J) (u : Core J) :
    0 ≤ trineRelativeMaslov u.relClass := by
  rw [← u.representative.class_eq]
  exact (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ _).1

theorem constant_of_class_zero (hJ : trineProductForm.Tames J) (u : Core J)
    (hu : u.relClass = 0) : ¬ u.representative.map.val.Nonconstant := by
  apply (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ u.representative.map).2.mp
  rw [u.representative.class_eq, hu, map_zero]

theorem eval_eq_eval_of_class_zero (hJ : trineProductForm.Tames J) (u : Core J)
    (hu : u.relClass = 0) (i j : Fin 3) : u.eval i = u.eval j := by
  apply Subtype.ext
  rw [u.eval_eq_representative, u.eval_eq_representative]
  by_contra hh
  exact u.constant_of_class_zero hJ hu
    ⟨⟨centerMarks i, sphere_subset_closedBall (centerMarks i).property⟩,
      ⟨centerMarks j, sphere_subset_closedBall (centerMarks j).property⟩, hh⟩

/-- At class zero the actual value at one marked point determines the
entire closed-disc map and hence its marked orbit. -/
theorem eq_of_class_zero_of_eval_zero_eq (hJ : trineProductForm.Tames J) (u v : Core J)
    (hu : u.relClass = 0) (hv : v.relClass = 0) (he : u.eval 0 = v.eval 0) : u = v := by
  have hval (a : Core J) (ha : a.relClass = 0) {z : ℂ} (hz : z ∈ closedDisc) :
      a.representative.map.val z = (a.eval 0).val := by
    rw [a.eval_eq_representative]
    by_contra hn
    exact a.constant_of_class_zero hJ ha
      ⟨⟨z, hz⟩, ⟨centerMarks 0, sphere_subset_closedBall (centerMarks 0).property⟩, hn⟩
  apply eq_of_eqOn
  intro z hz
  exact (hval u hu hz).trans ((congrArg Subtype.val he).trans (hval v hv hz).symm)

end Core

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
