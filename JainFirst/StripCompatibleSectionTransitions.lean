module

public import JainFirst.StripClosedCoordinateSmooth
public import JainFirst.StripCompatibleSectionAtlas
import all JainFirst.StripCompatibleSectionAtlas

/-!
# Smooth transitions in the closed compatible section coordinates

Compatible base fields with a supported `Cᵏ` difference and equal prescribed
boundary values give homeomorphic compatible coordinate domains. The transition
is the actual rational change of base, smooth with values in the closed target
coordinate space. Smoothness is reflected by its closed isometric inclusion;
no projection onto the compatible equations is assumed.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {K : Compacts X} (σ : X → SymplecticForm V)
  (J₀ J₁ : X → AlmostComplexStructure V) (S : Set X)

local notation "E" => NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K
local notation "A₀" => fun x ↦ LinearMap.toContinuousLinearMap
  (AlmostComplexStructure.toLinearMap (J₀ x))
local notation "A₁" => fun x ↦ LinearMap.toContinuousLinearMap
  (AlmostComplexStructure.toLinearMap (J₁ x))

private theorem rebase_mem_iff (D f : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S) :
    f ∈ compatibleSectionIncrements σ J₀ S ↔
      f + D ∈ compatibleSectionIncrements σ J₁ S := by
  have hbase (x : X) : A₁ x + (f + D) x = A₀ x + f x := by
    simp only [NormedContDiffMapSupportedIn.coe_add, Pi.add_apply, hD x]
    abel
  constructor
  · rintro ⟨hf, hfS⟩
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨L, hL, heq⟩ := hf x
      exact ⟨L, hL, (hbase x).trans heq⟩
    · change f x + D x = 0
      rw [hfS hx, hDS hx]
      exact add_zero 0
  · rintro ⟨hf, hfS⟩
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨L, hL, heq⟩ := hf x
      exact ⟨L, hL, (hbase x).symm.trans heq⟩
    · have h := hfS hx
      change f x + D x = 0 at h
      simpa only [hDS hx, Pi.zero_apply, add_zero] using h

/-- Changing the base field translates the actual compatible increments by its
supported difference. Equal prescribed boundary values are expressed by `hDS`. -/
def compatibleSectionRebase (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S) :
    compatibleSectionIncrements (k := k) (K := K) σ J₀ S ≃ₜ
      compatibleSectionIncrements (k := k) (K := K) σ J₁ S where
  toFun f := ⟨f.val + D, (rebase_mem_iff σ J₀ J₁ S D f.val hD hDS).1 f.property⟩
  invFun f := ⟨f.val - D, (rebase_mem_iff σ J₀ J₁ S D (f.val - D) hD hDS).2
    (by simpa only [sub_add_cancel] using f.property)⟩
  left_inv f := Subtype.ext (add_sub_cancel_right f.val D)
  right_inv f := Subtype.ext (sub_add_cancel f.val D)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

/-- The compatible section coordinate domains at two base fields are homeomorphic
by the genuine change of base. All compatible fields belong to both fibre charts. -/
def compatibleSectionCoordinateChange
    (h₀ : ∀ x, (σ x).Compatible (J₀ x)) (h₁ : ∀ x, (σ x).Compatible (J₁ x))
    (hA₀ : ContDiff ℝ k A₀) (hA₁ : ContDiff ℝ k A₁)
    (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S) :
    compatibleSectionCoordinateDomain (k := k) (K := K) σ J₀ S ≃ₜ
      compatibleSectionCoordinateDomain (k := k) (K := K) σ J₁ S :=
  ((compatibleSectionCayleyHomeomorph σ J₀ S h₀ hA₀).symm.trans
    (compatibleSectionRebase σ J₀ J₁ S D hD hDS)).trans
      (compatibleSectionCayleyHomeomorph σ J₁ S h₁ hA₁)

/-- The change of coordinates is exactly the previously constructed ambient
rational transition, as an equality of supported `Cᵏ` fields. -/
theorem compatibleSectionCoordinateChange_val
    (h₀ : ∀ x, (σ x).Compatible (J₀ x)) (h₁ : ∀ x, (σ x).Compatible (J₁ x))
    (hA₀ : ContDiff ℝ k A₀) (hA₁ : ContDiff ℝ k A₁)
    (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S)
    (C : compatibleSectionCoordinateDomain (k := k) (K := K) σ J₀ S) :
    (compatibleSectionCoordinateChange σ J₀ J₁ S h₀ h₁ hA₀ hA₁ D hD hDS C).val.val =
      sectionCayleyTransition hA₀ hA₁ D C.val.val := by rfl

/-- A total representative of the transition between the closed Banach coordinate
spaces, extended by zero outside its open compatible domain. -/
def compatibleSectionTransition
    (h₀ : ∀ x, (σ x).Compatible (J₀ x)) (h₁ : ∀ x, (σ x).Compatible (J₁ x))
    (hA₀ : ContDiff ℝ k A₀) (hA₁ : ContDiff ℝ k A₁)
    (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S)
    (C : cayleySectionDirections (k := k) (K := K) σ J₀ S) :
    cayleySectionDirections (k := k) (K := K) σ J₁ S := by
  classical
  exact if hC : C ∈ compatibleSectionCoordinateDomain σ J₀ S then
    (compatibleSectionCoordinateChange σ J₀ J₁ S h₀ h₁ hA₀ hA₁ D hD hDS ⟨C, hC⟩).val
  else 0

/-- On its exact open domain the transition has the rational supported-field formula. -/
theorem compatibleSectionTransition_val
    (h₀ : ∀ x, (σ x).Compatible (J₀ x)) (h₁ : ∀ x, (σ x).Compatible (J₁ x))
    (hA₀ : ContDiff ℝ k A₀) (hA₁ : ContDiff ℝ k A₁)
    (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S)
    {C : cayleySectionDirections (k := k) (K := K) σ J₀ S}
    (hC : C ∈ compatibleSectionCoordinateDomain σ J₀ S) :
    (compatibleSectionTransition σ J₀ J₁ S h₀ h₁ hA₀ hA₁ D hD hDS C).val =
      sectionCayleyTransition hA₀ hA₁ D C.val := by
  rw [compatibleSectionTransition, dite_eq_left hC]
  rfl

/-- Compatible section transitions are smooth into the actual closed target
coordinate space, to every finite order and to `C∞`. The positivity-domain
openness is supplied by continuity of the base quadratic form. -/
theorem contDiffOn_compatibleSectionTransition
    (h₀ : ∀ x, (σ x).Compatible (J₀ x)) (h₁ : ∀ x, (σ x).Compatible (J₁ x))
    (hA₀ : ContDiff ℝ k A₀) (hA₁ : ContDiff ℝ k A₁)
    (hq₀ : Continuous (fun p : X × V ↦ σ p.1 p.2 (J₀ p.1 p.2)))
    (D : E) (hD : ∀ x, D x = A₀ x - A₁ x)
    (hDS : EqOn (D : X → V →L[ℝ] V) 0 S) (n : ℕ∞) :
    ContDiffOn ℝ n (compatibleSectionTransition σ J₀ J₁ S h₀ h₁ hA₀ hA₁ D hD hDS)
      (compatibleSectionCoordinateDomain (k := k) (K := K) σ J₀ S) := by
  have hopen := isOpen_compatibleSectionCoordinateDomain (k := k) (K := K) σ J₀ S h₀ hq₀
  apply (contDiffOn_closedSubmodule_iff (cayleySectionDirections σ J₁ S)
    (isClosed_cayleySectionDirections σ J₁ S) hopen).1
  have hraw : ContDiffOn ℝ n
      (fun C : cayleySectionDirections (k := k) (K := K) σ J₀ S ↦
        sectionCayleyTransition hA₀ hA₁ D C.val)
      (compatibleSectionCoordinateDomain σ J₀ S) := by
    intro C hC
    have hunit : ∀ x, IsUnit (1 - C.val x) := fun x ↦
      SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
        (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (hC x))
    let f := (compatibleSectionCayleyHomeomorph σ J₀ S h₀ hA₀).symm ⟨C, hC⟩
    have hnew := (rebase_mem_iff σ J₀ J₁ S D f.val hD hDS).1 f.property
    have hden := increment_denominator σ J₁ S h₁ hnew
    exact ((contDiffAt_sectionCayleyTransition hA₀ hA₁ (base_square J₁) D hunit hden).comp C
      (cayleySectionDirections σ J₀ S).subtypeL.contDiff.contDiffAt).contDiffWithinAt
  exact hraw.congr fun C hC ↦ compatibleSectionTransition_val
    σ J₀ J₁ S h₀ h₁ hA₀ hA₁ D hD hDS hC

end JainFirst.UREG
