module

public import JainFirst.Pairwise.NativeCylindricalTraceHomologyCover
public import JainFirst.Pairwise.OpenCoverHomology
import all TauCeti.AlgebraicTopology.Singular.Basic
import all TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-! # The literal incoming torus generates the first homology of the full trace

The two enlarged polar products are attached successively to the actual
equatorial region. Both overlaps are proved path connected for the explicit
carrier. The final map is the literal incoming torus inclusion.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Successively adjoining two disjoint H₁-acyclic open sets with path-connected
overlaps makes the first open member surject onto the full first homology.
All maps here are the actual subset inclusions. -/
theorem traceHomology_threeSet_surjective {X : TopCat.{0}} {U P N : Set X}
    (hU : IsOpen U) (hP : IsOpen P) (hN : IsOpen N)
    (hcover : (U ∪ P) ∪ N = univ) (hPN : Disjoint P N)
    [PathConnectedSpace ↥(P ∩ U)] [PathConnectedSpace ↥(N ∩ U)]
    (hP₁ : IsZero ((TopCat.toSSet.obj (TopCat.of P)).homology Zₘ 1))
    (hN₁ : IsZero ((TopCat.toSSet.obj (TopCat.of N)).homology Zₘ 1)) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (ContinuousMap.subtypeVal U)) := by
  let W : Set X := U ∪ P
  let U' : Set W := {p | p.val ∈ U}
  let P' : Set W := {p | p.val ∈ P}
  let eU : U ≃ₜ U' := traceSubsetHomeomorph U W subset_union_left
  let eP : P ≃ₜ P' := traceSubsetHomeomorph P W subset_union_right
  let eI : ↥(P ∩ U) ≃ₜ ↥(P' ∩ U') :=
    traceSubsetHomeomorph (P ∩ U) W (inter_subset_right.trans subset_union_left)
  let : PathConnectedSpace ↥(P' ∩ U') := eI.pathConnectedSpace
  have hP'₁ : IsZero ((TopCat.toSSet.obj (TopCat.of P')).homology Zₘ 1) :=
    hP₁.of_iso (eP.symm.toHomotopyEquiv.singularHomologyIso Zₘ 1)
  have hUP' : U' ∪ P' = univ := eq_univ_of_forall (fun p => p.property)
  have hU' := OpenCoverHomology.inclusion_homologyOne_surjective
    (X := TopCat.of W) (U := U') (V := P') (hU.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) hUP' hP'₁
  let f : C(U, W) := (ContinuousMap.subtypeVal U').comp eU.toHomotopyEquiv.toFun
  have hf : Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1 f) := by
    intro z
    obtain ⟨b, hb⟩ := hU' z
    obtain ⟨a, ha⟩ := (eU.toHomotopyEquiv.bijective_singularHomologyMap ℤ 1).2 b
    refine ⟨a, ?_⟩
    change (ContinuousMap.singularHomologyMap ℤ 1
      ((ContinuousMap.subtypeVal U').comp eU.toHomotopyEquiv.toFun)) a = z
    rw [ContinuousMap.singularHomologyMap_comp, ha, hb]
  have hi : N ∩ W = N ∩ U := by
    ext p
    constructor
    · rintro ⟨hn, hu | hp⟩
      · exact ⟨hn, hu⟩
      · exact False.elim ((Set.disjoint_left.mp hPN) hp hn)
    · exact fun h => ⟨h.1, Or.inl h.2⟩
  let : PathConnectedSpace ↥(N ∩ W) := (Homeomorph.setCongr hi).symm.pathConnectedSpace
  have hW := OpenCoverHomology.inclusion_homologyOne_surjective
    (X := X) (U := W) (V := N) (hU.union hP) hN hcover hN₁
  have hfac : (ContinuousMap.subtypeVal W).comp f = ContinuousMap.subtypeVal U := by
    apply ContinuousMap.ext
    intro p
    rfl
  intro z
  obtain ⟨b, hb⟩ := hW z
  obtain ⟨a, ha⟩ := hf b
  refine ⟨a, ?_⟩
  rw [← hfac, ContinuousMap.singularHomologyMap_comp, ha, hb]

theorem traceHomologyPolar_homologyOne_zero {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (traceHomologyPolar hR sign))).homology Zₘ 1) := by
  have hz := SpherePolarCapTopology.polarProduct_homologyOne_zero hsign
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact hz.of_iso
    ((traceHomologyPolarHomeomorph hR hsmall hsign).symm.toHomotopyEquiv.singularHomologyIso Zₘ 1)

/-- The smaller equatorial region generates the full carrier's integral H₁.
The two actual enlarged caps and both overlap hypotheses are constructed. -/
theorem traceHomologyCore_inclusion_homologyOne_surjective {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (ContinuousMap.subtypeVal (traceHomologyCore hR hsmall))) := by
  let : PathConnectedSpace ↥(traceHomologyPolar hR 1 ∩ traceHomologyCore hR hsmall) :=
    traceHomologyOverlap_pathConnected hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1)
  let : PathConnectedSpace ↥(traceHomologyPolar hR (-1) ∩ traceHomologyCore hR hsmall) :=
    traceHomologyOverlap_pathConnected hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1)
  exact traceHomology_threeSet_surjective
    (X := TopCat.of (cylindricalTrace hR))
    (U := traceHomologyCore hR hsmall) (P := traceHomologyPolar hR 1)
    (N := traceHomologyPolar hR (-1))
    (traceHomologyCore_isOpen hR hsmall)
    (traceHomologyPolar_isOpen hR 1) (traceHomologyPolar_isOpen hR (-1))
    (traceHomologyCover_union hR hsmall) (traceHomologyPolars_disjoint hR)
    (traceHomologyPolar_homologyOne_zero hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1))
    (traceHomologyPolar_homologyOne_zero hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1))

theorem traceHomologyCorePiece_homologyOne_surjective {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (traceHomologyCorePiece hR hsmall)) := by
  have he : traceHomologyCorePiece hR hsmall =
      (ContinuousMap.subtypeVal (traceHomologyCore hR hsmall)).comp
        (traceHomologyCoreHomeomorph hR hsmall).toHomotopyEquiv.toFun := by
    apply ContinuousMap.ext
    intro p
    rfl
  intro z
  obtain ⟨b, hb⟩ := traceHomologyCore_inclusion_homologyOne_surjective hR hsmall z
  obtain ⟨a, ha⟩ :=
    ((traceHomologyCoreHomeomorph hR hsmall).toHomotopyEquiv.bijective_singularHomologyMap ℤ 1).2 b
  refine ⟨a, ?_⟩
  rw [he, ContinuousMap.singularHomologyMap_comp, ha, hb]

/-- The literal inclusion of the pre-existing ambient equatorial image in
the complete cylindrical carrier. Its ambient value is unchanged. -/
def traceNativeEquatorialToCylindrical {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceNativeEquatorialRegion hR hsmall, cylindricalTrace hR) where
  toFun p := ⟨p.val, by
    obtain ⟨q, hq⟩ := p.property
    have h := (traceHomologyCorePiece hR hsmall q).property
    change traceEquatorialLiftMap hR hsmall q ∈ cylindricalTrace hR at h
    exact hq ▸ h⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem traceNativeEquatorialToCylindrical_val {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : traceNativeEquatorialRegion hR hsmall) :
    (traceNativeEquatorialToCylindrical hR hsmall p).val = p.val := rfl

/-- The actual incoming torus, with its literal pointwise values, regarded
as a map into the complete cylindrical trace. -/
def traceIncomingCylindricalTorusMap {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    C(Circle × Circle, cylindricalTrace hR) :=
  (traceHomologyCorePiece hR hsmall).comp (traceIncomingTorusMap hR hsmall hq)

@[simp] theorem traceIncomingCylindricalTorusMap_val {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (p : Circle × Circle) :
    (traceIncomingCylindricalTorusMap hR hsmall hq p).val =
      (horizontalPlanarArc R (-1) horizontalTraceRotation q,
        (EdgeCircleLift.lift (surgeryEquator p.1) p.2 : UnitSphere × UnitSphere)) := rfl

theorem traceIncomingCylindricalTorusMap_eq_native {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    traceIncomingCylindricalTorusMap hR hsmall hq =
      (traceNativeEquatorialToCylindrical hR hsmall).comp
        (traceIncomingNativeTorusMap hR hsmall hq) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  rfl

/-- Every integral first-homology class of the complete actual cylindrical
trace comes from its literal incoming torus. No cover or overlap premise remains. -/
theorem traceIncomingCylindricalTorusMap_homologyOne_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (traceIncomingCylindricalTorusMap hR hsmall hq)) := by
  have hsource : Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (traceIncomingTorusMap hR hsmall hq)) := by
    let := traceIncomingTorusMap_isIso_homology hR hsmall hq 1
    exact (ConcreteCategory.bijective_of_isIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingTorusMap hR hsmall hq))) Zₘ 1)).2
  intro z
  obtain ⟨b, hb⟩ := traceHomologyCorePiece_homologyOne_surjective hR hsmall z
  obtain ⟨a, ha⟩ := hsource b
  refine ⟨a, ?_⟩
  change (ContinuousMap.singularHomologyMap ℤ 1
    ((traceHomologyCorePiece hR hsmall).comp (traceIncomingTorusMap hR hsmall hq))) a = z
  rw [ContinuousMap.singularHomologyMap_comp, ha, hb]

end JainFirst.Pairwise.GraphTrace
