module

public import Mathlib.Topology.TietzeExtension
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Topology.VectorBundle.Extension
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Relative Euler classes of oriented real vector bundles

A section that is nonzero on a subspace gives a map of pairs to the Thom pair.
The pullback of the Thom class lifts the ordinary Euler class. A closed subspace
with a prescribed boundary section admits an extension over the base, and the
relative class is independent of the choice of extension.
-/

public noncomputable section

open Bundle CategoryTheory Module Set TauCeti
open scoped unitInterval

universe w

namespace JainFirst

variable {B F : Type w} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {L : Set (TopCat.of B)} {s t : ∀ b, E b}

private def sectionToThomPair
    (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b))) (hL : ∀ b ∈ L, s b ≠ 0) :
    TopPair.ofSubset L ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hs⟩) (fun b hb ↦ mem_zeroSectionCompl.2 (hL b hb))

variable (o : VectorBundleOrientation F E (Fin 2)) (hF : finrank ℝ F = 2)

/-- The relative Euler class defined by a global section nonzero on `L`. -/
def relativeEulerClassOfSection
    (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b))) (hL : ∀ b ∈ L, s b ≠ 0) :
    (TopPair.ofSubset L).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2 :=
  TopPair.singularCohomologyMap (sectionToThomPair hs hL) 2 (o.thomClass hF)

/-- Under the map from relative to absolute cohomology, the relative Euler class is the Euler
class of the oriented bundle. -/
theorem singularCohomologyπ_relativeEulerClassOfSection
    (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b))) (hL : ∀ b ∈ L, s b ≠ 0) :
    (TopPair.ofSubset L).singularCohomologyπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2
      (relativeEulerClassOfSection o hF hs hL) = o.eulerClass hF := by
  have h := TopPair.singularCohomologyπ_naturality (R := (ModuleCat.of ℤ (ULift.{w} ℤ))) (k := ℤ) (M := (ModuleCat.of ℤ (ULift.{w} ℤ)))
    (sectionToThomPair hs hL) 2
  have hfst : TopPair.Hom.fst (sectionToThomPair hs hL) =
      TopCat.ofHom ⟨fun b ↦ TotalSpace.mk' F b (s b), hs⟩ := by
    unfold sectionToThomPair
    exact TopPair.ofSubsetMap_fst _ _
  erw [hfst] at h
  rw [relativeEulerClassOfSection, VectorBundleOrientation.eulerClass_def, TauCeti.eulerClass_def]
  exact (ConcreteCategory.congr_hom h (o.thomClass hF)).symm.trans
    (ConcreteCategory.congr_hom
      (congrArg ((thomPair F E).singularCohomologyπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2 ≫ ·)
        ((zeroSectionHomotopy hs).congr_singularCohomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2).symm)
      (o.thomClass hF))

private def sectionLinearHomotopy
    (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b)))
    (ht : Continuous (fun b ↦ TotalSpace.mk' F b (t b))) :
    (ContinuousMap.mk _ hs).Homotopy (ContinuousMap.mk _ ht) where
  toFun p := TotalSpace.mk' F p.2
    ((1 - (p.1 : ℝ)) • s p.2 + (p.1 : ℝ) • t p.2)
  continuous_toFun := by
    let h : Continuous (fun p : I × B ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h).smul_totalSpace (hs.comp continuous_snd)).add_totalSpace ℝ
      (h.smul_totalSpace (ht.comp continuous_snd))
  map_zero_left b := by simp
  map_one_left b := by simp

/-- Global sections that agree on `L` give the same relative Euler class. -/
theorem relativeEulerClassOfSection_eq_of_eqOn
    (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b)))
    (ht : Continuous (fun b ↦ TotalSpace.mk' F b (t b))) (heq : ∀ b ∈ L, s b = t b)
    (hsL : ∀ b ∈ L, s b ≠ 0) (htL : ∀ b ∈ L, t b ≠ 0) :
    relativeEulerClassOfSection o hF hs hsL = relativeEulerClassOfSection o hF ht htL := by
  let H := sectionLinearHomotopy hs ht
  have hH (u : I) (b : B) (hb : b ∈ L) : H (u, b) ∈ zeroSectionCompl F E := by
    apply mem_zeroSectionCompl.2
    change (1 - (u : ℝ)) • s b + (u : ℝ) • t b ≠ 0
    rw [← heq b hb, ← add_smul, sub_add_cancel, one_smul]
    exact hsL b hb
  let Hpair : TopPair.Homotopy (sectionToThomPair hs hsL) (sectionToThomPair ht htL) :=
    TopPair.ofSubsetHomotopy (X := TopCat.of B) (Y := TopCat.of (TotalSpace F E))
      (B := L) (B' := zeroSectionCompl F E) H hH
  exact ConcreteCategory.congr_hom
    (Hpair.congr_singularCohomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2) (o.thomClass hF)

/-- A continuous section on a closed subspace of a normal paracompact base extends to the whole
base when the model fibre has the Tietze extension property. -/
theorem exists_continuous_extension_of_subtype [NormalSpace B] [ParacompactSpace B]
    [TietzeExtension.{w, w} F] (hL : IsClosed L) (boundary : ∀ b : L, E b.val)
    (hBoundary : Continuous (fun b : L ↦ TotalSpace.mk' F b.val (boundary b))) :
    ∃ s : ∀ b, E b, Continuous (fun b ↦ TotalSpace.mk' F b (s b)) ∧ ∀ b : L, s b.val = boundary b := by
  classical
  let boundaryZero : ∀ b, E b := fun b ↦ if hb : b ∈ L then boundary ⟨b, hb⟩ else 0
  have hboundaryZero : ContinuousOn (fun b ↦ TotalSpace.mk' F b (boundaryZero b)) L := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hBoundary.congr (fun b ↦ by simp [boundaryZero, b.property])
  obtain ⟨s, hs, heq⟩ := exists_continuous_section_extension ℝ hL hboundaryZero
  exact ⟨s, hs, fun b ↦ (heq b b.property).trans (by simp [boundaryZero, b.property])⟩

/-- A prescribed nowhere-zero section on a closed subspace gives a relative lift of the Euler
class, represented by pulling back the Thom class along a global extension. -/
theorem exists_relativeEulerClass_of_boundarySection [NormalSpace B] [ParacompactSpace B]
    (hL : IsClosed L) (boundary : ∀ b : L, E b.val)
    (hBoundary : Continuous (fun b : L ↦ TotalSpace.mk' F b.val (boundary b))) (hboundaryZero : ∀ b, boundary b ≠ 0) :
    ∃ (s : ∀ b, E b) (hs : Continuous (fun b ↦ TotalSpace.mk' F b (s b)))
      (hsL : ∀ b ∈ L, s b ≠ 0), (∀ b : L, s b.val = boundary b) ∧
        (TopPair.ofSubset L).singularCohomologyπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 2
          (relativeEulerClassOfSection o hF hs hsL) = o.eulerClass hF := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by simp [hF])
  let : TietzeExtension.{w, w} F := .of_tvs ℝ
  obtain ⟨s, hs, heq⟩ := exists_continuous_extension_of_subtype hL boundary hBoundary
  have hsL : ∀ b ∈ L, s b ≠ 0 := fun b hb ↦ (heq ⟨b, hb⟩).symm ▸ hboundaryZero ⟨b, hb⟩
  exact ⟨s, hs, hsL, heq, singularCohomologyπ_relativeEulerClassOfSection o hF hs hsL⟩

end JainFirst
