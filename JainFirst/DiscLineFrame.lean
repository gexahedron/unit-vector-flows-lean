module

public import JainFirst.RelativeLineWinding
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Extending frames for maps into a complex Thom pair

The pullback of a complex line over the closed disk is trivial. In a
nonvanishing frame every map to the Thom pair is given by a scalar map.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst

variable {B : Type} [TopologicalSpace B] {E : B → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- Every map into a complex line Thom pair from a pair with contractible paracompact
R₁ ambient space can be written in a frame extending over the ambient space. -/
theorem exists_eq_scaleFramePairMap {Q : TopPair.{0}} [R1Space Q.fst]
    [ParacompactSpace Q.fst] [ContractibleSpace Q.fst] (s : Q ⟶ thomPair ℂ E) :
    ∃ (f : Q ⟶ complexPuncturedPair) (v : C(Q.fst, TotalSpace ℂ E))
      (hv : ∀ z, (v z).2 ≠ 0), s = scaleFramePairMap f v hv := by
  let g : C(Q.fst, TotalSpace ℂ E) := (TopPair.Hom.fst s).hom
  let base (z : Q.fst) := (g z).proj
  have ha : Continuous base := (FiberBundle.continuous_proj ℂ E).comp g.continuous
  let : ∀ b, IsTopologicalAddGroup (E b) := VectorBundle.isTopologicalAddGroup ℂ ℂ E
  let : ∀ b, ContinuousSMul ℂ (E b) := VectorBundle.continuousSMul ℂ ℂ E
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := ℂ) (E := E) ha
  let v : C(Q.fst, TotalSpace ℂ E) :=
    ⟨fun z ↦ TotalSpace.mk' ℂ (base z) (φ z 1), hφ.comp (continuous_id.prodMk continuous_const)⟩
  have hv (z : Q.fst) : (v z).2 ≠ 0 := (map_ne_zero_iff _ (φ z).injective).2 one_ne_zero
  let a (z : Q.fst) := (φ z).symm (g z).2
  have hread (z : Q.fst) : g z = TotalSpace.mk' ℂ (v z).proj (a z • (v z).2) := by
    change g z = TotalSpace.mk' ℂ (base z) (a z • φ z 1)
    rw [← map_smul, smul_eq_mul, mul_one, show φ z (a z) = (g z).2 from
      (φ z).apply_symm_apply _]
  have hcont : Continuous a := continuous_iff_continuousAt.2 fun z ↦
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul v.continuous.continuousAt
      g.continuous.continuousAt (Filter.Eventually.of_forall hread) (hv z)
  have hb (z : Q.snd) : a (Q.map z) ≠ 0 := by
    have hz : g (Q.map z) ∈ zeroSectionCompl ℂ E := by
      let w : ↥(zeroSectionCompl ℂ E) := TopPair.Hom.snd s z
      have hw : w.val = g (Q.map z) := TopPair.Hom.w_apply s z
      rw [← hw]
      exact w.property
    intro h
    exact (mem_zeroSectionCompl.1 hz) (by rw [hread, h, zero_smul])
  let f : Q ⟶ complexPuncturedPair := TopPair.ofHom
    (TopCat.ofHom ⟨a, hcont⟩)
    (TopCat.ofHom ⟨fun z ↦ ⟨a (Q.map z), hb z⟩,
      (hcont.comp Q.map.hom.continuous).subtype_mk _⟩) (TopCat.ext fun _ ↦ rfl)
  refine ⟨f, v, hv, TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)⟩
  rw [scaleFramePairMap_fst_apply]
  exact hread z

variable [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]

/-- Every continuous disc map of pairs admits an extending line coordinate in which the
relative Euler pairing is the winding of the boundary section. -/
theorem exists_complexLineSectionWinding_diskCoordinates {P : TopPair.{0}}
    (s : P ⟶ thomPair ℂ E) (u : diskBoundaryPair.{0} 2 ⟶ P) :
    ∃ (f : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair)
      (v : C((diskBoundaryPair.{0} 2).fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0),
      u ≫ s = scaleFramePairMap f v hv ∧
      complexLineSectionWinding s
          (TopPair.singularHomologyMap u (ModuleCat.of ℤ ℤ) 2 complexOrientedDiskClass) =
        Circle.degree
          ((puncturedComplexDirection.comp (TopPair.Hom.snd f).hom).comp
            sphereOneIsoCircleUnlifted.inv.hom).toBasedLoop := by
  let : R1Space (diskBoundaryPair.{0} 2).fst := by
    change R1Space (TopCat.disk.{0} 2)
    infer_instance
  let : ParacompactSpace (diskBoundaryPair.{0} 2).fst := by
    change ParacompactSpace (TopCat.disk.{0} 2)
    infer_instance
  obtain ⟨f, v, hv, hframe⟩ := exists_eq_scaleFramePairMap (u ≫ s)
  refine ⟨f, v, hv, hframe, ?_⟩
  have h := complexLineSectionWinding_comp s u
  rw [hframe, complexLineSectionWinding_scaleFramePairMap] at h
  exact (ConcreteCategory.congr_hom h complexOrientedDiskClass).trans
    (complexRelativeWinding_disk f)

end JainFirst
