module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Disc
import all JainFirst.DiscAreaClassSource
import TauCeti.Geometry.Manifold.TubularNeighborhood.DeformationRetract
import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Labelled classes for continuous caps of native source patches

Capping a finite boundary-scale patch produces a continuous map of a
closed relative disc, without asserting that the added filling is a
solution. The original complex orientation and actual target label are
retained. The native uniform class stability proof works in this larger
continuous space, using the same actual tubular neighborhoods.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- A continuous closed disc retaining its literal boundary label. -/
structure LabelledContinuousDisc {M : Type} [TopologicalSpace M] (L : Set M) where
  map : C(closedDisc, M)
  atBoundary : ∀ w : closedDisc, w.val ∈ discBoundary → map w ∈ L

namespace LabelledContinuousDisc

variable {M : Type} [TopologicalSpace M] {L : Set M}

/-- The actual map of pairs in the ordered real coordinates `1, I`. -/
def pairMap (u : LabelledContinuousDisc L) :
    diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (X := TopCat.of M) L := by
  let f := u.map.comp discParameter
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (z : TopCat.diskBoundary.{0} 2) : g z ∈ L :=
    u.atBoundary _ (discParameter_boundary z)
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom ⟨fun z ↦ ⟨g z, hg z⟩, g.continuous.subtype_mk hg⟩)
    (TopCat.ext fun _ ↦ rfl)

/-- The true integral relative class of a continuous filled disc. -/
def relClass (u : LabelledContinuousDisc L) : DiscClass L :=
  TopPair.singularHomologyMap u.pairMap (ModuleCat.of ℤ ℤ) 2 complexOrientedDiskClass

end LabelledContinuousDisc

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {L : Set M}

/-- Forget only smoothness, keeping the literal underlying relative disc. -/
def Disc.toLabelledContinuousDisc (u : Disc IM L) : LabelledContinuousDisc L :=
  ⟨u.closedMap, fun _ hw ↦ u.boundary hw⟩

/-- The continuous disc reads the original map on every closed point. -/
theorem Disc.toLabelledContinuousDisc_apply (u : Disc IM L) (w : closedDisc) :
    u.toLabelledContinuousDisc.map w = u w.val := by
  unfold Disc.toLabelledContinuousDisc Disc.closedMap
  rfl

/-- Forgetting smoothness does not change the native relative class. -/
theorem Disc.toLabelledContinuousDisc_relClass (u : Disc IM L) :
    u.toLabelledContinuousDisc.relClass = u.relClass := by
  have h : u.toLabelledContinuousDisc.pairMap = u.pairMap := by
    exact TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  unfold LabelledContinuousDisc.relClass Disc.relClass
  rw [h]

section CompactTarget

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N] [CompactSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {j : N → M}

/-- The uniform class tolerance includes the continuous fillings actually
obtained by capping a physical patch, not only smooth solution discs. The
homotopy stays in the nested tubular neighborhoods of the actual pair. -/
theorem LabelledContinuousDisc.exists_pos_relClass_eq_of_dist_lt (hj : Manifold.IsSmoothEmbedding I' I ∞ j) :
    ∃ ε > 0, ∀ (u v : LabelledContinuousDisc (range j)), (∀ z : closedDisc, dist (u.map z) (v.map z) < ε) →
      u.relClass = v.relClass := by
  obtain ⟨n, e, he, hemb, heD⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let V₀ := EuclideanSpace ℝ (Fin n)
  obtain ⟨φ, T, -⟩ := exists_isTubularNeighborhood_wholeNormalBundle_subset
    (he.of_le (by norm_num)) heD hemb.injective isOpen_univ (subset_univ _)
  let U := range (univ.domRestrict φ)
  have hU : IsOpen U := T.isOpenEmbedding.isOpen_range
  have heU : range e ⊆ U := T.range_f_subset
  let ej := e ∘ j
  have hjSmooth := hj.isImmersion.contMDiff
  have hej : ContMDiff I' 𝓘(ℝ, V₀) ∞ ej := he.comp hjSmooth
  have hejD (x : N) : Injective (mfderiv I' 𝓘(ℝ, V₀) ej x) := by
    rw [show ej = e ∘ j from rfl,
      mfderiv_comp x (he.mdifferentiable (by simp) _) (hjSmooth.mdifferentiable (by simp) _)]
    exact (heD _).comp (hj.isImmersion.mfderiv_injective (by simp) x)
  obtain ⟨ψ, T', hψU⟩ := exists_isTubularNeighborhood_wholeNormalBundle_subset
    (hej.of_le (by norm_num)) hejD (hemb.injective.comp hj.isEmbedding.injective) hU (by
      rintro _ ⟨x, rfl⟩
      exact heU (mem_range_self (j x)))
  let V := range (univ.domRestrict ψ)
  have hV : IsOpen V := T'.isOpenEmbedding.isOpen_range
  have hejV : range ej ⊆ V := T'.range_f_subset
  have hVU : V ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact hψU (mem_range_self x.val)
  let W := (Subtype.val : U → V₀) ⁻¹' V
  let c : V ≃ₜ W :=
    { toFun := fun x ↦ ⟨⟨x.val, hVU x.property⟩, x.property⟩
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let a : ContinuousMap.HomotopyEquiv M U := T.homotopyEquiv
  let b : ContinuousMap.HomotopyEquiv (range j) W :=
    (hj.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.trans
      T'.homotopyEquiv).trans c.toHomotopyEquiv
  have ha (x : M) : (a x : V₀) = e x := by
    change (T.homotopyEquiv x : V₀) = e x
    rw [T.homotopyEquiv_apply, T.coe_coreMap_apply]
  have hb (x : range j) : ((b x : U) : V₀) = e x := by
    change (T'.homotopyEquiv (hj.isEmbedding.toHomeomorph.symm x) : V₀) = e x
    rw [T'.homotopyEquiv_apply, T'.coe_coreMap_apply]
    exact congrArg (fun y : range j ↦ e y) (hj.isEmbedding.toHomeomorph.apply_symm_apply x)
  let incl : TopPair.ofSubset (X := TopCat.of M) (range j) ⟶ TopPair.ofSubset W :=
    TopPair.ofHom (TopCat.ofHom a.toFun) (TopCat.ofHom b.toFun) (by
      apply TopCat.ext
      intro x
      change ↥(range j) at x
      change (b x).val = a x.val
      exact Subtype.ext ((hb x).trans (ha x.val).symm))
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range he.continuous).exists_thickening_subset_open hU heU
  obtain ⟨η, hη, hηV⟩ := (isCompact_range hej.continuous).exists_thickening_subset_open hV hejV
  have heUC := CompactSpace.uniformContinuous_of_continuous he.continuous
  obtain ⟨ε, hε, hε'⟩ := (Metric.uniformContinuous_iff.1 heUC) (min δ η) (lt_min hδ hη)
  refine ⟨ε, hε, fun u v huv ↦ ?_⟩
  let S (p : unitInterval × closedDisc) :=
    (1 - (p.1 : ℝ)) • e (u.map p.2) + (p.1 : ℝ) • e (v.map p.2)
  have hS (p : unitInterval × closedDisc) : dist (S p) (e (u.map p.2)) < min δ η := by
    refine lt_of_le_of_lt ?_ (hε' (huv p.2))
    have heq : S p - e (u.map p.2) = (p.1 : ℝ) • (e (v.map p.2) - e (u.map p.2)) := by
      simp only [S, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_comm (e (u.map p.2)) (e (v.map p.2)), dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg p.1.property.1, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg p.1.property.2
  have hSU (p : unitInterval × closedDisc) : S p ∈ U :=
    hδU (mem_thickening_iff.2 ⟨_, mem_range_self _, (hS p).trans_le (min_le_left _ _)⟩)
  have hcont : Continuous S := by
    have hu : Continuous (fun p : unitInterval × closedDisc ↦ e (u.map p.2)) :=
      he.continuous.comp (u.map.continuous.comp continuous_snd)
    have hv : Continuous (fun p : unitInterval × closedDisc ↦ e (v.map p.2)) :=
      he.continuous.comp (v.map.continuous.comp continuous_snd)
    have ht : Continuous (fun p : unitInterval × closedDisc ↦ (p.1 : ℝ)) := by fun_prop
    exact ((continuous_const.sub ht).smul hu).add (ht.smul hv)
  let G : C(unitInterval × closedDisc, U) := ⟨fun p ↦ ⟨S p, hSU p⟩, hcont.subtype_mk _⟩
  have hGb (t : unitInterval) (z : closedDisc) (hz : (z : ℂ) ∈ discBoundary) : G (t, z) ∈ W := by
    obtain ⟨y, hy⟩ := u.atBoundary z hz
    exact hηV (mem_thickening_iff.2 ⟨e (u.map z), ⟨y, congrArg e hy⟩,
      (hS (t, z)).trans_le (min_le_right _ _)⟩)
  have H : TopPair.Homotopy (u.pairMap ≫ incl) (v.pairMap ≫ incl) := by
    refine pairHomotopyOfDisc G (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_) hGb
    · change S (0, discParameter z) = (a (u.map (discParameter z)) : V₀)
      simp [S, ha]
    · change S (1, discParameter z) = (a (v.map (discParameter z)) : V₀)
      simp [S, ha]
  let : IsIso (TopPair.singularHomologyMap incl (ModuleCat.of ℤ ℤ) 2) :=
    TopPair.isIso_singularHomologyMap_of_homotopyEquiv incl a b rfl rfl _ _
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap incl (ModuleCat.of ℤ ℤ) 2)).1
    inferInstance
  have heq := ConcreteCategory.congr_hom (H.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2)
    complexOrientedDiskClass
  simpa only [LabelledContinuousDisc.relClass, TopPair.singularHomologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] using heq

end CompactTarget

end JainFirst.Floer
