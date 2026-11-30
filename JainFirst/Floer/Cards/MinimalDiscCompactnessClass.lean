module

public import JainFirst.Floer.DiscAnalysis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Geometry.Manifold.TubularNeighborhood.DeformationRetract
import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Relative classes of converging discs

Nearby discs with boundary on a fixed compact embedded submanifold represent the same
relative class. Tubular neighbourhoods of the target and the boundary condition let the
homotopy use line segments. Biholomorphic changes of parameter preserve the class by an
isotopy of the source.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

private def discParameter : C(TopCat.disk.{0} 2, closedDisc) :=
  ⟨fun z ↦ ⟨diskComplexParameter z, mem_closedBall_zero_iff.2 (by
      rw [diskComplexParameter, ContinuousMap.coe_mk, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 z.down.property)⟩,
    diskComplexParameter.continuous.subtype_mk _⟩

private theorem discParameter_boundary (z : TopCat.diskBoundary.{0} 2) :
    (discParameter (TopCat.diskBoundaryInclusion 2 z) : ℂ) ∈ discBoundary :=
  mem_sphere_zero_iff_norm.2 (norm_diskComplexParameter_boundary z)

private def pairHomotopyOfDisc {M : Type} [TopologicalSpace M] {L : Set M}
    {f g : diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (X := TopCat.of M) L}
    (F : C(unitInterval × closedDisc, M))
    (h₀ : ∀ z, F (0, discParameter z) = TopPair.Hom.fst f z)
    (h₁ : ∀ z, F (1, discParameter z) = TopPair.Hom.fst g z)
    (hb : ∀ t (z : closedDisc), (z : ℂ) ∈ discBoundary → F (t, z) ∈ L) :
    TopPair.Homotopy f g := by
  let a : C(unitInterval × TopCat.disk.{0} 2, M) :=
    F.comp (ContinuousMap.fst.prodMk (discParameter.comp ContinuousMap.snd))
  let b : C(unitInterval × TopCat.diskBoundary.{0} 2, unitInterval × TopCat.disk.{0} 2) :=
    ContinuousMap.fst.prodMk ((TopCat.diskBoundaryInclusion 2).hom.comp ContinuousMap.snd)
  let c : C(unitInterval × TopCat.diskBoundary.{0} 2, L) :=
    ⟨fun p ↦ ⟨a (b p), hb p.1 _ (discParameter_boundary p.2)⟩,
      (a.continuous.comp b.continuous).subtype_mk _⟩
  exact
    { fst := ⟨a, h₀, h₁⟩
      snd := ⟨c, fun z ↦ Subtype.ext ((h₀ _).trans (TopPair.Hom.w_apply f z).symm),
        fun z ↦ Subtype.ext ((h₁ _).trans (TopPair.Hom.w_apply g z).symm)⟩
      w := by ext; rfl }

namespace DiscAutomorphism

private theorem exists_blaschkeFactor (f : DiscAutomorphism) :
    ∃ (c : Circle) (a : Complex.UnitDisc),
      EqOn f.toFun (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc := by
  obtain ⟨c, a, -, h⟩ := exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    f.holomorphic f.holomorphic_inv f.interior f.interior_inv
    (f.inverse.1.mono ball_subset_closedBall) (f.inverse.2.mono ball_subset_closedBall)
  have hi : EqOn f.toFun (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) openDisc := by
    intro z hz
    let w := Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz)
    simpa [w, coe_unitDiscStandardAutomorphismEquiv_apply,
      blaschkeFactor_of_norm_lt_one a.norm_lt_one] using h w
  have hc : ContinuousOn (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc :=
    continuousOn_const.mul (analyticOnNhd_blaschkeFactor (a : ℂ)).continuousOn
  exact ⟨c, a, hi.of_subset_closure f.continuous hc ball_subset_closedBall
    (closure_ball _ one_ne_zero).ge⟩

/-- A biholomorphic reparametrization is smooth up to the boundary of the unit disc. -/
theorem contDiffOn_closedDisc (f : DiscAutomorphism) : ContDiffOn ℝ ∞ f.toFun closedDisc := by
  obtain ⟨c, a, h⟩ := f.exists_blaschkeFactor
  have hs : ContDiffOn ℝ ∞ (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc := by
    intro z hz
    exact ((analyticAt_const.mul (analyticOnNhd_blaschkeFactor (a : ℂ) z hz)).restrictScalars
      (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  exact hs.congr h

private theorem exists_boundaryPreservingHomotopy (f : DiscAutomorphism) :
    ∃ F : C(unitInterval × closedDisc, closedDisc),
      (∀ z, F (0, z) = z) ∧ (∀ z, (F (1, z) : ℂ) = f.toFun z) ∧
      ∀ t (z : closedDisc), (z : ℂ) ∈ discBoundary → (F (t, z) : ℂ) ∈ discBoundary := by
  obtain ⟨c, a, ha⟩ := f.exists_blaschkeFactor
  obtain ⟨γ⟩ : Nonempty (Path (1 : Circle) c) := PathConnectedSpace.joined _ _
  let b (t : unitInterval) : ℂ := (t : ℝ) • (a : ℂ)
  have hb (t : unitInterval) : ‖b t‖ < 1 := by
    calc
      ‖b t‖ = (t : ℝ) * ‖(a : ℂ)‖ := by rw [norm_smul, Real.norm_of_nonneg t.property.1]
      _ ≤ ‖(a : ℂ)‖ := mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ < 1 := a.norm_lt_one
  let P (p : unitInterval × closedDisc) : ℂ :=
    (γ p.1 : ℂ) * blaschkeFactor (b p.1) (p.2 : ℂ)
  have hP (p : unitInterval × closedDisc) : P p ∈ closedDisc := by
    rw [mem_closedBall_zero_iff]
    change ‖(γ p.1 : ℂ) * blaschkeFactor (b p.1) (p.2 : ℂ)‖ ≤ 1
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_blaschkeFactor_le_one (hb p.1).le (mem_closedBall_zero_iff.1 p.2.property)
  have hc : Continuous P := by
    have hγ : Continuous (fun p : unitInterval × closedDisc ↦ (γ p.1 : ℂ)) := by fun_prop
    have hba : Continuous (fun p : unitInterval × closedDisc ↦ b p.1) := by
      dsimp [b]
      fun_prop
    have hz : Continuous (fun p : unitInterval × closedDisc ↦ (p.2 : ℂ)) := by fun_prop
    have hquot : Continuous (fun p : unitInterval × closedDisc ↦
        ((p.2 : ℂ) - b p.1) / (1 - (starRingEnd ℂ) (b p.1) * (p.2 : ℂ))) :=
      (hz.sub hba).div (continuous_const.sub ((continuous_conj.comp hba).mul hz))
        (fun p ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.1 p.2.property) (hb p.1))
    exact (hγ.mul hquot).congr (fun p ↦ by simp [P, blaschkeFactor_of_norm_lt_one (hb p.1)])
  refine ⟨⟨fun p ↦ ⟨P p, hP p⟩, hc.subtype_mk hP⟩, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change P (0, z) = z.val
    simp [P, b, γ.source, blaschkeFactor_zero]
  · intro z
    change P (1, z) = f.toFun z
    simpa [P, b, γ.target] using (ha z.property).symm
  · intro t z hz
    rw [mem_sphere_zero_iff_norm]
    change ‖(γ t : ℂ) * blaschkeFactor (b t) (z : ℂ)‖ = 1
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_blaschkeFactor_eq_one (hb t).le (mem_sphere_zero_iff_norm.1 hz)

end DiscAutomorphism

section DiscClasses

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M}

namespace Disc

/-- Precomposition with a disc automorphism as a smooth map with the same boundary condition. -/
def reparametrize (u : Disc I L) (f : DiscAutomorphism) : Disc I L where
  toFun := u ∘ f.toFun
  smooth := u.smooth.comp f.contDiffOn_closedDisc.contMDiffOn f.mapsTo_closed
  boundary := u.boundary.comp f.boundary

omit [IsManifold I ∞ M] in
/-- Reparametrizing by a biholomorphism preserves the oriented relative class. -/
theorem relClass_reparametrize (u : Disc I L) (f : DiscAutomorphism) :
    (u.reparametrize f).relClass = u.relClass := by
  obtain ⟨F, h₀, h₁, hb⟩ := f.exists_boundaryPreservingHomotopy
  let G := u.closedMap.comp F
  have H : TopPair.Homotopy u.pairMap (u.reparametrize f).pairMap :=
    pairHomotopyOfDisc G (fun z ↦ congrArg u.closedMap (h₀ _))
      (fun z ↦ congrArg u (h₁ _)) (fun t z hz ↦ u.boundary (hb t z hz))
  unfold relClass
  exact (ConcreteCategory.congr_hom (H.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2)
    complexOrientedDiskClass).symm

end Disc

end DiscClasses

section CompactTarget

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N] [CompactSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {j : N → M}

/-- On a compact target, the relative class is locally constant for the uniform metric on
discs with boundary on a fixed compact embedded submanifold. -/
theorem Disc.exists_pos_relClass_eq_of_dist_lt (hj : Manifold.IsSmoothEmbedding I' I ∞ j) :
    ∃ ε > 0, ∀ (u v : Disc I (range j)), (∀ z ∈ closedDisc, dist (u z) (v z) < ε) →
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
    (1 - (p.1 : ℝ)) • e (u p.2) + (p.1 : ℝ) • e (v p.2)
  have hS (p : unitInterval × closedDisc) : dist (S p) (e (u p.2)) < min δ η := by
    refine lt_of_le_of_lt ?_ (hε' (huv p.2 p.2.property))
    have heq : S p - e (u p.2) = (p.1 : ℝ) • (e (v p.2) - e (u p.2)) := by
      simp only [S, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_comm (e (u p.2)) (e (v p.2)), dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg p.1.property.1, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg p.1.property.2
  have hSU (p : unitInterval × closedDisc) : S p ∈ U :=
    hδU (mem_thickening_iff.2 ⟨_, mem_range_self _, (hS p).trans_le (min_le_left _ _)⟩)
  have hcont : Continuous S := by
    have hu : Continuous (fun p : unitInterval × closedDisc ↦ e (u p.2)) :=
      he.continuous.comp (u.closedMap.continuous.comp continuous_snd)
    have hv : Continuous (fun p : unitInterval × closedDisc ↦ e (v p.2)) :=
      he.continuous.comp (v.closedMap.continuous.comp continuous_snd)
    have ht : Continuous (fun p : unitInterval × closedDisc ↦ (p.1 : ℝ)) := by fun_prop
    exact ((continuous_const.sub ht).smul hu).add (ht.smul hv)
  let G : C(unitInterval × closedDisc, U) := ⟨fun p ↦ ⟨S p, hSU p⟩, hcont.subtype_mk _⟩
  have hGb (t : unitInterval) (z : closedDisc) (hz : (z : ℂ) ∈ discBoundary) : G (t, z) ∈ W := by
    obtain ⟨y, hy⟩ := u.boundary hz
    exact hηV (mem_thickening_iff.2 ⟨e (u z), ⟨y, congrArg e hy⟩,
      (hS (t, z)).trans_le (min_le_right _ _)⟩)
  have H : TopPair.Homotopy (u.pairMap ≫ incl) (v.pairMap ≫ incl) := by
    refine pairHomotopyOfDisc G (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_) hGb
    · change S (0, discParameter z) = (a (u (discParameter z)) : V₀)
      simp [S, ha]
    · change S (1, discParameter z) = (a (v (discParameter z)) : V₀)
      simp [S, ha]
  let : IsIso (TopPair.singularHomologyMap incl (ModuleCat.of ℤ ℤ) 2) :=
    TopPair.isIso_singularHomologyMap_of_homotopyEquiv incl a b rfl rfl _ _
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap incl (ModuleCat.of ℤ ℤ) 2)).1
    inferInstance
  have heq := ConcreteCategory.congr_hom (H.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2)
    complexOrientedDiskClass
  simpa only [Disc.relClass, TopPair.singularHomologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] using heq

/-- Uniform convergence after biholomorphic reparametrization preserves the original discs'
integral relative classes eventually. -/
theorem Disc.eventually_relClass_eq_of_uniform_reparametrizations
    (hj : Manifold.IsSmoothEmbedding I' I ∞ j) {u : ℕ → Disc I (range j)}
    {v : Disc I (range j)} {f : ℕ → DiscAutomorphism}
    (h : TendstoUniformlyOn (fun m ↦ u m ∘ (f m).toFun) v atTop closedDisc) :
    ∀ᶠ m in atTop, (u m).relClass = v.relClass := by
  obtain ⟨ε, hε, hclass⟩ := Disc.exists_pos_relClass_eq_of_dist_lt hj
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with m hm
  rw [← (u m).relClass_reparametrize (f m)]
  apply hclass
  intro z hz
  simpa only [dist_comm, Disc.reparametrize, Function.comp_apply] using hm z hz

end CompactTarget

end JainFirst.Floer
