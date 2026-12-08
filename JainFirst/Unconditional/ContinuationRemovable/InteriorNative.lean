module

public import JainFirst.Unconditional.ContinuationRemovable.InteriorGraph
public import JainFirst.Unconditional.ContinuationRemovable.InteriorEnergy
import all JainFirst.Unconditional.ContinuationCentralSmallEnergy.SmoothGraph
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Smooth interior filling for the original, arbitrary retained
continuation datum, from its original native energy and compact image. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

omit [I.Boundaryless] [T2Space M] in
/-- The literal native source graph solves the actual graph equation in
complex source coordinates, without a complete strip assumption. -/
theorem local_physical_graph_complex_equation (hf : form.IsNondegenerate)
    {D : ContinuationData form} {v : R2 → M} {z : ℂ}
    (hv : MDifferentiableAt IR I v (L z)) (hEq : LocalContinuationEquation D v (L z)) :
    mfderiv IC IG (fixedPhysicalGraph v ∘ L) z Complex.I =
      continuationPhysicalGraphACS hf D (L z,v (L z))
        (mfderiv IC IG (fixedPhysicalGraph v ∘ L) z (1 : ℂ)) := by
  have hg : MDifferentiableAt IR IG (fixedPhysicalGraph v) (L z) :=
    mdifferentiableAt_id.prodMk hv
  have hL : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  have hd (a : ℂ) : mfderiv IC IG (fixedPhysicalGraph v ∘ L) z a =
      mfderiv IR IG (fixedPhysicalGraph v) (L z) (L a) := by
    rw [mfderiv_comp z hg hL,mfderiv_eq_fderiv,Complex.equivRealProdCLM.fderiv]
    rfl
  have h := local_physical_graph_equation hf hv hEq
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simp only [ContinuousLinearMap.coe_coe,stdComplexLineReal_eq,stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  rw [hd,hd]
  exact h

omit [I.Boundaryless] [T2Space M] in
/-- Reading the second component of the literal graph recovers exactly
the given Hamiltonian-perturbed continuation equation. -/
theorem local_continuation_equation_of_graph (hf : form.IsNondegenerate)
    {D : ContinuationData form} {v : R2 → M} {z : R2}
    (hv : MDifferentiableAt IR I v z)
    (hEq : mfderiv IR IG (fixedPhysicalGraph v) z (0,1) =
      continuationPhysicalGraphACS hf D (z,v z)
        (mfderiv IR IG (fixedPhysicalGraph v) z (1,0))) :
    LocalContinuationEquation D v z := by
  erw [fixedPhysicalGraph_mfderiv hv,fixedPhysicalGraph_mfderiv hv] at hEq
  change ((0,1),mfderiv IR I v z (0,1)) =
    physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      D.complexStructure _ (z,v z) ((1,0),mfderiv IR I v z (1,0)) at hEq
  rw [physicalGraphEndomorphism_apply] at hEq
  simp only [AlmostComplexStructure.constSmooth_apply,AlmostComplexStructure.product_apply,
    neg_zero,zero_smul,sub_zero,one_smul] at hEq
  exact sub_eq_iff_eq_add.mpr (congrArg Prod.snd hEq)

/-- A compact-confined local solution of any fixed retained continuation
problem extends smoothly across an interior puncture, with the original
Hamiltonian and complex structure unchanged. The only energy premise is
integrability of the original native density, not graph area or continuity
at the missing point. -/
theorem exists_interior_continuation_filling
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → Y} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,Y) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {v : R2 → M} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ContMDiffOn IR I 3 v (L '' (ball z₀ r \ {z₀})))
    (hEq : ∀ q ∈ L '' (ball z₀ r \ {z₀}), LocalContinuationEquation D v q)
    (hvK : MapsTo v (L '' (ball z₀ r \ {z₀})) K)
    (hInt : IntegrableOn (localContinuationDensity D v) (L '' (ball z₀ r \ {z₀}))) :
    ∃ q ∈ K, Tendsto (v ∘ L) (𝓝[≠] z₀) (𝓝 q) ∧
      let f := Function.update v (L z₀) q
      ContMDiffOn IR I ∞ f (L '' ball z₀ r) ∧
        ∀ z ∈ L '' ball z₀ r, LocalContinuationEquation D f z := by
  classical
  let S := ball z₀ r \ {z₀}
  have hS : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hRS : IsOpen (L '' S) := Complex.equivRealProdCLM.toHomeomorph.isOpenMap S hS
  have hvD (z : ℂ) (hz : z ∈ S) : MDifferentiableAt IR I v (L z) :=
    (hv.contMDiffAt (hRS.mem_nhds ⟨z,hz,rfl⟩)).mdifferentiableAt (by norm_num)
  let A := L '' closedBall z₀ r
  have hA : IsCompact A := (isCompact_closedBall z₀ r).image Complex.equivRealProdCLM.continuous
  let w := fixedPhysicalGraph v ∘ L
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC IG 3 w S :=
    ((contMDiff_id.contMDiffOn.prodMk hv).comp (hL.of_le (by simp)).contMDiffOn
      (fun z hz ↦ ⟨z,hz,rfl⟩))
  have hwK : MapsTo w S (A ×ˢ K) := fun z hz ↦
    ⟨⟨z,ball_subset_closedBall hz.1,rfl⟩,hvK ⟨z,hz,rfl⟩⟩
  have hArea (C : ℝ) (hC : C ≠ 0) : IntegrableOn
      (boundaryAreaDensity ((graphPlaneForm C hC).prod form) w univ) S :=
    interior_graph_area_integrable hω.2 D _ hA hK
      (fun z hz ↦ ⟨z,ball_subset_closedBall hz.1,rfl⟩) hv hEq hvK hInt
  obtain ⟨q,hq,hlim,hSmooth,hCR⟩ := exists_interior_graph_filling hω D he heS (hA.prod hK) hr hw hwK
    (fun z hz ↦ local_physical_graph_complex_equation hω.2 (hvD z hz) (hEq _ ⟨z,hz,rfl⟩)) hArea
  have hFirst : q.1 = L z₀ := by
    have h₁ := continuous_fst.continuousAt.tendsto.comp hlim
    have h₂ : Tendsto (fun z : ℂ ↦ L z) (𝓝[≠] z₀) (𝓝 (L z₀)) :=
      Complex.equivRealProdCLM.continuous.continuousAt.tendsto.mono_left inf_le_left
    exact tendsto_nhds_unique h₁ h₂
  let f := Function.update v (L z₀) q.2
  let F := Function.update w z₀ q
  have hGraph : fixedPhysicalGraph f ∘ L = F := by
    funext z
    by_cases hz : z = z₀
    · subst z
      simp only [Function.comp_apply,F,f,Function.update_self,fixedPhysicalGraph]
      exact Prod.ext hFirst.symm rfl
    · have hLz : L z ≠ L z₀ := fun h ↦ hz (Complex.equivRealProdCLM.injective h)
      simp only [Function.comp_apply,F,f,Function.update_of_ne hz,Function.update_of_ne hLz,
        fixedPhysicalGraph,w]
  have hRead : Prod.snd ∘ F ∘ Complex.equivRealProdCLM.symm = f := by
    rw [← hGraph]
    funext z
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,fixedPhysicalGraph]
  have hfS : ContMDiffOn IR I ∞ f (L '' ball z₀ r) := by
    rw [← hRead]
    exact (contMDiff_snd.comp_contMDiffOn hSmooth).comp
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff : ContMDiff IR IC ∞ Complex.equivRealProdCLM.symm).contMDiffOn
      (by
        rintro _ ⟨z,hz,rfl⟩
        change Complex.equivRealProdCLM.symm (L z) ∈ ball z₀ r
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz)
  refine ⟨q.2,hq.2,continuous_snd.continuousAt.tendsto.comp hlim,hfS,?_⟩
  rintro z ⟨c,hc,rfl⟩
  have hfD : MDifferentiableAt IR I f (L c) :=
    (hfS.contMDiffAt ((Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
      ⟨c,hc,rfl⟩)).mdifferentiableAt (by simp)
  have h := hCR c hc
  change mfderiv IC IG F c Complex.I = continuationPhysicalGraphACS hω.2 D (F c)
    (mfderiv IC IG F c (1 : ℂ)) at h
  rw [← hGraph] at h
  have hgD : MDifferentiableAt IR IG (fixedPhysicalGraph f) (L c) :=
    mdifferentiableAt_id.prodMk hfD
  have hd (a : ℂ) : mfderiv IC IG (fixedPhysicalGraph f ∘ L) c a =
      mfderiv IR IG (fixedPhysicalGraph f) (L c) (L a) := by
    rw [mfderiv_comp c hgD (hL.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
      Complex.equivRealProdCLM.fderiv]
    rfl
  rw [hd,hd] at h
  exact local_continuation_equation_of_graph hω.2 hfD h

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.local_physical_graph_complex_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.local_physical_graph_complex_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.local_continuation_equation_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.local_continuation_equation_of_graph

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_interior_continuation_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_interior_continuation_filling
