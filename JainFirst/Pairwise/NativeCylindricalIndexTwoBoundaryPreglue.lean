module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryEscaping
public import JainFirst.StripGluingGeometric
import all JainFirst.Floer.Strip

/-!
# Physical boundary-preserving pregluing for actual cylindrical levels

The full time-dependent original strip datum remains untouched. A frozen
compatible structure is used ONLY to choose a common Darboux chart of the
two actual transverse branes. The maps preserve the original curved traces
and have the exact original exterior chord tails. They are approximate
maps, not asserted to solve the equation. At the original retained weight,
operator/error estimates, nonlinear correction and inverse-gluing coverage
remain necessary to construct the actual cylindrical collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryPreglueExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

private theorem actual_end_limit {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) {corner : Xₘ D}
    (hinput : input.val = ContinuousMap.const _ corner) :
    Tendsto (stripMap u.map) (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 corner) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atInput) univ isCompact_univ
  rw [hinput] at h
  apply (tendsto_prod_principal_iff (F := fun s t : ℝ ↦ stripMap u.map (s,t))).mpr
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Strip.slice_apply, stripMap, ContinuousMap.coe_const,
    chordParameter, projIcc_val, Function.comp_def, ← Function.const_def] using
    (tendstoUniformlyOn_univ.mp h)

private theorem actual_start_limit {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) {corner : Xₘ D}
    (houtput : output.val = ContinuousMap.const _ corner) :
    Tendsto (stripMap u.map) (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 corner) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atOutput) univ isCompact_univ
  rw [houtput] at h
  apply (tendsto_prod_principal_iff (F := fun s t : ℝ ↦ stripMap u.map (s,t))).mpr
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Strip.slice_apply, stripMap, ContinuousMap.coe_const,
    chordParameter, projIcc_val, Function.comp_def, ← Function.const_def] using
    (tendstoUniformlyOn_univ.mp h)

private theorem frozen_structure_compatible (t : ℝ) :
    (nativeForm D).Compatible (A.complexStructure.freezeSmooth t) := by
  have hEndomorphism (x : Xₘ D) :
      (A.complexStructure.freezeSmooth t).toEndomorphism x =
        A.complexStructure.tangentEndomorphism (t, x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact A.complexStructure.freeze_apply t x v
  refine ⟨SmoothTwoForm.invariant_iff.mpr ?_, SmoothTwoForm.tames_iff.mpr ?_⟩
  · intro x u v
    change (nativeForm D).eval₂ x ((A.complexStructure.freezeSmooth t).toEndomorphism x u)
      ((A.complexStructure.freezeSmooth t).toEndomorphism x v) = _
    rw [hEndomorphism]
    exact A.invariant t x u v
  · intro x u hu
    change 0 < (nativeForm D).eval₂ x u ((A.complexStructure.freezeSmooth t).toEndomorphism x u)
    rw [hEndomorphism]
    exact A.tame t x u hu

include hRange₀ hRange₁ in
/-- The first genuinely geometric collar step for any matching two
original native cylindrical levels: construct actual smooth preglued maps
and preserve both curved boundary branes for every sufficiently long neck.
A frozen target structure chooses coordinates only; the original equation
is not replaced by a fixed-J equation. -/
theorem exists_actual_cylindrical_boundary_pregluing
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (input middle output : HamiltonianChord A L₀ L₁)
    (u : Strip A middle output) (v : Strip A input middle) :
    let n := Module.finrank ℝ B₀
    ∃ (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ, BoundaryCoordinates n)
        (Xₘ D) (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      middle.val chordStart ∈ ψ.source ∧ ψ (middle.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage L₀ (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage L₁ P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      ∀ᶠ R : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (Iₘ D) ∞
          (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) R)
          Floer.closedStrip ∧
        (∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R (s,0) ∈ L₀) ∧
        (∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R (s,1) ∈ L₁) ∧
        (∀ z : ℝ × ℝ, z.1 ≤ -1 → StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R z = stripMap u.map (z + (R,0))) ∧
        (∀ z : ℝ × ℝ, 1 ≤ z.1 → StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) R z = stripMap v.map (z - (R,0))) := by
  obtain ⟨p,hp⟩ : ∃ p : N₀, j₀ p = middle.val chordStart := by
    exact Eq.mpr
      (congrArg (fun S : Set (Xₘ D) => middle.val chordStart ∈ S) hRange₀)
      middle.property.1
  have hUpper : middle.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle chordFinish]
    exact middle.property.2.1
  obtain ⟨q,hq⟩ : ∃ q : N₁, j₁ q = middle.val chordStart := by
    exact Eq.mpr
      (congrArg (fun S : Set (Xₘ D) => middle.val chordStart ∈ S) hRange₁) hUpper
  have hMiddle : middle.val = ContinuousMap.const _ (middle.val chordStart) :=
    ContinuousMap.ext (fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hlimu := actual_end_limit D u hMiddle
  have hlimv := actual_start_limit D v hMiddle
  rw [← hp] at hlimu hlimv
  have hStrip : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp
  obtain ⟨ψ,P₁,hψ,hzero,hflat₀,hflat₁,hdisj,hNeck⟩ :=
    StripGluing.exists_smooth_boundary_pregluing (hω D)
      (frozen_structure_compatible (A := A) D 0) hL₀ hL₁
      (hp.trans hq.symm) (hTrans middle p q hp hq)
      (by simpa only [← hStrip] using u.smooth)
      (by simpa only [← hStrip] using v.smooth)
      (fun s ↦ by
        have h : stripMap u.map (s, (0 : ℝ)) ∈ L₀ := by
          simpa only [stripMap, chordParameter, projIcc_left, chordStart] using
            u.atLower (stripParameter s)
        exact Eq.mpr (congrArg (fun S : Set (Xₘ D) => stripMap u.map (s, (0 : ℝ)) ∈ S)
          hRange₀) h)
      (fun s ↦ by
        have h : stripMap u.map (s, (1 : ℝ)) ∈ L₁ := by
          simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using
            u.atUpper (stripParameter s)
        exact Eq.mpr (congrArg (fun S : Set (Xₘ D) => stripMap u.map (s, (1 : ℝ)) ∈ S)
          hRange₁) h)
      (fun s ↦ by
        have h : stripMap v.map (s, (0 : ℝ)) ∈ L₀ := by
          simpa only [stripMap, chordParameter, projIcc_left, chordStart] using
            v.atLower (stripParameter s)
        exact Eq.mpr (congrArg (fun S : Set (Xₘ D) => stripMap v.map (s, (0 : ℝ)) ∈ S)
          hRange₀) h)
      (fun s ↦ by
        have h : stripMap v.map (s, (1 : ℝ)) ∈ L₁ := by
          simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using
            v.atUpper (stripParameter s)
        exact Eq.mpr (congrArg (fun S : Set (Xₘ D) => stripMap v.map (s, (1 : ℝ)) ∈ S)
          hRange₁) h) hlimu hlimv
  refine ⟨ψ,P₁,hp ▸ hψ,hp ▸ hzero,?_,?_,hdisj,?_⟩
  · simpa only [hRange₀] using hflat₀
  · simpa only [hRange₁] using hflat₁
  filter_upwards [hNeck] with R hR
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← hStrip] using hR.1
  · simpa only [hRange₀] using hR.2.1
  · simpa only [hRange₁] using hR.2.2
  · intro z hz
    exact StripGluing.chartPreglue_left _ _ _ hz
  · intro z hz
    exact StripGluing.chartPreglue_right _ _ _ hz

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindrical_boundary_pregluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindrical_boundary_pregluing
