module

public import JainFirst.Unconditional.ContinuationRemovable.InteriorNative
public import JainFirst.StableExtraction3PlaneRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Native energy readback for a physical continuation graph. Its vertical
quadratic density survives rescaling exactly, with no horizontal area charge. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "TG" => TangentBundle IG (R2 × M)

/-- The geometric energy uses only the vertical part of a physical graph
tangent and the original complex structure at its original source. -/
def physicalGraphVerticalDensity (D : ContinuationData form) (a : TG) : ℝ :=
  (((0 : SmoothTwoForm IR R2).prod form)).eval₂ a.1 a.2 (referencePhysicalGraphACS D a.1 a.2)

theorem physicalGraphVerticalDensity_eq (D : ContinuationData form) (a : TG) :
    physicalGraphVerticalDensity D a =
      form.eval₂ a.1.2 a.2.2 (D.complexStructure.tangentEndomorphism a.1 a.2.2) := by
  rw [physicalGraphVerticalDensity,SmoothTwoForm.eval₂_prod,Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply,referencePhysicalGraphACS_apply]
  have hzero : (0 : SmoothTwoForm IR R2).eval₂ a.1.1 a.2.1 (-a.2.1.2,a.2.1.1) = 0 := by
    rw [SmoothBundleForm.eval₂_apply]
    change (0 : R2 [⋀^Fin 2]→L[ℝ] ℝ) ![a.2.1,(-a.2.1.2,a.2.1.1)] = 0
    simp
  rw [hzero,zero_add]

theorem continuous_physicalGraphVerticalDensity (D : ContinuationData form) :
    Continuous (physicalGraphVerticalDensity D) :=
  continuous_form_pairing_on_tangentBundle _ _

theorem physicalGraphVerticalDensity_homogeneous (D : ContinuationData form) :
    TangentQuadraticHomogeneous (physicalGraphVerticalDensity D) :=
  graph_form_pairing_homogeneous _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mfderiv_fixedPhysicalGraph_complex {v : R2 → M} {z : ℂ}
    (hv : MDifferentiableAt IR I v (L z)) (b : ℂ) :
    mfderiv IC IG (fixedPhysicalGraph v ∘ L) z b =
      (L b,mfderiv IR I v (L z) (L b)) := by
  have hg : MDifferentiableAt IR IG (fixedPhysicalGraph v) (L z) :=
    mdifferentiableAt_id.prodMk hv
  have hL : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hg hL,mfderiv_eq_fderiv,Complex.equivRealProdCLM.fderiv]
  exact fixedPhysicalGraph_mfderiv hv (L b)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Applying the derivative after exact affine rescaling multiplies the
physical tangent by the same real scale. -/
theorem mfderiv_interior_planeRescale {w : ℂ → R2 × M} {z c : ℂ} {ε : ℝ}
    (hw : MDifferentiableAt IC IG w (StableExtraction.planeRescale c ε z)) (b : ℂ) :
    mfderiv IC IG (w ∘ StableExtraction.planeRescale c ε) z b =
      ε • mfderiv IC IG w (StableExtraction.planeRescale c ε z) b := by
  have hg : HasFDerivAt (StableExtraction.planeRescale c ε)
      (ε • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul ε).const_add c
  rw [mfderiv_comp z hw hg.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hg.fderiv]
  exact map_smul (mfderiv IC IG w (StableExtraction.planeRescale c ε z)) ε b

/-- Evaluating the vertical graph quadratic on a normalized tangent gives
exactly the original continuation density times the area scaling factor. -/
theorem physicalGraphVerticalDensity_planeRescale
    {D : ContinuationData form} {v : R2 → M} {z c : ℂ} {ε : ℝ}
    (hv : MDifferentiableAt IR I v (L (StableExtraction.planeRescale c ε z)))
    (hEq : LocalContinuationEquation D v (L (StableExtraction.planeRescale c ε z))) :
    let w := (fixedPhysicalGraph v ∘ L) ∘ StableExtraction.planeRescale c ε
    physicalGraphVerticalDensity D
      (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG) =
        ε ^ 2 * localContinuationDensity D v (L (StableExtraction.planeRescale c ε z)) := by
  dsimp only
  have hw : MDifferentiableAt IC IG (fixedPhysicalGraph v ∘ L)
      (StableExtraction.planeRescale c ε z) :=
    (mdifferentiableAt_id.prodMk hv).comp _
      ((Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp))
  rw [mfderiv_interior_planeRescale hw,physicalGraphVerticalDensity_homogeneous,
    physicalGraphVerticalDensity_eq,mfderiv_fixedPhysicalGraph_complex hv]
  change ε ^ 2 * form.eval₂ (v (L _)) (mfderiv IR I v (L _) (1,0))
    (D.complexStructure.tangentEndomorphism (L _,v (L _)) (mfderiv IR I v (L _) (1,0))) = _
  rw [localContinuationDensity,hEq]

/-- On a plane whose physical source projection is constant, the very
same vertical quadratic is its genuine symplectic area density. -/
theorem physicalGraphVerticalDensity_frozen_area
    (D : ContinuationData form) {w : ℂ → R2 × M} {p : R2} {z : ℂ}
    (hw : MDifferentiableAt IC IG w z) (hBase : (w z).1 = p)
    (hEq : mfderiv IC I (Prod.snd ∘ w) z Complex.I =
      (D.complexStructure.freezeSmooth p) ((Prod.snd ∘ w) z)
        (mfderiv IC I (Prod.snd ∘ w) z (1 : ℂ))) :
    physicalGraphVerticalDensity D (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG) =
      boundaryAreaDensity form (Prod.snd ∘ w) univ z := by
  have hd : mfderiv IC I (Prod.snd ∘ w) z (1 : ℂ) = (mfderiv IC IG w z (1 : ℂ)).2 := by
    rw [mfderiv_comp z mdifferentiableAt_snd hw,mfderiv_snd]
    rfl
  rw [physicalGraphVerticalDensity_eq,boundaryAreaDensity,mfderivWithin_univ,hEq,hd]
  have hF : (D.complexStructure.freezeSmooth p) (w z).2
      (mfderiv IC IG w z (1 : ℂ)).2 =
      D.complexStructure.tangentEndomorphism (w z) (mfderiv IC IG w z (1 : ℂ)).2 := by
    change ((D.complexStructure.freezeSmooth p).toEndomorphism (w z).2)
      (mfderiv IC IG w z (1 : ℂ)).2 = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact congrArg (fun s ↦ D.complexStructure.tangentEndomorphism (s,(w z).2)
      (mfderiv IC IG w z (1 : ℂ)).2) hBase.symm
  erw [hF]
  rfl

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physicalGraphVerticalDensity_planeRescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physicalGraphVerticalDensity_planeRescale

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physicalGraphVerticalDensity_frozen_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physicalGraphVerticalDensity_frozen_area
