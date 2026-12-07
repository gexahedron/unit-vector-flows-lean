module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.HolomorphicGraphSignedReading
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Lifting a confined graph into its open tame region preserves the
original equation, energy density, and embedded derivatives. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

/-- A graph in an open region is read by the exact subtype map at every
confined point. Values outside the chosen source region play no role. -/
def openGraphLift (U : Opens M) (base : U) (w : R2 → M) (z : R2) : U := by
  classical
  exact if h : w z ∈ U then ⟨w z,h⟩ else base

theorem openGraphLift_read (U : Opens M) (base : U) (w : R2 → M) {z : R2}
    (h : w z ∈ U) : (openGraphLift U base w z : M) = w z := by
  simp [openGraphLift, h]

omit [IsManifold I ∞ M] in
theorem openGraphLift_smooth_on (U : Opens M) (base : U) {w : R2 → M} {S : Set R2}
    {n : ℕ∞ω} (hw : ContMDiffOn Ib I n w S) (hU : MapsTo w S U) :
    ContMDiffOn Ib I n (openGraphLift U base w) S := by
  apply (ContMDiffOn.subtypeVal_comp_iff U _ S).mp
  exact hw.congr fun _ h ↦ openGraphLift_read U base w (hU h)

theorem openGraphLift_preserves_graph_equation
    (U : Opens M) (base : U) {w : R2 → M} {z : R2}
    (hU : ∀ᶠ q in 𝓝 z, w q ∈ U)
    {J : SmoothAlmostComplexStructure I M}
    (he : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (w z)) (mfderiv Ib I w z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((restrictGraphStructure J U).almostComplexStructureAt (openGraphLift U base w z))
      (mfderiv Ib I (openGraphLift U base w) z).toLinearMap := by
  let v := openGraphLift U base w
  let L := Manifold.tangentSpaceOpenEquiv (I := I) (v z)
  have hrec : (Subtype.val : U → M) ∘ v =ᶠ[𝓝 z] w :=
    hU.mono fun _ h ↦ openGraphLift_read U base w h
  have hbase : (v z : M) = w z := hrec.eq_of_nhds
  have hd (a : R2) : L (mfderiv Ib I v z a) = mfderiv Ib I w z a := by
    have h := DFunLike.congr_fun (hrec.mfderiv_eq (I := Ib) (I' := I)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    change mfderiv Ib I v z a = mfderiv Ib I w z a at h
    change Manifold.tangentSpaceOpenEquiv (I := I) (v z) (mfderiv Ib I v z a) = _
    erw [Manifold.tangentSpaceOpenEquiv_apply]
    exact h
  rw [isComplexLinearMap_stdComplexLine_iff] at he ⊢
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at he ⊢
  apply L.injective
  change L (mfderiv Ib I v z (0,1)) =
    L (restrictGraphStructure J U (v z) (mfderiv Ib I v z (1,0)))
  have hre : restrictGraphStructure J U (v z) (mfderiv Ib I v z (1,0)) =
      L.symm (J (v z : M) (L (mfderiv Ib I v z (1,0)))) := by
    rw [restrictGraphStructure, ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
  erw [hre, ContinuousLinearEquiv.apply_symm_apply, hd, hd, hbase]
  exact he

theorem openGraphLift_preserves_density
    (U : Opens M) (base : U) {w : R2 → M} {z : R2}
    (hU : ∀ᶠ q in 𝓝 z, w q ∈ U) (form : SmoothTwoForm I M) :
    SmoothTwoForm.floerEnergyDensity (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (openGraphLift U base w) z =
      form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z := by
  let v := openGraphLift U base w
  let L := Manifold.tangentSpaceOpenEquiv (I := I) (v z)
  have hrec : (Subtype.val : U → M) ∘ v =ᶠ[𝓝 z] w :=
    hU.mono fun _ h ↦ openGraphLift_read U base w h
  have hbase : (v z : M) = w z := hrec.eq_of_nhds
  have hd (a : R2) : L (mfderiv Ib I v z a) = mfderiv Ib I w z a := by
    have h := DFunLike.congr_fun (hrec.mfderiv_eq (I := Ib) (I' := I)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    change mfderiv Ib I v z a = mfderiv Ib I w z a at h
    change Manifold.tangentSpaceOpenEquiv (I := I) (v z) (mfderiv Ib I v z a) = _
    erw [Manifold.tangentSpaceOpenEquiv_apply]
    exact h
  rw [SmoothTwoForm.floerEnergyDensity_zero, SmoothTwoForm.floerEnergyDensity_zero,
    SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val]
  erw [hd, hd, hbase]

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLift_preserves_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLift_preserves_density
