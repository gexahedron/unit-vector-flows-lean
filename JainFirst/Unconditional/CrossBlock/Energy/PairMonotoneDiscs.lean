module

public import JainFirst.Unconditional.CrossBlock.Energy.PairAreaDisc
public import JainFirst.Unconditional.CrossBlock.Energy.PairReduction
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
public import JainFirst.StripCompactnessRelativeCyclesCore
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Monotonicity of the pair, label by label

The ambient `Xₘ = (ℂ × (S² × S²)) × (D → S²)` is simply connected, so every closed labelled class of the pair is
a sum of disc classes of its two labels (`StripCompactness.exists_disc_sum_of_simplyConnected`). On a disc class
the area character is the relative integration area of the label (`pairArea_disc`) and the full Maslov
character is the disc Maslov number of the label (`MixedStageCobordismRelativeSections.maslov_disc`); both
characters are additive. Hence `PairMonotone` is equivalent to the two per-label disc identities
`PairDiscMonotone` (`pairMonotone_iff_pairDiscMonotone`), and the action's conclusion follows from them
(`relativeChainEnergyIndex_of_pairDiscMonotone`). This only restates the remaining obligation label by label;
`PairDiscMonotone` is not proved here.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance pairMonotoneDiscsExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual ambient of the fixed cylinder is simply connected. -/
theorem cylinderAmbient_simplyConnected : SimplyConnectedSpace (Xₘ D) := by
  let : SimplyConnectedSpace UnitSphere := TauCeti.simplyConnectedSpace_sphere_euclideanSpace
    (n := 2) (by decide)
  let : SimplyConnectedSpace (D → UnitSphere) :=
    mixedStageCobordismRelativeSphereProduct_simplyConnected D
  change SimplyConnectedSpace ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere))
  infer_instance

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

section General

variable {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))
  (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
  (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)

omit [Fintype D] in
/-- Each strip label is its native label, read through the identity of the ambient. -/
theorem stripLabel_mapsTo_nativeTwoLabels (b : Bool) :
    MapsTo (𝟙 (TopCat.of (Xₘ D))) (stripLabels L₀ L₁ b)
      (nativeTwoLabels L₀ L₁ (finTwoEquiv.symm b)) := by
  intro y hy
  change y ∈ stripLabels L₀ L₁ (finTwoEquiv (finTwoEquiv.symm b))
  rwa [Equiv.apply_symm_apply]

/-- **The relative integration area of label `b` on a disc class of that label**: `pairLabelRelativeArea` of
the label, read on the class through the identity of the ambient (the right side of `pairArea_disc`). -/
def pairDiscArea (b : Bool) (B : DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b)) : ℝ :=
  pairLabelRelativeArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ (finTwoEquiv.symm b)
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (Xₘ D)))
      (stripLabel_mapsTo_nativeTwoLabels D b)) Zₘ 2 B)

theorem pairArea_disc_eq_pairDiscArea (b : Bool) (B : DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b)) :
    pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁
        (PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b B) =
      pairDiscArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ b B :=
  pairArea_disc D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ b B

/-- **Monotonicity of the pair, label by label**: for each of the two labels and every disc class of that
label, the relative integration area is `π` times the disc Maslov number of `C`. Like `PairMonotone`, it is a
statement about the pair only, intended for (and only used with) a section datum `C` carrying the actual tangent
planes of the two supports (the hypotheses `hC₀`, `hC₁` of the reduction theorems); for an arbitrary `C` it can
be false. -/
def PairDiscMonotone : Prop :=
  ∀ (b : Bool) (B : DiscClass (M := Xₘ D) (stripLabels L₀ L₁ b)),
    pairDiscArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ b B = Real.pi * (C.discMaslov b B : ℝ)

/-- **`PairMonotone` is equivalent to its two per-label disc identities.** Closed classes of the simply
connected ambient are sums of disc classes, and both characters are additive. -/
theorem pairMonotone_iff_pairDiscMonotone :
    PairMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁ ↔
      PairDiscMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁ := by
  let := cylinderAmbient_simplyConnected D
  constructor
  · intro hMono b B
    rw [← pairArea_disc_eq_pairDiscArea, ← C.maslov_disc b B]
    exact hMono ⟨_, PolygonClass.boundary_disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b B⟩
  · intro hDisc k
    obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
      (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) (Classical.arbitrary (Xₘ D)) false k.val k.property
    have hk : k = ∑ b, (⟨PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b (z b),
        PolygonClass.boundary_disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b (z b)⟩ :
          (PolygonClass.boundary (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁)).ker) := by
      apply Subtype.ext
      rw [hz]
      simp
    have hmas : C.maslov k = ∑ b, C.discMaslov b (z b) := by
      rw [hk, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ C.maslov_disc b (z b)
    rw [hz, hmas, map_sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦
      (pairArea_disc_eq_pairDiscArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ b (z b)).trans (hDisc b (z b))

theorem pairMonotone_of_pairDiscMonotone (hDisc : PairDiscMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁) :
    PairMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁ :=
  (pairMonotone_iff_pairDiscMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁).mpr hDisc

end General

section Cylinder

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P))
  (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D
    (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)),
    C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)),
    C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}

include hC₀ hC₁ in
/-- **Reduction of the action to monotonicity of the pair, label by label.** -/
theorem relativeChainEnergyIndex_of_pairDiscMonotone
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (hDisc : PairDiscMonotone D j₀ j₁ hj₀ hj₁ C hL₀ hL₁)
    {r η : ℝ} (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η) :
    RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection :=
  relativeChainEnergyIndex_of_pairMonotone D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁
    hTrans (pairMonotone_of_pairDiscMonotone D j₀ j₁ hj₀ hj₁ C hL₀ hL₁ hDisc) selection

end Cylinder

end JainFirst.Unconditional.CrossBlock
