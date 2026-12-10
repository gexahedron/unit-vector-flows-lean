module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.SmoothGraph
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A compact parameter as a constant holomorphic coordinate

A smooth family of almost complex structures is represented by one almost
complex structure on the product with an auxiliary complex line. The original
curve has constant auxiliary coordinate. Its physical equation and area are
unchanged. The real line times each original Lagrangian is the fixed boundary
label used by the small-energy theorem.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ip" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- One smooth structure for the whole family. Its parameter direction has
the standard complex structure, and has no coupling to the physical tangent. -/
def frozenFamilyStructure
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤) :
    SmoothAlmostComplexStructure Ip (R2 × M) :=
  physicalGraphACS ((AlmostComplexStructure.product ℝ).constSmooth) J
    (fun p ↦ (0 : TangentSpace I p.2))
    ((contMDiff_zeroSection (IB := I) (n := ∞) ℝ (TangentSpace I)).comp contMDiff_snd)

theorem frozenFamilyStructure_apply
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
    (p : R2 × M) (a : R2) (v : TangentSpace I p.2) :
    frozenFamilyStructure J p (a,v) =
      ((-a.2,a.1), J.tangentEndomorphism p v) := by
  change physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    J (fun p ↦ (0 : TangentSpace I p.2)) p (a,v) = _
  rw [physicalGraphEndomorphism_apply]
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    smul_zero, sub_zero, add_zero]

/-- The auxiliary coordinate is constant, including at the boundary. -/
def frozenFamilyLift (a : ℝ) (u : R2 → M) : R2 → R2 × M :=
  fun z ↦ ((a,0),u z)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem frozenFamilyLift_smooth_on {u : R2 → M} {S : Set R2} {n : ℕ∞ω}
    (hu : ContMDiffOn Ib I n u S) (a : ℝ) :
    ContMDiffOn Ib Ip n (frozenFamilyLift a u) S :=
  contMDiffOn_const.prodMk hu

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem frozenFamilyLift_mfderiv {u : R2 → M} {z : R2}
    (hu : MDifferentiableAt Ib I u z) (a : ℝ) (v : R2) :
    mfderiv Ib Ip (frozenFamilyLift a u) z v = (0,mfderiv Ib I u z v) := by
  change mfderiv Ib Ip (fun q ↦ ((a,0),u q)) z v = _
  rw [mfderiv_prodMk mdifferentiableAt_const hu, mfderiv_const]
  rfl

/-- Holomorphicity for a frozen original member is exactly the equation
needed by the single product structure. -/
theorem frozenFamilyLift_holomorphic
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
    {u : R2 → M} {z : R2} (hu : MDifferentiableAt Ib I u z) (a : ℝ)
    (he : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt ((a,0),u z)) (mfderiv Ib I u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((frozenFamilyStructure J).almostComplexStructureAt (frozenFamilyLift a u z))
      (mfderiv Ib Ip (frozenFamilyLift a u) z).toLinearMap := by
  rw [isComplexLinearMap_stdComplexLine_iff] at he ⊢
  simp only [ContinuousLinearMap.coe_coe,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at he ⊢
  erw [frozenFamilyLift_mfderiv hu, frozenFamilyLift_mfderiv hu]
  refine Eq.trans ?_
    (frozenFamilyStructure_apply J ((a,0),u z) (0 : R2)
      (mfderiv Ib I u z stdComplexLineReal)).symm
  refine Prod.ext (Prod.ext (neg_zero).symm rfl) ?_
  simp only [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe] at he
  dsimp only [verticalTangentBundle, Bundle.Pullback, ContMDiffMap.snd] at he
  simp only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffMap.coeFn_mk, ContinuousLinearMap.coe_coe] at he ⊢
  exact he

omit [FiniteDimensional ℝ E] in
/-- The auxiliary line contributes zero area to a frozen curve, pointwise.
Consequently the physical energy measure is retained exactly. -/
theorem frozenFamilyLift_density (form : SmoothTwoForm I M)
    {u : R2 → M} {z : R2} (hu : MDifferentiableAt Ib I u z) (a : ℝ) :
    ((graphPlaneForm 1 one_ne_zero).prod form).floerEnergyDensity
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (frozenFamilyLift a u) z =
      form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z := by
  rw [SmoothTwoForm.floerEnergyDensity_zero, SmoothTwoForm.floerEnergyDensity_zero,
    frozenFamilyLift_mfderiv hu, frozenFamilyLift_mfderiv hu, graphProductForm_eval]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, mul_zero, zero_add]
  rfl

/-- Pointwise tameness on the actual compact carrier is sufficient. No
uniform taming constant or global positivity assumption is used here. -/
theorem frozenFamilyStructure_tame_at (form : SmoothTwoForm I M)
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤) (p : R2 × M)
    (ht : ∀ v : TangentSpace I p.2, v ≠ 0 →
      0 < form.eval₂ p.2 v (J.tangentEndomorphism p v)) :
    p ∈ graphTameLocus ((graphPlaneForm 1 one_ne_zero).prod form)
      (frozenFamilyStructure J) := by
  intro v hv
  have hJ : frozenFamilyStructure J p v =
      ((-v.1.2,v.1.1),J.tangentEndomorphism p v.2) :=
    frozenFamilyStructure_apply J p v.1 v.2
  rw [hJ, graphProductForm_eval]
  have hp : 0 ≤ v.1.1 * v.1.1 - v.1.2 * -v.1.2 := by
    nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
  by_cases h : v.2 = 0
  · have hn : v.1 ≠ 0 := by
      intro hz
      apply hv
      exact Prod.ext hz h
    have hpp : 0 < v.1.1 * v.1.1 - v.1.2 * -v.1.2 := by
      by_cases h1 : v.1.1 = 0
      · have h2 : v.1.2 ≠ 0 := fun h2 ↦ hn (Prod.ext h1 h2)
        nlinarith [sq_pos_of_ne_zero h2]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg v.1.2]
    simp only [h, SmoothBundleForm.eval₂_zero_left, add_zero, one_mul]
    exact hpp
  · have ht' := ht v.2 h
    simpa only [one_mul] using add_pos_of_nonneg_of_pos hp ht'

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
