module

public import JainFirst.Native.BlockF3BundleExp
public import JainFirst.Native.BlockF3Data
public import JainFirst.Native.BlockF3Parameters
import all JainFirst.Native.BlockF3BundleExp
import all JainFirst.Native.BlockF3Data
import all JainFirst.Native.BlockF3Parameters
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Global relative deformations in the actual target tangent bundle

Smooth vertical endomorphism sections reconstruct actual smooth native strip
families by exponential conjugation. Compatibility is checked in each actual
target fibre. Vanishing on both full boundary-time slices and on the corner
neighbourhood is preserved exactly. No global trivialization of `TM` is used.
-/

public noncomputable section

open Bundle Function NormedSpace Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Family

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- The native tangent fibre has the model norm used for operator exponentiation. -/
@[instance_reducible]
local instance familyTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) := by
  let N : NormedAddCommGroup E := inferInstance
  exact { toNorm := N.toNorm
          toAddCommGroup := inferInstanceAs (AddCommGroup (TangentSpace I x))
          toMetricSpace := N.toMetricSpace.replaceTopology (by rfl)
          dist_eq := N.dist_eq }

/-- The model norm is compatible with the existing scalar action on the tangent fibre. -/
local instance familyTangentNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- Vertical target tangent fibres have the native finite-dimensional model norm. -/
@[instance_reducible]
local instance familyVerticalNorm (q : P × M) :
    NormedAddCommGroup (verticalTangentBundle I M IP P q) := by
  let N : NormedAddCommGroup E := inferInstance
  exact { toNorm := N.toNorm
          toAddCommGroup :=
            inferInstanceAs (AddCommGroup (verticalTangentBundle I M IP P q))
          toMetricSpace := N.toMetricSpace.replaceTopology (by rfl)
          dist_eq := N.dist_eq }

/-- Vertical model norms respect the existing vertical scalar actions. -/
local instance familyVerticalNormedSpace (q : P × M) :
    NormedSpace ℝ (verticalTangentBundle I M IP P q) := inferInstanceAs (NormedSpace ℝ E)

/-- The actual vertical target fibres have the dimension of the model. -/
local instance familyVerticalFinite (q : P × M) :
    FiniteDimensional ℝ (verticalTangentBundle I M IP P q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- The vertical target bundle is the actual smooth pullback along the projection. -/
local instance familyVerticalFiberBundle : FiberBundle E (verticalTangentBundle I M IP P) :=
  FiberBundle.pullback (ContMDiffMap.snd : C^∞⟮IP.prod I, P × M; I, M⟯)

/-- Smooth actual vertical endomorphism fields on the parameter-target product. -/
abbrev FamilyFields (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (IP : ModelWithCorners ℝ EP HP) (P : Type*) [TopologicalSpace P] [ChartedSpace HP P] :=
  Cₛ^∞⟮IP.prod I; E →L[ℝ] E,
    fun q : P × M ↦ verticalTangentBundle I M IP P q →L[ℝ] verticalTangentBundle I M IP P q⟯

/-- The actual fibrewise infinitesimal symplectic generator of a compatible deformation. -/
def deformationGenerator (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (Y : FamilyFields I M IP P) : FamilyFields I M IP P :=
  (2⁻¹ : ℝ) • J.toEndomorphism.clmComp Y

/-- Exponential conjugation as an actual globally smooth endomorphism section. -/
def deformationEndomorphism (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (Y : FamilyFields I M IP P) : FamilyFields I M IP P :=
  (bundleSectionExp (deformationGenerator J Y)).clmComp
    (J.toEndomorphism.clmComp (bundleSectionExp (-deformationGenerator J Y)))

/-- The global section is the standard compatible tangent path in every actual fibre. -/
theorem deformationEndomorphism_apply
    (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (Y : FamilyFields I M IP P) (q : P × M) :
    deformationEndomorphism J Y q =
      LinearMap.toContinuousLinearMap
        ((J.almostComplexStructureAt q).tangentPath (Y q) 1).toLinearMap := by
  simp only [deformationEndomorphism, bundleSectionExp_apply,
    ContMDiffSection.clmComp_apply, ContMDiffSection.coe_smul,
    ContMDiffSection.coe_neg, Pi.smul_apply, Pi.neg_apply, deformationGenerator]
  simpa only [one_smul] using
    ((J.almostComplexStructureAt q).toContinuousLinearMap_tangentPath (Y q) 1).symm

/-- A smooth vertical field determines an actual smooth domain-dependent complex structure. -/
def deformFamily (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (Y : FamilyFields I M IP P) : ContMDiffAlmostComplexStructureFamily I M IP P ⊤ where
  toEndomorphism := deformationEndomorphism J Y
  square_neg q := by
    rw [deformationEndomorphism_apply]
    exact ((J.almostComplexStructureAt q).tangentPath (Y q) 1).toContinuousLinearMap_mul_self

/-- The native family has exactly the reconstructed tangent-fibre value. -/
theorem deformFamily_apply (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (Y : FamilyFields I M IP P) (q : P × M) :
    (deformFamily J Y).toEndomorphism q =
      LinearMap.toContinuousLinearMap
        ((J.almostComplexStructureAt q).tangentPath (Y q) 1).toLinearMap :=
  deformationEndomorphism_apply J Y q

end Family

attribute [local instance] familyTangentNorm familyTangentNormedSpace familyVerticalNorm
  familyVerticalNormedSpace familyVerticalFinite familyVerticalFiberBundle

/-- Actual smooth vertical fields for the literal vertex-block strip data. -/
abbrev BlockFields :=
  FamilyFields (sphereProductModel (Fin 3)) (Fin 3 → UnitSphere) 𝓘(ℝ) ℝ

/-- The compatible relative fields are pointwise constraints on actual sections. -/
def BlockFieldConditions (A : BlockPairData) (U : Set (Fin 3 → UnitSphere))
    (Y : BlockFields) : Prop :=
  (∀ q : ℝ × (Fin 3 → UnitSphere), (Y q).toLinearMap ∈
    (blockNondegenerate.symplecticFormAt q.2).compatibleTangentSpace
      (A.complexStructure.almostComplexStructureAt q)) ∧
    ∀ q ∈ frozenSet U, Y q = 0

private theorem compatibleAt (A : BlockPairData) (q : ℝ × (Fin 3 → UnitSphere)) :
    (blockNondegenerate.symplecticFormAt q.2).Compatible
      (A.complexStructure.almostComplexStructureAt q) := by
  apply SymplecticForm.Compatible.of_tames
  · apply (SymplecticForm.invariant_iff _ _).2
    intro v w
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    change (sphereProductForm (Fin 3)).eval₂ q.2
      (A.complexStructure.tangentEndomorphism q v)
      (A.complexStructure.tangentEndomorphism q w) = _
    exact A.invariant q.1 q.2 v w
  · intro v hv
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    change 0 < (sphereProductForm (Fin 3)).eval₂ q.2 v
      (A.complexStructure.tangentEndomorphism q v)
    exact A.tame q.1 q.2 v hv

/-- Exponentiating an actual compatible relative field gives actual native strip data. -/
@[expose] def blockDeformation (A : BlockPairData) {U : Set (Fin 3 → UnitSphere)}
    (Y : BlockFields) (hY : BlockFieldConditions A U Y) : BlockPairData where
  hamiltonian := A.hamiltonian
  complexStructure := deformFamily A.complexStructure Y
  tame r x v hv := by
    have hA : (blockNondegenerate.symplecticFormAt x).Compatible
        (A.complexStructure.almostComplexStructureAt (r, x)) :=
      compatibleAt A (r, x)
    have h := (hA.tangentPath (hY.1 (r, x)) 1).tames v hv
    change 0 < (sphereProductForm (Fin 3)).eval₂ x v
      ((deformFamily A.complexStructure Y).toEndomorphism (r, x) v)
    rw [deformFamily_apply]
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      LinearMap.coe_toContinuousLinearMap'] using h
  invariant r x v w := by
    have hA : (blockNondegenerate.symplecticFormAt x).Compatible
        (A.complexStructure.almostComplexStructureAt (r, x)) :=
      compatibleAt A (r, x)
    have h := (hA.tangentPath (hY.1 (r, x)) 1).invariant_apply v w
    change (sphereProductForm (Fin 3)).eval₂ x
      ((deformFamily A.complexStructure Y).toEndomorphism (r, x) v)
      ((deformFamily A.complexStructure Y).toEndomorphism (r, x) w) = _
    rw [deformFamily_apply]
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      LinearMap.coe_toContinuousLinearMap'] using h

/-- The Hamiltonian is preserved by the global compatible reconstruction. -/
theorem blockDeformation_hamiltonian (A : BlockPairData)
    {U : Set (Fin 3 → UnitSphere)} (Y : BlockFields) (hY : BlockFieldConditions A U Y)
    (q : ℝ × (Fin 3 → UnitSphere)) :
    (blockDeformation A Y hY).hamiltonian q = A.hamiltonian q := rfl

/-- Every frozen point of the actual global target is fixed exactly. -/
theorem blockDeformation_frozen (A : BlockPairData)
    {U : Set (Fin 3 → UnitSphere)} (Y : BlockFields) (hY : BlockFieldConditions A U Y)
    {q : ℝ × (Fin 3 → UnitSphere)} (hq : q ∈ frozenSet U) :
    (blockDeformation A Y hY).complexStructure.tangentEndomorphism q =
      A.complexStructure.tangentEndomorphism q := by
  change (deformFamily A.complexStructure Y).toEndomorphism q = _
  rw [deformFamily_apply, hY.2 q hq]
  rw [AlmostComplexStructure.toContinuousLinearMap_tangentPath]
  simp
  rfl

/-- The new actual datum satisfies the full endpoint and corner conditions of the decision. -/
theorem blockDeformation_relativeConditions (A : BlockPairData)
    {U : Set (Fin 3 → UnitSphere)} (hA : RelativeConditions U A)
    (Y : BlockFields) (hY : BlockFieldConditions A U Y) :
    RelativeConditions U (blockDeformation A Y hY) := by
  refine ⟨hA.1, ?_, ?_, ?_⟩
  · intro x
    rw [blockDeformation_frozen A Y hY (Or.inl rfl)]
    exact hA.2.1 x
  · intro x
    rw [blockDeformation_frozen A Y hY (Or.inr (Or.inl rfl))]
    exact hA.2.2.1 x
  · intro r x hx
    rw [blockDeformation_frozen A Y hY (Or.inr (Or.inr hx))]
    exact hA.2.2.2 r x hx

end JainFirst.Native.Slice.Block.F3
