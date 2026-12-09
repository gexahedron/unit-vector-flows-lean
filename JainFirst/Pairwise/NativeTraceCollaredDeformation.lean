module

public import JainFirst.Pairwise.NativeTraceCollaredEmbedding
public import JainFirst.Pairwise.NativeTraceCoreHomology

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle DoubleMappingCylinder

set_option backward.isDefEq.respectTransparency false

/-- The actual finite collared image, with the subspace topology. -/
abbrev NativeTraceCollaredImage {R : ℝ} (hR : 0 < R) := range (nativeTraceCollaredMap hR)

/-- Literal inclusion of the actual shortened core in the actual collared image. -/
def nativeTraceCoreInclusion {R : ℝ} (hR : 0 < R) :
    C(NativeTraceCoreImage hR, NativeTraceCollaredImage hR) :=
  ⟨fun p => ⟨p.val,nativeTraceCore_range_subset_collared hR p.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Collapse the two actual incoming collars and retain the whole native handle. -/
def nativeTraceCollaredRetraction {R : ℝ} (hR : 0 < R) :
    C(NativeTraceCollaredImage hR, NativeTraceCoreImage hR) :=
  (canonicalNativeTraceCoreHomeomorph hR).toHomotopyEquiv.toFun.comp
    ((collarCollapse torusAttach sphereAttach).comp
      (nativeTraceCollaredHomeomorph hR).symm.toHomotopyEquiv.toFun)

/-- The explicit interval contraction transported to the ambient image. -/
def nativeTraceCollaredDeformationMap {R : ℝ} (hR : 0 < R) :
    C(I × NativeTraceCollaredImage hR, NativeTraceCollaredImage hR) :=
  ⟨fun p => nativeTraceCollaredHomeomorph hR
    (collarDeformationMap torusAttach sphereAttach
      (p.1,(nativeTraceCollaredHomeomorph hR).symm p.2)), by fun_prop⟩

/-- The actual native core is a strong deformation retract of its finite
collared realization. Every point of the complete core stays fixed. -/
def nativeTraceCollaredDeformation {R : ℝ} (hR : 0 < R) :
    (ContinuousMap.id (NativeTraceCollaredImage hR)).HomotopyRel
      ((nativeTraceCoreInclusion hR).comp (nativeTraceCollaredRetraction hR))
      (Subtype.val ⁻¹' range (canonicalNativeTraceCoreMap hR)) where
  toContinuousMap := nativeTraceCollaredDeformationMap hR
  map_zero_left x := by
    change nativeTraceCollaredHomeomorph hR
      (collarDeformationMap torusAttach sphereAttach
        (0,(nativeTraceCollaredHomeomorph hR).symm x)) = x
    rw [show collarDeformationMap torusAttach sphereAttach
        (0,(nativeTraceCollaredHomeomorph hR).symm x) =
        (nativeTraceCollaredHomeomorph hR).symm x from
      (collarDeformation torusAttach sphereAttach).map_zero_left _]
    exact (nativeTraceCollaredHomeomorph hR).apply_symm_apply x
  map_one_left x := by
    change nativeTraceCollaredHomeomorph hR
      (collarDeformationMap torusAttach sphereAttach
        (1,(nativeTraceCollaredHomeomorph hR).symm x)) = _
    rw [show collarDeformationMap torusAttach sphereAttach
        (1,(nativeTraceCollaredHomeomorph hR).symm x) =
        collarSection torusAttach sphereAttach
          (collarCollapse torusAttach sphereAttach ((nativeTraceCollaredHomeomorph hR).symm x)) from
      (collarDeformation torusAttach sphereAttach).map_one_left _]
    apply Subtype.ext
    exact nativeTraceCollaredMap_section hR _
  prop' t x hx := by
    obtain ⟨z,hz⟩ := hx
    have he : x = nativeTraceCollaredHomeomorph hR (collarSection torusAttach sphereAttach z) := by
      apply Subtype.ext
      exact hz.symm.trans (nativeTraceCollaredMap_section hR z).symm
    subst x
    change nativeTraceCollaredHomeomorph hR
      (collarDeformationMap torusAttach sphereAttach
        (t,(nativeTraceCollaredHomeomorph hR).symm
          (nativeTraceCollaredHomeomorph hR (collarSection torusAttach sphereAttach z)))) = _
    rw [(nativeTraceCollaredHomeomorph hR).symm_apply_apply]
    exact congrArg (nativeTraceCollaredHomeomorph hR)
      ((collarDeformation torusAttach sphereAttach).eq_fst t ⟨z,rfl⟩)

/-- The corresponding homotopy equivalence is constructed from the two
native image identifications and the explicit collar contraction. -/
def nativeTraceCollaredCoreEquiv {R : ℝ} (hR : 0 < R) :
    NativeTraceCollaredImage hR ≃ₕ NativeTraceCoreImage hR :=
  (nativeTraceCollaredHomeomorph hR).symm.toHomotopyEquiv.trans
    ((collarEquiv torusAttach sphereAttach).trans
      (canonicalNativeTraceCoreHomeomorph hR).toHomotopyEquiv)

theorem nativeTraceCollaredCoreEquiv_toFun {R : ℝ} (hR : 0 < R) :
    (nativeTraceCollaredCoreEquiv hR).toFun = nativeTraceCollaredRetraction hR := rfl

/-- The inverse of the homotopy equivalence is the actual set inclusion. -/
theorem nativeTraceCollaredCoreEquiv_invFun {R : ℝ} (hR : 0 < R) :
    (nativeTraceCollaredCoreEquiv hR).invFun = nativeTraceCoreInclusion hR := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change nativeTraceCollaredMap hR (collarSection torusAttach sphereAttach
    ((canonicalNativeTraceCoreHomeomorph hR).symm x)) = x.val
  rw [nativeTraceCollaredMap_section]
  exact congrArg Subtype.val ((canonicalNativeTraceCoreHomeomorph hR).apply_symm_apply x)

end JainFirst.Pairwise.GraphTrace
