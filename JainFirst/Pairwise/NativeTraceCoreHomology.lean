module

public import JainFirst.Pairwise.NativeTraceCoreEmbedding
public import JainFirst.Pairwise.NativeSurgeryHomology

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle DoubleMappingCylinder

/-- The actual compact native core image for the fixed geometric choices. -/
abbrev NativeTraceCoreImage {R : ℝ} (hR : 0 < R) :=
  Set.range (canonicalNativeTraceCoreMap hR)

/-- The actual complete incoming torus, as a map into that native image. -/
def nativeTraceCoreTorusEnd {R : ℝ} (hR : 0 < R) : C(Torus, NativeTraceCoreImage hR) :=
  (canonicalNativeTraceCoreHomeomorph hR).toHomotopyEquiv.toFun.comp
    (left torusAttach sphereAttach)

/-- The map used on homology is exactly the displayed native torus inclusion. -/
theorem nativeTraceCoreTorusEnd_value {R : ℝ} (hR : 0 < R) (x : Torus) :
    (nativeTraceCoreTorusEnd hR x).val =
      (incomingFacePlanar R (-1) horizontalTraceRotation (6 * R + 1), torusAmbient x) := rfl

/-- The complete incoming torus generates integral first homology of the
actual native geometric core, not only of an abstract quotient model. -/
theorem nativeTraceCoreTorusEnd_homologyOne_surjective {R : ℝ} (hR : 0 < R) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1 (nativeTraceCoreTorusEnd hR)) := by
  let g := (canonicalNativeTraceCoreHomeomorph hR).toHomotopyEquiv.toFun
  have hg : Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1 g) :=
    (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 1
      (canonicalNativeTraceCoreHomeomorph hR).toHomotopyEquiv).2
  have hc : Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (collarCollapse torusAttach sphereAttach)) :=
    (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 1
      (collarEquiv torusAttach sphereAttach)).2
  have hfac : g.comp ((collarCollapse torusAttach sphereAttach).comp
      (externalLeft torusAttach sphereAttach)) = nativeTraceCoreTorusEnd hR := by
    apply ContinuousMap.ext
    intro x
    rfl
  intro z
  obtain ⟨a,ha⟩ := hg z
  obtain ⟨b,hb⟩ := hc a
  obtain ⟨c,hc'⟩ := NativeSurgeryHomology.torusEnd_homologyOne_surjective b
  refine ⟨c, ?_⟩
  rw [← hfac, ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
    hc', hb, ha]

end JainFirst.Pairwise.GraphTrace
