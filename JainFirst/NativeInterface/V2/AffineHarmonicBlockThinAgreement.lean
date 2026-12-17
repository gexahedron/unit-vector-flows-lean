module

public import JainFirst.NativeInterface.V2.AffineHarmonicThinBlockFields
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.NativeInterface.V2.AffineHarmonicThinBlockFields
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! The selected consecutive-block Floer geometry satisfies the exact
thin clause on every member of the shared harmonic atlas. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "D" => blockFloerGeometry P J hJ degree

omit [FiniteDimensional ℝ E] in
private theorem tree_stripLabels (T : DomainTree O) (v : Fin (T.edges+1)) :
    (fun i ↦ P (T.punctureLabels v i).1 (T.punctureLabels v i).2) = pathStripData P (T.labels v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

set_option maxHeartbeats 3200000 in
/-- Literal equality of the global block data and the selected component
data on the full thin region of any positive harmonic patch. -/
theorem blockFloerGeometry_harmonicAtlas_thinAgreement :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      ∀ p z, (p,z) ∈ C.thin → SewingPositive p →
        let Q := (D).polygonData m C.componentLabels (C.componentDomain p)
        (∀ w x, sewingPullback D C p z w x = oneForm Q z w x) ∧
          ((D).polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z) =
            Q.complexStructure z := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v p z hz hp
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  let q := T.affineHarmonicBodyCompressedParameters hT p
  let ds := T.bodyDomains hT q.2
  let X := T.affineParentLabels hT T.bodyCount
  let dP := (T.affineNormalizedBodyParent hT q).val
  let S (a : Fin (T.edges+1)) := (D).polygonData (T.arity a) (T.labels a) (ds a)
  have hH (a : Fin (T.edges+1)) : (R q.2 a).HamiltonianPlateaus (S a)
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2) := by
    change (harmonicAffineEndRadii (ds a) (hT.1 a)).HamiltonianPlateaus
      ((D).polygonData (T.arity a) (T.labels a) (ds a))
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2)
    rw [tree_stripLabels P T a,blockFloerGeometry_stable P J hJ degree (hT.1 a)]
    exact blockStablePolygonData_hamiltonianPlateaus (ds a) (hT.1 a) P (T.labels a) J hJ
  have hS (a : Fin (T.edges+1)) : (R q.2 a).StructurePlateaus (S a)
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2) := by
    change (harmonicAffineEndRadii (ds a) (hT.1 a)).StructurePlateaus
      ((D).polygonData (T.arity a) (T.labels a) (ds a))
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2)
    rw [tree_stripLabels P T a,blockFloerGeometry_stable P J hJ degree (hT.1 a)]
    exact blockStablePolygonData_structurePlateaus (ds a) (hT.1 a) P (T.labels a) J hJ
  have hQ : ds v = C.componentDomain p := by
    rw [T.affineNormalizedCenteredSewingPatchWith_component hT R v p]
    unfold ds
    rw [T.affineBodyCompressedParametersWith_body hT R p]
  have hy : C.embed p z ∈ dP.surface :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.2 hz.1
  obtain ⟨hForm,hComplex⟩ := T.affineNormalizedHarmonicThin_blockFields hT P hJ p hp S hH hS v hz
  have hK (x : M) := blockFloerGeometry_form dP (T.sewnArity_stable hT) P X J hJ degree hy x
  have hJ' := blockFloerGeometry_structure dP (T.sewnArity_stable hT) P X J hJ degree hy
  refine ⟨fun w x ↦ ?_,?_⟩
  · change oneForm ((D).polygonData T.sewnArity X dP) (C.embed p z)
        (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z w) x =
      oneForm ((D).polygonData (T.arity v) (T.labels v) (C.componentDomain p)) z w x
    simp only [oneForm,← PolygonData.hamiltonianForm_apply]
    rw [hK,hForm x w]
    exact congrArg (fun d : Domain (T.arity v) ↦
      ((D).polygonData (T.arity v) (T.labels v) d).hamiltonianForm z x w) hQ
  · change ((D).polygonData T.sewnArity X dP).complexStructure (C.embed p z) =
      ((D).polygonData (T.arity v) (T.labels v) (C.componentDomain p)).complexStructure z
    rw [hJ',hComplex]
    exact congrArg (fun d : Domain (T.arity v) ↦
      ((D).polygonData (T.arity v) (T.labels v) d).complexStructure z) hQ

end JainFirst.NativeInterface.V2
