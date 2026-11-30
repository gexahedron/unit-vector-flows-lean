module

public import JainFirst.NativeInterface.V2.UnaryStripRigidEquivalence
public import JainFirst.PaperFaithful.Pearl.NormalizedUnarySelfCaps
public import JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedCounts
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedClasses
import all JainFirst.Floer.SplitProductCounts

/-! Transport the actual unary polygon count through the physical strip
homeomorphism, retaining the original character and both reference-cap units. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.NativeInterface.V2

open Floer SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (a : O)
  (caps : ∀ g : D.Generators a a,
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)
  (input output : D.Generators a a)

local notation "labels" => (![a,a] : Fin 2 → O)
local notation "x" => unaryInputs D a a input
local notation "nativeClass" => fun q : D.Rigid labels x output ↦
  D.moduliClass labels x output (rigidPoint D labels x output q)
local notation "cappedClass" => selfIsolatedStripCappedClass (D.pairData a a) (L a) caps input output

/-- The actual rigid bijection preserves the canonical capped class. No
class identification or count identity is supplied independently. -/
theorem exists_unaryRigidEquivalence_capped (h : UnaryStripRealization D a a) :
    ∃ e : D.Rigid labels x output ≃ IsolatedStrip input output,
      ∀ q, PolygonClass.disc (X := TopCat.of M) L a (cappedClass (e q)) =
        closeSelfChordClass L a (caps output) (caps input) (nativeClass q) := by
  obtain ⟨e,he⟩ := exists_unaryRigidEquivalence_of_realization D a a input output h
  refine ⟨e,fun q ↦ ?_⟩
  obtain ⟨u,hu⟩ := Quotient.exists_rep q.val
  have hq : rigidPoint D labels x output q = moduliPoint D labels x output u := hu.symm
  obtain ⟨v,hv,hc,_⟩ := he q u hq
  change PolygonClass.disc (X := TopCat.of M) L a
    (selfStripModuliCappedClass (D.pairData a a) (L a) caps (e q).val) = _
  rw [hv, selfStripModuliCappedClass_stripPoint, disc_nativeSelfStripCappedClass, ← hc]
  have hm : D.moduliClass labels x output (rigidPoint D labels x output q) =
      D.configurationClass labels x output u := by
    rw [hq]
    rfl
  exact congrArg (closeSelfChordClass L a (caps output) (caps input)) hm.symm

/-- Finiteness is transported on the original isolated carriers. -/
theorem finite_unaryRigid_iff_isolatedStrip (h : UnaryStripRealization D a a) :
    Finite (D.Rigid labels x output) ↔ Finite (IsolatedStrip input output) := by
  obtain ⟨e,_⟩ := exists_unaryRigidEquivalence_of_realization D a a input output h
  constructor
  · intro hfinite
    exact Finite.of_equiv _ e
  · intro hfinite
    exact Finite.of_equiv _ e.symm

variable {k : Type} [Field k]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)

/-- The finite unary count equals the capped physical strip count times
the input cap unit divided by the output cap unit. -/
theorem unaryWeightedCount_eq_cappedStripCount
    (h : UnaryStripRealization D a a)
    [Finite (D.Rigid labels x output)] [Finite (IsolatedStrip input output)] :
    weightedCount (nativeClass) (characterValue w) =
      weightedCount (cappedClass)
        (fun B ↦ characterValue w (PolygonClass.disc (X := TopCat.of M) L a B)) *
          characterValue w ((caps input).polygonClass L a) *
            (characterValue w ((caps output).polygonClass L a))⁻¹ := by
  classical
  obtain ⟨e,he⟩ := exists_unaryRigidEquivalence_capped D a caps input output h
  let := Fintype.ofFinite (D.Rigid labels x output)
  let := Fintype.ofFinite (IsolatedStrip input output)
  have hw (q : D.Rigid labels x output) :
      characterValue w (nativeClass q) =
        characterValue w (PolygonClass.disc (X := TopCat.of M) L a (cappedClass (e q))) *
          characterValue w ((caps input).polygonClass L a) *
            (characterValue w ((caps output).polygonClass L a))⁻¹ := by
    have hu := selfChord_openWeight_eq L a (caps output) (caps input) w (nativeClass q)
    rw [← he q] at hu
    simpa only [characterValue, Units.val_mul, Units.val_inv_eq_inv_val] using
      congrArg (fun t : kˣ ↦ (t : k)) hu
  unfold weightedCount
  simp only [hw]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact congrArg (fun z : k ↦ z * characterValue w ((caps input).polygonClass L a) *
    (characterValue w ((caps output).polygonClass L a))⁻¹)
      (e.sum_comp (fun q : IsolatedStrip input output ↦
        characterValue w (PolygonClass.disc (X := TopCat.of M) L a (cappedClass q))))

end JainFirst.NativeInterface.V2
